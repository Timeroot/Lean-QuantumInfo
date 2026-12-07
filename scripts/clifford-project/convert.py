"""Convert the Clifford project's Verso blueprint chapters into QuantumLib modules.

usage: python convert.py UPSTREAM_REPO COMMIT DEST

UPSTREAM_REPO is a clone of https://github.com/marozols/clifford-project, COMMIT the commit to
import, and DEST the `QuantumLib/CliffordProject` folder. Each `CliffordProject/Chapters/*.lean`
of COMMIT is written to `DEST/Chapters/`:

* The Lean code blocks are kept verbatim and in their original order.
* The prose and blueprint items between them become `/-! ... -/` module documentation in place.
  An item becomes a heading with its owner, followed by its statement and proof.
* A cross-reference `{uses "label"}[]` becomes the name of the Lean declaration in the code block
  with that label, or ``blueprint item `label` `` if the item has no code.
* The file header lists, as authors, everyone who committed to the chapter, in order of their
  first commit.

Then the edits in FIXUPS are applied. `Tools/MatrixAlgebra.lean` is plain Lean upstream and is
ported by hand. See INTEGRATION.md.
"""
import io
import os
import re
import subprocess
import sys

# Git identities of the upstream contributors, by the names in their `Authors.lean`.
IDENTITIES = {'Carson': 'William Hasley', 'Carson-9': 'William Hasley', 'Daan': 'Daan Planken',
              'RikHeurter': 'Rik Heurter'}
OWNERS = {'Maris_Ozols': 'Māris Ozols', 'Carli_Bruinsma': 'Carli Bruinsma',
          'William_Hasley': 'William Hasley', 'Gina_Muuss': 'Gina Muuss',
          'Daan_Planken': 'Daan Planken', 'Joppe_Stokvis': 'Joppe Stokvis',
          'Christian_Schaffner': 'Christian Schaffner'}
KIND = {'definition': 'Definition', 'lemma_': 'Lemma', 'theorem': 'Theorem',
        'corollary': 'Corollary', 'proof': 'Proof', 'group': 'Group'}
VERSO_IMPORTS = ('Verso', 'VersoManual', 'VersoBlueprint', 'CliffordProject.LaTeXMacros',
                 'CliffordProject.Authors', 'CliffordProject.Bibliography')
CITATIONS = {'{citet Appleby}[]': 'Appleby [arXiv:quant-ph/0412001]',
             '{citep Appleby}[]': '[Appleby, arXiv:quant-ph/0412001]'}
DECL = re.compile(r'^(?:@\[[^\]]*\]\s*)?(?:(?:noncomputable|private|protected)\s+)*'
                  r'(?:def|lemma|theorem|abbrev|instance|structure)\s+([^\s:({\[]+)', re.M)
CODE_BLOCK = re.compile(r'^```lean "([^"]*)"\n(.*?)^```', re.M | re.S)

# (chapter, old, new, reason): edits to the converted Lean code.
FIXUPS = [
    ('SymplecticForm',
     'notation "⟨" a "," b "⟩" => symp a b',
     'scoped notation "⟨" a "," b "⟩" => symp a b',
     'a global `⟨a, b⟩` notation overlaps the anonymous constructor in all of QuantumLib'),
    ('Displacement',
     '@[default_instance]\ninstance : EuclideanDomain ℤ := Int.euclideanDomain',
     'attribute [local instance] Int.euclideanDomain',
     'Mathlib already has this instance; the copy only needs to be visible in this file'),
    ('Displacement',
     'unfold D; simp; rw[Z_inv_pow, X_inv_pow]; sorry',
     'unfold D; simp; rw[X_inv_pow]; sorry',
     'under Mathlib for Lean v4.33, `simp` leaves `(Z d)†` rather than `(Z d)⁻¹`'),
]


def git(repo, *args):
    out = subprocess.run(['git', '-C', repo, *args], check=True, capture_output=True)
    return out.stdout.decode('utf-8').replace('\r\n', '\n')


def authors(repo, commit, path):
    names = []
    for name in git(repo, 'log', '--follow', '--reverse', '--format=%an', commit, '--', path).split('\n'):
        name = IDENTITIES.get(name, name)
        if name and name not in names:
            names.append(name)
    return names


def prose(text, labels):
    def uses(m):
        label = m.group(1)
        return f'`{labels[label]}`' if label in labels else f'blueprint item `{label}`'

    text = re.sub(r'\$\$`([^`]*)`', r'$$\1$$', text)
    text = re.sub(r'\$`([^`]*)`', r'$\1$', text)
    text = re.sub(r'\{uses "([^"]*)"\}\[\]', uses, text)
    for cite, ref in CITATIONS.items():
        text = text.replace(cite, ref)
    out = []
    for line in text.split('\n'):
        m = re.match(r':::(\w+)\s+"([^"]*)"', line)
        if m:
            kind = KIND.get(m.group(1), m.group(1))
            owner = re.search(r'\(owner := "([^"]*)"\)', line)
            by = f' (owner: {OWNERS.get(owner.group(1), owner.group(1))})' if owner else ''
            if kind == 'Proof':
                out.append(f'*Proof of `{m.group(2)}`.*')
            elif kind == 'Group':
                out.append(f'**Blueprint group `{m.group(2)}`.**')
            else:
                out.append(f'**{kind} `{m.group(2)}`**{by}.')
        elif line.strip() == ':::':
            out.append('')
        else:
            out.append(line)
    text = re.sub(r'\n{3,}', '\n\n', '\n'.join(out)).strip('\n')
    assert '-/' not in text and '/-' not in text, 'prose would end the doc comment early'
    return text


def convert(source, labels, names):
    head, body = source.split('#doc (Manual) ', 1)
    title_line, body = body.split('\n', 1)
    title = re.match(r'"([^"]*)"', title_line).group(1)

    imports = []
    for line in head.split('\n'):
        m = re.match(r'import\s+(\S+)', line)
        if not m:
            continue
        mod = m.group(1)
        if mod in VERSO_IMPORTS or mod.startswith(('VersoBlueprint.', 'VersoManual.')):
            continue
        imports.append('QuantumLib.' + mod if mod.startswith('CliffordProject.') else mod)

    chunks = []
    for i, part in enumerate(re.split(r'^```lean[^\n]*\n(.*?)^```[ \t]*$', body, flags=re.M | re.S)):
        if i % 2 == 0:
            text = prose(part, labels)
            if text:
                chunks.append(('doc', text))
        else:
            chunks.append(('lean', part.rstrip('\n')))

    out = ['/-',
           'Copyright (c) 2026 The Clifford Project authors. All rights reserved.',
           'Released under Apache 2.0 license as described in the file LICENSE.',
           f'Authors: {", ".join(names)}',
           '-/',
           'module',
           '']
    if imports:
        out += [f'public import {m}' for m in imports] + ['']
    has_code = any(kind == 'lean' for kind, _ in chunks)
    first_doc = ''
    if chunks and chunks[0][0] == 'doc':
        first_doc, chunks = chunks[0][1], chunks[1:]
    out += ['/-!', f'# {title}', '']
    if has_code:
        out += ['This chapter of the Clifford project blueprint was converted from Verso: its items, with their',
                'natural-language statements and proofs, are module documentation next to the Lean code.',
                '']
    else:
        out += ['This chapter of the Clifford project blueprint was converted from Verso. It is not formalized',
                'yet: it has the natural-language statements and proofs only.',
                '']
    if first_doc:
        out += [first_doc]
    out += ['-/', '']
    if has_code:
        out += ['@[expose] public section', '']
        if any(m.startswith('QuantumLib.') for m in imports):
            out += ['open MatrixAlgebraTools', '']
        out += ['namespace CliffordProject', '']
    for kind, text in chunks:
        out += (['/-!', text, '-/', ''] if kind == 'doc' else [text, ''])
    if has_code:
        out += ['end CliffordProject', '']
    return '\n'.join(out)


def main(repo, commit, dest):
    chapters = sorted(os.path.basename(p)[:-len('.lean')]
                      for p in git(repo, 'ls-tree', '--name-only', commit, 'CliffordProject/Chapters/').split()
                      if p.endswith('.lean'))
    sources = {c: git(repo, 'show', f'{commit}:CliffordProject/Chapters/{c}.lean') for c in chapters}
    labels = {}
    for c in chapters:
        for label, code in CODE_BLOCK.findall(sources[c]):
            m = DECL.search(code)
            if m and label not in labels:
                labels[label] = m.group(1)
    converted = {}
    for c in chapters:
        names = authors(repo, commit, f'CliffordProject/Chapters/{c}.lean')
        converted[c] = convert(sources[c], labels, names)
    for c, old, new, reason in FIXUPS:
        if converted[c].count(old) == 1:
            converted[c] = converted[c].replace(old, new)
        else:
            print(f'fixup no longer applies to {c} ({reason}):\n  {old}', file=sys.stderr)
    os.makedirs(os.path.join(dest, 'Chapters'), exist_ok=True)
    for c in chapters:
        with io.open(os.path.join(dest, 'Chapters', c + '.lean'), 'w', encoding='utf-8', newline='\n') as f:
            f.write(converted[c])
    print('converted:', ', '.join(chapters))


if __name__ == '__main__':
    main(*sys.argv[1:4])
