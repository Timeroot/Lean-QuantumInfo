# Integration into QuantumLib

Source: <https://github.com/marozols/clifford-project> at `b2d42aefdeef5bcc5f120598fea548fc9cf63e3c`.

The branch preserves every ancestor of that commit, with original commit IDs, authors, and
messages. A separate relocation commit puts the entire original repository in
`QuantumLib/CliffordProject/`; a merge then joins it to QuantumLib. The integration commit
converts that snapshot into plain Lean modules of QuantumLib, described below.

Core never imports this project, and this project imports neither Core nor the other project
folders (it needs only Mathlib). The adjacent README and license are the original upstream
documents; the README's build instructions describe the upstream repository, not this copy.

While the project is active work in progress, `QuantumLib.lean` does not import it, so `lake
build` does not build it. Build it with `lake build QuantumLib.CliffordProject`.

The project is the work of participants of the Lean seminar at CWI and the University of
Amsterdam, coordinated by Māris Ozols and Carli Bruinsma: Māris Ozols, Carli Bruinsma,
Christian Schaffner, Gina Muuss, Anjali Raj, Rik Heurter, Joppe Stokvis, Daan Planken, William
Hasley, and Sebastian Verschoor (the author list of the upstream `CliffordProject/Authors.lean`).
Each chapter's `Authors:` line lists the people who committed to that chapter upstream, in order
of their first commit.

## From a Verso blueprint to Lean modules

Upstream, each chapter is a Verso Blueprint document (`#doc (Manual)`), in which Lean code blocks
alternate with blueprint items: definitions, lemmas and theorems with a natural-language statement
and often a natural-language proof, tagged with an owner, an effort estimate and the items they
use. QuantumLib does not depend on Verso, so `scripts/clifford-project/convert.py` converts each
chapter mechanically into `Chapters/*.lean`:

* The Lean code blocks are kept verbatim and in their original order.
* The prose and the blueprint items between them become `/-! ... -/` module documentation in the
  same place. An item becomes a heading such as ``**Lemma `D_mul`** (owner: Daan Planken).``
  followed by its statement and proof; the `effort` and `parent` tags are dropped.
* A cross-reference `{uses "label"}[]` becomes the name of the Lean declaration in the code block
  with that label, or ``blueprint item `label` `` for items with no Lean code yet. Inline and
  display math keep their TeX, as `$...$` and `$$...$$`, and the one citation becomes
  "Appleby [arXiv:quant-ph/0412001]".
* The blueprint's TeX macros were `\p = \mathbf{p}`, `\q = \mathbf{q}`,
  `\bchi = \boldsymbol{\chi}`, `\U = \mathrm{U}`, `\SL = \mathrm{SL}`, `\Sp = \mathrm{Sp}`,
  `\GP = \mathrm{GP}` and `\Cliff = \mathrm{C}`.

The Verso-only files were removed: `Blueprint.lean` (its overview is now the module
documentation of `QuantumLib/CliffordProject.lean`), `Authors.lean` (see above),
`Bibliography.lean`, `LaTeXMacros.lean`, `CliffordProjectMain.lean`, and the build, CI and Nix
files. `Tools/MatrixAlgebra.lean` was already plain Lean, and was ported by hand.

`WeylRepresentation.lean` and `CliffordGroupStructure.lean` have no Lean code yet, and are
documentation only.

## Importing a later upstream commit

Add the upstream commits with a new relocation commit and merge, as above, and then regenerate
the chapters from a clone of the upstream repository:

```
python scripts/clifford-project/convert.py <clone> <commit> QuantumLib/CliffordProject
```

The script also makes the three edits to chapter code listed below (the `⟨p, q⟩` notation, the
`EuclideanDomain ℤ` instance and `conjTranspose_D`), and reports any that no longer apply. New chapters must be added to `QuantumLib/CliffordProject.lean`, and changes to
`Tools/MatrixAlgebra.lean` ported by hand.

## Changes made to the Lean code

* Every file is a module (`module`, `public import`, `@[expose] public section`), and the chapter
  declarations are in the namespace `CliffordProject` instead of the root namespace, so that
  short names such as `X`, `Z`, `D`, `ω`, `τ` and `symp` do not collide with the rest of
  QuantumLib.
* Notation and coercions that were global are scoped, so that they apply only where the project
  opens them: the symplectic form notation `⟨p, q⟩` (scoped to `CliffordProject`; globally it
  overlapped the anonymous constructor), and the `†` and `e_` notations and the coercions
  `ℂˣ → ℂ` and `R × R ↔ (Fin 2 → R)` (scoped to `MatrixAlgebraTools`, which the chapters with Lean code open).
  The coercions are no longer `@[default_instance]`s.
* `Displacement.lean` declared a second `EuclideanDomain ℤ` instance as a global
  `@[default_instance]`; it is now `attribute [local instance] Int.euclideanDomain`.
* Porting from Lean and Mathlib v4.31.0 to v4.33.0 needed one change: in the proof of
  `conjTranspose_D`, which ends in `sorry`, `simp` no longer produces `(Z d)⁻¹`, so the rewrite
  with `Z_inv_pow` was dropped.

No proof was added or completed: the project formalizes by hand, as its README explains.

## Status at the imported commit

Of 52 blueprint items, 42 have Lean code. Of the 82 declarations in the chapters, these 14 use
`sorry`:

| Chapter | Declarations |
| --- | --- |
| `RootsOfUnity` | `order_omega`, `tau_star_pow` |
| `Pauli` | `X_pow_Z_pow_eq_omega_mul_Z_pow_X_pow`, `X_inv_pow'`, `Z_inv_pow'` |
| `Displacement` | `conjTranspose_D`, `D_mul`, `D_pow_nsmul`, `D_add_nsmul`, `D_mod_d`, `D_pow_d_eq_one`, `D_p_neq_D_q`, `pauliGroup` (closure under products and inverses) |
| `Clifford` | `cliffordGroupAction` |

Since `pauliGroup` is defined with `sorry`, so is `cliffordGroup`. The main theorem of
`SymplecticAction` is commented out upstream.
