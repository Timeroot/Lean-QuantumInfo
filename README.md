# Quantum Information and Quantum Computing in Lean

The quantum information library that used to be in this repository (`QuantumInfo/`) is now part of
[Physlib](https://github.com/leanprover-community/physlib), in its
[`QuantumInfo/`](https://github.com/leanprover-community/physlib/tree/master/QuantumInfo) folder.
QuantumLib builds on it.

## Library layout

`QuantumLib/Core/` contains the shared library. Import `QuantumLib.Core` to use it
without loading the imported project developments.

`QuantumLib/LeanQEC/`, `QuantumLib/LeanQIT/` and `QuantumLib/LeanQuantum/` hold the imported
Lean-QEC, Lean-QIT and Lean-Quantum developments, and `QuantumLib/CliffordProject/` the Clifford
project, converted from its Verso blueprint. Their theory and examples stay in those folders;
reusable infrastructure can move into Core. Each project imports Core as needed, and Core does not
import the project folders. Core is written in Lean's module
system (`module`, `public import`), like physlib, so that projects using the module system can
import any of it. Declaration
namespaces are kept independently of these module paths.

The Clifford project is active work in progress, so `QuantumLib.lean` does not import it and
`lake build` skips it. Build it with `lake build QuantumLib.CliffordProject`.

## Credits

QuantumLib brings together formalizations by several groups. Each keeps its copyright, as recorded
in the file headers, in `NOTICE`, and in `PORTING_NOTES.md`.

* `QuantumLib/Core/`: Alex Meiburg and the QuantumLib contributors.
* `QuantumLib/LeanQEC/`: [Lean-QEC](https://github.com/VerifiedQC/Lean-QEC), by Runzhou Tao and
  Mattias Ehatamm, with Yi Lee and Xiaodi Wu. It accompanies *End-to-End Formalization of Quantum
  Error Correction* ([arXiv:2605.16523](https://arxiv.org/abs/2605.16523)).
* `QuantumLib/LeanQIT/`: [Lean-QIT](https://github.com/QuAIR/Lean-QIT), by Xin Wang, Chengkai
  Zhu, Ziao Tang and Lei Zhang of the QuAIR group, with Guocheng Zhen, Yimeng Cao, Yusheng Zhao,
  Ranyiliu Chen and Xuanqiang Zhao. It accompanies *Lean-QIT: Towards a Formal Infrastructure for
  Quantum Information Theory* ([arXiv:2607.09632](https://arxiv.org/abs/2607.09632)).
* `QuantumLib/CliffordProject/`: the [Clifford project](https://github.com/marozols/clifford-project),
  by participants of the Lean seminar at CWI and the University of Amsterdam coordinated by Māris
  Ozols and Carli Bruinsma; `QuantumLib/CliffordProject/INTEGRATION.md` lists them.
* `QuantumLib/LeanQuantum/`: [Lean-Quantum](https://github.com/Hayata-Yamasaki-Group/lean-quantum),
  by Kazumi Kasaura, Kei Tsukamoto, Kento Mori, Risa Mizuno, Takahiro Namatame, Yuta Oriike,
  Masaya Taniguchi, Sho Sonoda and Hayata Yamasaki. It accompanies *Lean-Quantum: Toward
  AI-Assisted Formalization of Quantum Information* ([arXiv:2607.05492](https://arxiv.org/abs/2607.05492)).
  Its trace inequalities are in physlib, under `QuantumInfo/ForMathlib/HayataGroup/`.
