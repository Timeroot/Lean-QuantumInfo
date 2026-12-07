/-
Copyright (c) 2026 The Clifford Project authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Māris Ozols
-/
module

public import QuantumLib.CliffordProject.Tools.MatrixAlgebra
public import QuantumLib.CliffordProject.Chapters.RootsOfUnity
public import QuantumLib.CliffordProject.Chapters.SymplecticForm
public import QuantumLib.CliffordProject.Chapters.Pauli
public import QuantumLib.CliffordProject.Chapters.Displacement
public import QuantumLib.CliffordProject.Chapters.Clifford
public import QuantumLib.CliffordProject.Chapters.SymplecticAction
public import QuantumLib.CliffordProject.Chapters.WeylRepresentation
public import QuantumLib.CliffordProject.Chapters.CliffordGroupStructure

/-!
# Clifford project

A formalization of the structure theorem for the single-qudit Clifford group, for a dimension
`d` that is an odd prime, following Sections 2 and 3 of D. M. Appleby, *SIC-POVMs and the
Extended Clifford Group*, J. Math. Phys. 46, 052107 (2005), arXiv:quant-ph/0412001.

The chapters, in order:

* `Chapters.RootsOfUnity`: the roots of unity `ω = e^{2πi/d}` and `τ = -e^{πi/d}`.
* `Chapters.SymplecticForm`: the symplectic inner product `⟨p, q⟩ = p₂ q₁ - p₁ q₂` on `ℤ_d²`.
* `Chapters.Pauli`: the generalized single-qudit Pauli matrices `X` and `Z`.
* `Chapters.Displacement`: the displacement operators `D_{x,z} = τ^{xz} X^x Z^z` and the
  Pauli (Weyl–Heisenberg) group.
* `Chapters.Clifford`: the Clifford group, as the normalizer of the Pauli group.
* `Chapters.SymplecticAction`: the action of the Clifford group on displacement operators through
  `SL(2, ℤ_d)`.
* `Chapters.WeylRepresentation`: the Weyl (metaplectic) representation `SL(2, ℤ_d) → U(d)`.
* `Chapters.CliffordGroupStructure`: the structure theorem, that the Clifford group modulo phases
  is `SL(2, ℤ_d) ⋉ ℤ_d²`.

The project was developed as a Verso blueprint, by participants of the Lean seminar at CWI and the
University of Amsterdam; each chapter keeps its blueprint text as module documentation.
-/
