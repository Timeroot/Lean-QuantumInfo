/-
Copyright (c) 2025 Hayata Yamasaki. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kazumi Kasaura, Hayata Yamasaki
-/
module

public import QuantumLib.Core
public import QuantumLib.LeanQuantum.Operators.HaarUnitary
public import QuantumLib.LeanQuantum.Entropy.YoungInequality
public import QuantumLib.LeanQuantum.Entropy.SandwichedRenyi.Defs
public import QuantumLib.LeanQuantum.Entropy.SandwichedRenyi.QuasiJensen
public import QuantumLib.LeanQuantum.Entropy.SandwichedRenyi.NonNeg
public import QuantumLib.LeanQuantum.Entropy.SandwichedRenyi.Umegaki
public import QuantumLib.LeanQuantum.Bridge

/-! # Lean-Quantum development

The Hayata Yamasaki group's Lean-Quantum: the sandwiched Rényi relative entropy of operators on a
finite-dimensional Hilbert space, its data-processing inequality (Frank–Lieb) for
`α ∈ [1/2, 1) ∪ (1, ∞)`, and its limits, with their own data-processing inequalities: the Umegaki
relative entropy as `α → 1` and the max-relative entropy as `α → ∞`. Along the way it proves the
trace Young inequality and builds the Haar measure on the unitary group, with the twirl.
`QuantumLib.LeanQuantum.Bridge` identifies these relative entropies with physlib's `D̃_ α` and `𝐃`
on density operators, and so proves physlib's data-processing inequality for every `α ≥ 1/2`
and every channel, and the joint convexity of `D̃_ α` for `α ∈ [1/2, 1)`.
`QuantumLib/LeanQuantum/INTEGRATION.md` records how the rest lines up with QuantumLib.
-/
