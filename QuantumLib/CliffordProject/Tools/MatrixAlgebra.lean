/-
Copyright (c) 2026 The Clifford Project authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: William Hasley
-/
module

public import Mathlib.Algebra.Ring.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Data.Matrix.Reflection

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Complex.Basic

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.RingTheory.RootsOfUnity.Complex
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Matrix algebra tools

Tools for computing with matrices: an automatic equality check for matrices of finite dimension,
coercions, and notation.

In QuantumLib the coercions and notation are scoped to `MatrixAlgebraTools`, which the Clifford
project chapters open, so that they do not apply in the rest of the library.
-/

@[expose] public section

namespace MatrixAlgebraTools

/-
    Finite matrix computation
-/

theorem MatrixProductRepresentation {R : Type} [Ring R] {m n o : ℕ}
  (M : Matrix (Fin m) (Fin n) R) (N : Matrix (Fin n) (Fin o) R) :
  ∀ i : (Fin m), ∀ k : (Fin o), (M * N) i k = ∑ j : (Fin n), (M i j) * (N j k) :=
  by intro i j; rfl

theorem MatrixVectorProductRepresentation {R : Type} [Ring R] {m n : ℕ}
  (M : Matrix (Fin m) (Fin n) R) (v : Fin n → R) :
  ∀ i : (Fin m), (M.mulVec v) i = ∑ j : (Fin n), (M i j) * (v j) :=
  by intro i; rfl

macro "matrix_equality" : tactic => `(tactic| ext i j <;> simp <;> rw[MatrixProductRepresentation, MatrixProductRepresentation] <;> apply Complex.ext <;> fin_cases i <;> fin_cases j )


/-
    Unit complex to Complex coercion
-/

scoped instance : Coe ℂˣ ℂ where
  coe := fun z => z.val

/-
    Tuple to vector coercion
-/


variable {R : Type} [CommRing R]

scoped instance : Coe (R × R) ((Fin 2) → R) where
  coe := fun p => ![p.1, p.2]


scoped instance : Coe ((Fin 2) → R) (R × R) where
  coe := fun f => (f 0, f 1)


/-
    Matrix indexed by (Fin d) extensionality
-/

def FinBasisVector {d : ℕ} [NeZero d] (i : ZMod d) :
  ZMod d → R := fun k => if (k = i) then 1 else 0
scoped notation "e_" i => FinBasisVector i

def MatrixFromBasisImage {d : ℕ} [NeZero d]
  (f : (ZMod d) → ((ZMod d) → R)) : Matrix (ZMod d) (ZMod d) R :=
  (Matrix.of f).transpose

omit [CommRing R] in
theorem FinMatrixBasisExt {d : ℕ} [NeZero d]
  (f1 f2 : (ZMod d) → ((ZMod d) → R)) :
  ((MatrixFromBasisImage f1) = (MatrixFromBasisImage f2)) ↔ (f1 = f2) :=
  by apply Iff.intro; intro h; unfold MatrixFromBasisImage at h; simp at h; apply h; intro h; rw[h]


/-
    Notations
-/

scoped postfix:max "†" => Matrix.conjTranspose

end MatrixAlgebraTools
