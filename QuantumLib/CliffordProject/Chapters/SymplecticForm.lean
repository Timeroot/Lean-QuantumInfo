/-
Copyright (c) 2026 The Clifford Project authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Māris Ozols, Joppe Stokvis, Carli Bruinsma, William Hasley, Daan Planken
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import QuantumLib.CliffordProject.Chapters.RootsOfUnity
public import QuantumLib.CliffordProject.Tools.MatrixAlgebra

/-!
# Symplectic form

This chapter of the Clifford project blueprint was converted from Verso: its items, with their
natural-language statements and proofs, are module documentation next to the Lean code.

**Blueprint group `symplectic_form`.**
Basic properties of the symplectic inner product.

Throughout this section we assume that $\mathsf{R}$ is a commutative Ring.
-/

@[expose] public section

open MatrixAlgebraTools

namespace CliffordProject

variable {R : Type} [CommRing R]

/-!
Below we define the symplectic inner product or symplectic form on $\mathsf{R}$.

**Definition `symplectic_inner_product`** (owner: Māris Ozols).
The *symplectic inner product* of $\p = (p_1, p_2)$ and $\q = (q_1, q_2)$ in $ℤ_d^2$ is
$$\braket{\p,\q} := p_2 q_1 - p_1 q_2.$$
-/

def symp {R : Type*} [CommRing R] (p q : R × R) : R :=
  p.2 * q.1 - p.1 * q.2

scoped notation "⟨" a "," b "⟩" => symp a b

/-!
The symplectic inner product is antisymmetric.

**Lemma `symp_antisymmetric`** (owner: Māris Ozols).
For all $\p,\q ∈ ℤ_d^2$,
$\braket{\p,\q} = -\braket{\q,\p}.$

*Proof of `symp_antisymmetric`.*
$\braket{\p,\q} = p_2 q_1 - p_1 q_2 = - (q_2 p_1 - q_1 p_2) = -\braket{\q,\p}.$
-/

lemma symp_antisymmetric (p q : R × R) :
  ⟨p, q⟩ = -⟨q, p⟩ := by unfold symp; ring

/-!
Every vector is isotropic under the symplectic inner product.

**Lemma `self_eq_zero`** (owner: Joppe Stokvis).
For any $\p ∈ ℤ_d^2$,
$\braket{\p,\p} = 0.$

*Proof of `self_eq_zero`.*
$\braket{\p,\p} = p_2 p_1 - p_1 p_2 = 0.$
-/

@[simp]
lemma self_eq_zero (p : R × R) : ⟨p, p⟩ = 0 :=
  by unfold symp; ring

/-!
The symplectic inner product is additive in the first and second argument.

**Lemma `symp_add_left`** (owner: Daan Planken).
For all $\p, \p', \q ∈ ℤ_d^2$,
$$\braket{\p + \p', \q} = \braket{\p,\q} + \braket{\p',\q}.$$
-/

@[simp]
lemma symp_add_left (p p' q : R × R) :
  ⟨p + p', q⟩ = ⟨p, q⟩ + ⟨p', q⟩  := by unfold symp; simp; ring

/-!
**Lemma `symp_add_right`** (owner: William Hasley).
For all $\p, \q, \q' ∈ ℤ_d^2$,
$$\braket{\p, \q + \q'} = \braket{\p,\q} + \braket{\p,\q'}.$$
-/

@[simp]
lemma symp_add_right (p q q' : R × R) :
  ⟨p, (q + q')⟩ = ⟨p, q ⟩ + ⟨p, q'⟩ := by unfold symp; simp; ring

/-!
Constants can be pulled out of the first and second argument.

**Lemma `symp_smul_left`** (owner: William Hasley).
For all $c ∈ ℤ_d$ and $\p, \q ∈ ℤ_d^2$,
$$\braket{c\p, \q} = c\braket{\p,\q}.$$
-/

@[simp]
lemma symp_smul_left (c : R) (p q : R × R) :
  ⟨(c • p), q⟩ = c * ⟨p, q⟩ := by unfold symp; simp; ring

/-!
**Lemma `symp_smul_right`** (owner: William Hasley).
For all $c ∈ ℤ_d$ and $\p, \q ∈ ℤ_d^2$,
$$\braket{\p, c\q} = c\braket{\p,\q}.$$
-/

@[simp]
lemma symp_smul_right (c : R) (p q : R × R) :
  ⟨p, (c • q)⟩ = c * ⟨p, q⟩ := by unfold symp; simp; ring

/-!
If both arguments of the symplectic inner product are transformed by a linear map $F$, the value gets multiplied by $\det F$.
We first rely on the usual coercion between tuples and two-dimensional vectors to define Matrix multiplication over $\mathsf{R}^2$
-/

@[simp]
def pair_apply_mat (F : Matrix (Fin 2) (Fin 2) R) (p : R × R) : R × R
  := F.mulVec p

@[simp]
lemma pair_apply_mat_alg
  (F : Matrix (Fin 2) (Fin 2) R)
  (p : R × R) :
  pair_apply_mat F p = ((F 0 0) * p.1 + (F 0 1) * p.2,
                        (F 1 0) * p.1 + (F 1 1) * p.2)
  := by simp; rw[MatrixVectorProductRepresentation];
        simp; rw[MatrixVectorProductRepresentation]; simp

/-!
**Lemma `symp_det`** (owner: William Hasley).
For any matrix $F \in \mathrm{M}_2(ℤ_d)$ and vectors $\p, \q \in ℤ_d^2$,
$$\langle F\p, F\q \rangle = (\det F) \langle \p, \q \rangle.$$

*Proof of `symp_det`.*
If $F = \bigl(\begin{smallmatrix} \alpha & \beta \\ \gamma & \delta \end{smallmatrix}\bigr)$ and $\p = (p_1, \, p_2)^T$ then
$$F\p = (\alpha p_1 + \beta p_2, \, \gamma p_1 + \delta p_2)^T.$$
After applying $F$ the symplectic inner product evaluates to
$$\begin{aligned}
\langle F\p, F\q\rangle
  &= (\gamma p_1 + \delta p_2)(\alpha q_1 + \beta q_2) - (\alpha p_1 + \beta p_2)(\gamma q_1 + \delta q_2) \\
  &= (\alpha\delta - \beta\gamma)(p_2 q_1 - p_1 q_2) \\
  &= (\det F)\langle \p, \q\rangle.
\end{aligned}$$
-/

lemma symp_det (F : Matrix (Fin 2) (Fin 2) R)
  (p q : R × R) :
    ⟨(pair_apply_mat F p), (pair_apply_mat F q)⟩ =
      Matrix.det F * ⟨p, q⟩ :=
    by calc
      symp (pair_apply_mat F p) (pair_apply_mat F q) =
      symp ((F 0 0) * p.1 + (F 0 1) * p.2,
         (F 1 0) * p.1 + (F 1 1) * p.2)
         ((F 0 0) * q.1 + (F 0 1) * q.2,
         (F 1 0) * q.1 + (F 1 1) * q.2)
         := by rw[pair_apply_mat_alg, pair_apply_mat_alg];
      _ = (((F 1 0) * p.1 + (F 1 1) * p.2) *
        ((F 0 0) * q.1 + (F 0 1) * q.2)) -
        (((F 1 0) * q.1 + (F 1 1) * q.2) *
        ((F 0 0) * p.1 + (F 0 1) * p.2))
        := by unfold symp; simp; ring
      _ = ((F 0 0) * (F 1 1) - (F 1 0) * (F 0 1)) *
        (p.2 * q.1 - p.1 * q.2 )
        := by ring
      _ = (Matrix.det F) * (symp p q)
        := by symm; unfold symp; rw [Matrix.det_fin_two]; ring

/-!
Adjoint property of the symplectic inner product.
Properties on matrices of the Special Linear Group
-/

def SpecialLinearInverse (F : Matrix.SpecialLinearGroup (Fin 2) R)
  : Matrix.SpecialLinearGroup (Fin 2) R := Matrix.SpecialLinearGroup.hasInv.inv F

lemma MatrixMulToDoubleApply
  (F G : Matrix (Fin 2) (Fin 2) R)
  (p : R × R) : pair_apply_mat F (pair_apply_mat G p) = pair_apply_mat (F * G) p
  := by unfold pair_apply_mat; rw[<- Matrix.mulVec_mulVec]; rfl

@[simp]
lemma SpecialLinearDet
  (F : Matrix.SpecialLinearGroup (Fin 2) R):
  Matrix.det (CoeFun.coe F) = 1 := by apply F.prop

lemma FactorByInverse (F : Matrix.SpecialLinearGroup (Fin 2) R)
  (p : R × R) : pair_apply_mat ↑((F * F⁻¹) :
    Matrix.SpecialLinearGroup (Fin 2) R) p = p :=
  by rw[mul_inv_cancel F]; simp

/-!
**Lemma `symp_adjoint`** (owner: William Hasley).
If $F ∈ \SL(2,ℤ_d)$ then
$$\braket{\p,F\q} \equiv \braket{F^{-1}\p,\q} \pmod{d}$$
for all $\p,\q ∈ ℤ$.

*Proof of `symp_adjoint`.*
Since $F$ is invertible, one can write $p = FF^{-1}p$. Hence,
$$\begin{align*}
  \langle p, F q \rangle &= \langle FF^{-1}p , F q \rangle \\
  &= (\det F) \langle F^{-1}p, q \rangle\\
  &=\langle F^{-1}p, q \rangle
  \end{align*}$$
-/

lemma symp_adjoint
  (F : Matrix.SpecialLinearGroup (Fin 2) R)
  (p q : R × R) :
  (⟨p, (pair_apply_mat F q)⟩) =
    (⟨(pair_apply_mat (SpecialLinearInverse F) p), q⟩)
  := by calc
  ⟨p, (pair_apply_mat F q)⟩ =
  ⟨ (pair_apply_mat ((F * (SpecialLinearInverse F))
      : Matrix.SpecialLinearGroup (Fin 2) R) p)
    , (pair_apply_mat  F q)⟩
    := by symm; unfold SpecialLinearInverse; rw [FactorByInverse]
  _ = (Matrix.det
        (Matrix.SpecialLinearGroup.instCoeFun.coe F)) *
    symp (pair_apply_mat (SpecialLinearInverse F) p) q
    := by rw[Matrix.SpecialLinearGroup.coe_mul]; rw[<- MatrixMulToDoubleApply]; apply symp_det
  _ = symp (pair_apply_mat (SpecialLinearInverse F) p) q
    := by rw[SpecialLinearDet]; simp

end CliffordProject
