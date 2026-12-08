/-
Copyright (c) 2026 QuAIR.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: QuAIR Team
-/

module

public import QuantumLib.Core.ForMathlib.Matrix
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Positive semidefinite square roots

This module provides the matrix-level QIT wrappers around mathlib's continuous
functional calculus square root, the inverse square root on the support, and
real matrix powers, with the trace of a real power as a sum over eigenvalues
(`Matrix.trace_rpow_eq_sum_eigenvalues`).  It is quantum-state independent and
may be consumed by other `QIT.Util` developments without importing the state
layer.
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder

namespace QIT

universe u v

noncomputable section

variable {a : Type u} [Fintype a] [DecidableEq a]

/-- The positive semidefinite square root of a finite complex matrix. -/
def psdSqrt (M : CMatrix a) : CMatrix a :=
  CFC.sqrt M

/-- The square root returned by `psdSqrt` is positive semidefinite. -/
theorem psdSqrt_pos (M : CMatrix a) :
    (psdSqrt M).PosSemidef := by
  exact Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)

/-- The square root returned by `psdSqrt` is Hermitian. -/
theorem psdSqrt_isHermitian (M : CMatrix a) :
    (psdSqrt M).IsHermitian :=
  (psdSqrt_pos M).isHermitian

/-- `psdSqrt M` squares back to a positive semidefinite matrix `M`. -/
theorem psdSqrt_mul_self_of_posSemidef {M : CMatrix a} (hM : M.PosSemidef) :
    psdSqrt M * psdSqrt M = M := by
  simpa [psdSqrt, sq] using (CFC.sq_sqrt M hM.nonneg)

/-- The square root of a nonnegative real multiple of the identity. -/
theorem psdSqrt_real_smul_one {a : Type u} [Fintype a] [DecidableEq a]
    {r : ℝ} (hr : 0 ≤ r) :
    psdSqrt (((r : ℂ) • (1 : CMatrix a))) =
      ((Real.sqrt r : ℝ) : ℂ) • (1 : CMatrix a) := by
  have hscalar : ∀ s : ℝ, 0 ≤ s →
      ((s : ℂ) • (1 : CMatrix a)) = algebraMap NNReal (CMatrix a) s.toNNReal := by
    intro s hs
    rw [Algebra.algebraMap_eq_smul_one]
    ext i j
    simp [NNReal.smul_def, Real.coe_toNNReal s hs]
  rw [hscalar r hr, hscalar _ (Real.sqrt_nonneg r), Real.sqrt, Real.toNNReal_coe, psdSqrt,
    CFC.sqrt_algebraMap]

/-- A nonnegative real scalar comes out of the square root as its own square root. -/
theorem psdSqrt_real_smul {a : Type u} [Fintype a] [DecidableEq a]
    {r : ℝ} (hr : 0 ≤ r) {M : CMatrix a} (hM : M.PosSemidef) :
    psdSqrt (((r : ℂ) • M)) =
      ((Real.sqrt r : ℝ) : ℂ) • psdSqrt M := by
  let S : CMatrix a := ((Real.sqrt r : ℝ) : ℂ) • psdSqrt M
  have hSsq : S * S = ((r : ℂ) • M) := by
    dsimp [S]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hr,
      psdSqrt_mul_self_of_posSemidef hM]
  have hSpos : S.PosSemidef := by
    have hscalar : (0 : ℂ) ≤ ((Real.sqrt r : ℝ) : ℂ) := by
      exact_mod_cast Real.sqrt_nonneg r
    exact Matrix.PosSemidef.smul (psdSqrt_pos M) hscalar
  change psdSqrt (((r : ℂ) • M)) = S
  simpa [psdSqrt, S] using
    (CFC.sqrt_unique (a := ((r : ℂ) • M)) (b := S) hSsq hSpos.nonneg)

/-! ### Inverse square root on the support -/

/-- The inverse square root of a Hermitian matrix on its support, extended by
zero on the kernel. For a positive-definite matrix this is the ordinary
`(·)^{-1/2}`; for a singular positive semidefinite matrix it acts as the
inverse square root on the range and annihilates the kernel.
[Wilde2011Qst, qit-notes.tex:29363-29415] -/
def psdInvSqrt {a : Type u} [Fintype a] [DecidableEq a]
    (M : CMatrix a) (hM : M.IsHermitian) : CMatrix a :=
  (hM.eigenvectorUnitary : CMatrix a) *
    Matrix.diagonal (fun i : a =>
      if 0 < hM.eigenvalues i
      then (↑(Real.rpow (hM.eigenvalues i) (-(1:ℝ)/2)) : ℂ)
      else (0 : ℂ)) *
      star (hM.eigenvectorUnitary : CMatrix a)

/-- `psdInvSqrt` is positive semidefinite: each eigenvalue-side entry is
`λ^{-1/2} ≥ 0` on the support and `0` on the kernel. -/
theorem psdInvSqrt_posSemidef {a : Type u} [Fintype a] [DecidableEq a]
    (M : CMatrix a) (hM : M.IsHermitian) : (psdInvSqrt M hM).PosSemidef := by
  classical
  unfold psdInvSqrt
  rw [Matrix.IsUnit.posSemidef_star_right_conjugate_iff (Unitary.isUnit_coe :
    IsUnit (hM.eigenvectorUnitary : CMatrix a))]
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  by_cases hi : 0 < hM.eigenvalues i
  · simp only [hi, ↓reduceIte]
    exact_mod_cast le_of_lt (Real.rpow_pos_of_pos hi _)
  · simp only [hi, ↓reduceIte]
    exact le_refl (0 : ℂ)

/-- `psdInvSqrt` is Hermitian. -/
theorem psdInvSqrt_isHermitian {a : Type u} [Fintype a] [DecidableEq a]
    (M : CMatrix a) (hM : M.IsHermitian) : (psdInvSqrt M hM).IsHermitian :=
  (psdInvSqrt_posSemidef M hM).isHermitian

/-- Internal: the sandwich `psdInvSqrt M * M * psdInvSqrt M`, for a positive
semidefinite `M`, equals `U * P * star U` where `P` is the diagonal mask that
is `1` on positive eigenvalues and `0` elsewhere — the spectral support
projector of `M`.
[Wilde2011Qst, qit-notes.tex:29363-29415] -/
theorem psdInvSqrt_support_eq
    {a : Type u} [Fintype a] [DecidableEq a]
    {M : CMatrix a} (hM : M.PosSemidef) :
    psdInvSqrt M hM.isHermitian * M * psdInvSqrt M hM.isHermitian =
      (hM.isHermitian.eigenvectorUnitary : CMatrix a) *
        Matrix.diagonal (fun i : a =>
          if 0 < hM.isHermitian.eigenvalues i then (1 : ℂ) else 0) *
          star (hM.isHermitian.eigenvectorUnitary : CMatrix a) := by
  classical
  let U : CMatrix a := hM.isHermitian.eigenvectorUnitary
  let Λ : CMatrix a := Matrix.diagonal (fun i => (hM.isHermitian.eigenvalues i : ℂ))
  let R : CMatrix a := Matrix.diagonal (fun i : a =>
    if 0 < hM.isHermitian.eigenvalues i
    then (↑(Real.rpow (hM.isHermitian.eigenvalues i) (-(1:ℝ)/2)) : ℂ)
    else (0 : ℂ))
  let P : CMatrix a := Matrix.diagonal (fun i =>
    if 0 < hM.isHermitian.eigenvalues i then (1 : ℂ) else 0)
  have hspec : M = U * Λ * star U := by
    simpa [U, Λ, Function.comp_def, Unitary.conjStarAlgAut_apply]
      using hM.isHermitian.spectral_theorem
  have hU : star U * U = 1 := by
    simp [U, Unitary.coe_star_mul_self hM.isHermitian.eigenvectorUnitary]
  have hRLR : R * Λ * R = P := by
    show Matrix.diagonal (fun i => if 0 < hM.isHermitian.eigenvalues i
          then ↑(Real.rpow (hM.isHermitian.eigenvalues i) (-(1:ℝ)/2)) else (0:ℂ)) *
        Matrix.diagonal (fun i => (hM.isHermitian.eigenvalues i : ℂ)) *
        Matrix.diagonal (fun i => if 0 < hM.isHermitian.eigenvalues i
          then ↑(Real.rpow (hM.isHermitian.eigenvalues i) (-(1:ℝ)/2)) else (0:ℂ)) =
      Matrix.diagonal (fun i => if 0 < hM.isHermitian.eigenvalues i then (1:ℂ) else 0)
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.diagonal_apply]
      by_cases hi : 0 < hM.isHermitian.eigenvalues i
      · -- positive eigenvalue: λ^{-1/2} · λ · λ^{-1/2} = 1.
        simp only [hi, ↓reduceIte]
        have hprod : (↑((hM.isHermitian.eigenvalues i) ^ (-(1:ℝ)/2)) : ℂ) *
            ↑(hM.isHermitian.eigenvalues i) *
            ↑((hM.isHermitian.eigenvalues i) ^ (-(1:ℝ)/2)) = 1 := by
          have hreal : (hM.isHermitian.eigenvalues i) ^ (-(1:ℝ)/2) *
              (hM.isHermitian.eigenvalues i) *
              (hM.isHermitian.eigenvalues i) ^ (-(1:ℝ)/2) = 1 := by
            have hsum : (-(1:ℝ)/2) + -(1:ℝ)/2 = -1 := by ring
            rw [mul_right_comm, ← Real.rpow_add hi, hsum,
              Real.rpow_neg (le_of_lt hi), Real.rpow_one, inv_mul_cancel₀ (ne_of_gt hi)]
          exact_mod_cast hreal
        exact hprod
      · -- non-positive eigenvalue (hence zero by PSD): product is 0.
        have heig_nn : 0 ≤ hM.isHermitian.eigenvalues i := hM.eigenvalues_nonneg i
        have heig_zero : hM.isHermitian.eigenvalues i = 0 := by linarith
        rw [heig_zero]
        simp
    · -- off-diagonal: a product of diagonal matrices is diagonal.
      simp only [Matrix.diagonal_apply, hij, ↓reduceIte]
  -- `psdInvSqrt M hM.isHermitian` unfolds to `U * R * star U`.
  have hInvSqrt : psdInvSqrt M hM.isHermitian = U * R * star U := by
    simp only [psdInvSqrt, U, R]
  -- The sandwich, written with the unfolded pieces, collapses via the unitary
  -- identity `star U * U = 1` to `U * (R * Λ * R) * star U = U * P * star U`.
  have h1 : (U * R * star U) * (U * Λ * star U) = U * (R * Λ) * star U := by
    calc (U * R * star U) * (U * Λ * star U)
        = U * R * (star U * U) * Λ * star U := by noncomm_ring
      _ = U * R * 1 * Λ * star U := by rw [hU]
      _ = U * (R * Λ) * star U := by noncomm_ring
  have h2 : (U * (R * Λ) * star U) * (U * R * star U) = U * (R * Λ * R) * star U := by
    calc (U * (R * Λ) * star U) * (U * R * star U)
        = U * (R * Λ) * (star U * U) * R * star U := by noncomm_ring
      _ = U * (R * Λ) * 1 * R * star U := by rw [hU]
      _ = U * (R * Λ * R) * star U := by noncomm_ring
  -- Substitute the middle `M` via `hspec`, and the two `psdInvSqrt` flanks
  -- via `hInvSqrt`. The dependent motive (the `M` appears in `hM`'s type)
  -- defeats plain `rw`, so finish by `simp only` with the rewriting lemmas
  -- alone (no `let` expansion, which would loop), then close by `rfl`.
  have key : psdInvSqrt M hM.isHermitian * M * psdInvSqrt M hM.isHermitian
      = U * P * star U := by
    simp only [hInvSqrt, hspec, h1, h2, hRLR]
  exact key

/-- The sandwich `psdInvSqrt M * M * psdInvSqrt M` is positive semidefinite:
it is the spectral projector onto the support of `M`.
[Wilde2011Qst, qit-notes.tex:29363-29415] -/
theorem psdInvSqrt_support_posSemidef
    {a : Type u} [Fintype a] [DecidableEq a]
    {M : CMatrix a} (hM : M.PosSemidef) :
    (psdInvSqrt M hM.isHermitian * M * psdInvSqrt M hM.isHermitian).PosSemidef := by
  rw [psdInvSqrt_support_eq hM]
  rw [Matrix.IsUnit.posSemidef_star_right_conjugate_iff (Unitary.isUnit_coe :
    IsUnit (hM.isHermitian.eigenvectorUnitary : CMatrix a))]
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  by_cases hi : 0 < hM.isHermitian.eigenvalues i <;> simp [hi]

/-- The sandwich `psdInvSqrt M * M * psdInvSqrt M` is Hermitian. -/
theorem psdInvSqrt_support_isHermitian
    {a : Type u} [Fintype a] [DecidableEq a]
    {M : CMatrix a} (hM : M.PosSemidef) :
    (psdInvSqrt M hM.isHermitian * M * psdInvSqrt M hM.isHermitian).IsHermitian :=
  (psdInvSqrt_support_posSemidef hM).isHermitian

/-- The sandwich `psdInvSqrt M * M * psdInvSqrt M` is idempotent: it is the
spectral projector onto the support of `M`, so it squares to itself.
[Wilde2011Qst, qit-notes.tex:29363-29415] -/
theorem psdInvSqrt_support_idempotent
    {a : Type u} [Fintype a] [DecidableEq a]
    {M : CMatrix a} (hM : M.PosSemidef) :
    (psdInvSqrt M hM.isHermitian * M * psdInvSqrt M hM.isHermitian) *
      (psdInvSqrt M hM.isHermitian * M * psdInvSqrt M hM.isHermitian) =
    psdInvSqrt M hM.isHermitian * M * psdInvSqrt M hM.isHermitian := by
  rw [psdInvSqrt_support_eq hM]
  let U : CMatrix a := hM.isHermitian.eigenvectorUnitary
  let P : CMatrix a := Matrix.diagonal (fun i =>
    if 0 < hM.isHermitian.eigenvalues i then (1 : ℂ) else 0)
  have hU : star U * U = 1 := by
    simp [U, Unitary.coe_star_mul_self hM.isHermitian.eigenvectorUnitary]
  have hPP : P * P = P := by
    ext i j
    by_cases hij : i = j
    · subst j
      by_cases hi : 0 < hM.isHermitian.eigenvalues i <;> simp [P, hi]
    · simp [P, hij]
  calc (U * P * star U) * (U * P * star U)
      = U * P * (star U * U) * P * star U := by noncomm_ring
    _ = U * P * 1 * P * star U := by rw [hU]
    _ = U * (P * P) * star U := by noncomm_ring
    _ = U * P * star U := by rw [hPP]

/-- The sandwich `psdInvSqrt M * M * psdInvSqrt M` is bounded above by the
identity: it is an effect (the support projector of `M`).
[Wilde2011Qst, qit-notes.tex:29363-29415] -/
theorem psdInvSqrt_support_le_one
    {a : Type u} [Fintype a] [DecidableEq a]
    {M : CMatrix a} (hM : M.PosSemidef) :
    psdInvSqrt M hM.isHermitian * M * psdInvSqrt M hM.isHermitian ≤ 1 := by
  classical
  rw [psdInvSqrt_support_eq hM]
  rw [Matrix.le_iff]
  have hOne : (1 : CMatrix a) =
      (hM.isHermitian.eigenvectorUnitary : CMatrix a) * 1 *
        star (hM.isHermitian.eigenvectorUnitary : CMatrix a) := by
    let U : CMatrix a := hM.isHermitian.eigenvectorUnitary
    simp
  rw [hOne]
  have hsub :
      (hM.isHermitian.eigenvectorUnitary : CMatrix a) * 1 *
          star (hM.isHermitian.eigenvectorUnitary : CMatrix a) -
        (hM.isHermitian.eigenvectorUnitary : CMatrix a) *
          Matrix.diagonal (fun i => if 0 < hM.isHermitian.eigenvalues i
            then (1 : ℂ) else 0) *
          star (hM.isHermitian.eigenvectorUnitary : CMatrix a) =
        (hM.isHermitian.eigenvectorUnitary : CMatrix a) *
          (1 - Matrix.diagonal (fun i => if 0 < hM.isHermitian.eigenvalues i
            then (1 : ℂ) else 0)) *
          star (hM.isHermitian.eigenvectorUnitary : CMatrix a) := by
    noncomm_ring
  rw [hsub]
  rw [Matrix.IsUnit.posSemidef_star_right_conjugate_iff (Unitary.isUnit_coe :
    IsUnit (hM.isHermitian.eigenvectorUnitary : CMatrix a))]
  have hdiag :
      (1 - Matrix.diagonal (fun i => if 0 < hM.isHermitian.eigenvalues i
          then (1 : ℂ) else 0) : CMatrix a) =
        Matrix.diagonal (fun i =>
          (1 : ℂ) - if 0 < hM.isHermitian.eigenvalues i then (1 : ℂ) else 0) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.diagonal]
    · simp [Matrix.diagonal, hij]
  rw [hdiag]
  rw [Matrix.posSemidef_diagonal_iff]
  intro i
  by_cases hi : 0 < hM.isHermitian.eigenvalues i <;> simp [hi]

/-- Real powers of positive semidefinite matrices are positive semidefinite. -/
theorem cMatrix_rpow_posSemidef {s : ℝ} {A : CMatrix a}
    (_hA : A.PosSemidef) :
    (CFC.rpow A s).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := A) (y := s))

/-- Power-of-power reduction for PSD matrices and nonnegative exponents. -/
theorem cMatrix_rpow_rpow_of_nonneg {A : CMatrix a} (hA : A.PosSemidef)
    {r t s : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) (hrt : r * t = s) :
    CFC.rpow (CFC.rpow A r) t = CFC.rpow A s := by
  rw [show CFC.rpow (CFC.rpow A r) t = CFC.rpow A (r * t) by
    exact CFC.rpow_rpow_of_exponent_nonneg A r t hr ht
      (Matrix.nonneg_iff_posSemidef.mpr hA)]
  rw [hrt]

/-- The trace product of two PSD matrices is nonnegative in real part. -/
theorem cMatrix_trace_mul_posSemidef_re_nonneg {A B : CMatrix a}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ ((A * B).trace).re := by
  let S := psdSqrt A
  have hpsd : (S * B * S).PosSemidef := by
    have h := hB.mul_mul_conjTranspose_same S
    dsimp [S] at h
    rw [psdSqrt_isHermitian A] at h
    exact h
  have htrace : 0 ≤ (S * B * S).trace :=
    Matrix.PosSemidef.trace_nonneg hpsd
  have hEq : (A * B).trace = (S * B * S).trace := by
    have hsqrt : S * S = A := by
      simpa [S] using psdSqrt_mul_self_of_posSemidef hA
    rw [← hsqrt]
    calc
      ((S * S) * B).trace = (S * (S * B)).trace := by
        rw [Matrix.mul_assoc]
      _ = ((S * B) * S).trace := by
        rw [Matrix.trace_mul_comm]
      _ = (S * B * S).trace := by
        rw [Matrix.mul_assoc]
  rw [hEq]
  exact htrace.1

/-- Positive trace functionals preserve Loewner inequalities. -/
theorem cMatrix_trace_mul_le_of_le_posSemidef_left
    {A B W : CMatrix a} (hW : W.PosSemidef) (hAB : A ≤ B) :
    ((W * A).trace).re ≤ ((W * B).trace).re := by
  have hdiff : (B - A).PosSemidef := Matrix.le_iff.mp hAB
  have hnonneg : 0 ≤ ((W * (B - A)).trace).re :=
    cMatrix_trace_mul_posSemidef_re_nonneg hW hdiff
  have htrace :
      ((W * (B - A)).trace).re =
        ((W * B).trace).re - ((W * A).trace).re := by
    simp [Matrix.mul_sub, Matrix.trace_sub]
  rw [htrace] at hnonneg
  linarith

/-- Trace pairing with a fixed positive test matrix is monotone in the Loewner
order. -/
theorem cMatrix_trace_mul_le_of_le_posSemidef_right
    {A B C : CMatrix a} (hC : C.PosSemidef) (hAB : A ≤ B) :
    ((A * C).trace).re ≤ ((B * C).trace).re := by
  have hdiff : (B - A).PosSemidef := Matrix.le_iff.mp hAB
  have hnonneg : 0 ≤ (((B - A) * C).trace).re :=
    cMatrix_trace_mul_posSemidef_re_nonneg hdiff hC
  have htrace :
      (((B - A) * C).trace).re =
        ((B * C).trace).re - ((A * C).trace).re := by
    rw [Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re]
  linarith

end

end QIT

namespace Matrix

/-- The trace of a real power of a positive semidefinite matrix is the sum of the powers of its
eigenvalues. -/
theorem trace_rpow_eq_sum_eigenvalues {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℂ) (hA : A.IsHermitian) (hA0 : 0 ≤ A) (p : ℝ) :
    (CFC.rpow A p).trace = ∑ i, (((hA.eigenvalues i) ^ p : ℝ) : ℂ) := by
  rw [CFC.rpow_eq_pow, CFC.rpow_eq_cfc_real hA0, hA.cfc_eq]
  simp only [IsHermitian.cfc]
  rw [Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self, one_mul,
    trace_diagonal]
  simp [Function.comp_apply]

end Matrix
