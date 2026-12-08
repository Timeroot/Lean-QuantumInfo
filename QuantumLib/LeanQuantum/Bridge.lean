/-
Copyright (c) 2026 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg
-/
module

public import QuantumLib.LeanQuantum.Entropy.SandwichedRenyi.NonNeg
public import QuantumLib.LeanQuantum.Entropy.SandwichedRenyi.Umegaki
public import QuantumInfo.Entropy.Relative
public import QuantumInfo.Channels.CPTP

/-!
# LeanQuantum's relative entropies are physlib's

LeanQuantum and physlib both define the sandwiched Rényi relative entropy and the Umegaki relative
entropy, and both prove data processing for them:

* LeanQuantum's `sandwichedRenyiDivNN α ρ σ` and `umegakiRelEntropyNN ρ σ` take unnormalized
  operators `ρ σ : L ℋ` on any qudit, are `EReal`-valued, and are monotone under every
  `E : CPTPOp ℋ 𝒦`, for `α ∈ [1/2, 1) ∪ (1, ∞)` and at `α = 1` respectively.
* physlib's `D̃_ α(ρ‖σ)` and `𝐃(ρ‖σ)` take density operators `ρ σ : DensityOp E` and are
  `ℝ≥0∞`-valued. Its data-processing inequality `sandwichedRenyiEntropy_DPI` is for `α ≥ 1`, and
  for channels `CPTPMap d₁ d₂` between the coordinate spaces `EuclideanSpace ℂ d`.

This file identifies the two on density operators, and combines the two developments into one
data-processing inequality in physlib's terms, `sandwichedRelRentropy_DPI`: for every `α ≥ 1/2`
and every channel `Φ : CPTPOp ℋ 𝒦` between finite-dimensional Hilbert spaces,
`D̃_ α(Φ ρ‖Φ σ) ≤ D̃_ α(ρ‖σ)`. At `α = 1` it is the data-processing inequality for `𝐃`,
`qRelativeEnt_DPI`.

## Conventions

The two definitions agree wherever both are standard, and differ in one convention. For
`0 < α < 1` and supports with `ker σ ⊄ ker ρ`, physlib sets `D̃_ α(ρ‖σ) = ⊤`, while LeanQuantum
follows Frank–Lieb and Müller-Lennert et al. and keeps the finite value
`(α - 1)⁻¹ log Tr (σ^β ρ σ^β)^α`. So `coe_sandwichedRelRentropy_of_lt_one` assumes
`ker σ ≤ ker ρ`, and `sandwichedRelRentropy_DPI` gets the remaining case from `D̃_ α(ρ‖σ) = ⊤`.

## Main results

* `CPTPOp.op_apply`: a channel acts on the operator of a state as its `OpMap`.
* `sandwichedQuasi_re_eq_trace` and `sandwichedRenyiDiv_eq`: LeanQuantum's quasi-entropy and
  divergence, written with physlib's `HermitianOp` operations.
* `coe_sandwichedRelRentropy_of_one_lt`, `coe_sandwichedRelRentropy_of_lt_one` and
  `coe_qRelativeEnt`: the identifications, as `EReal`s.
* `sandwichedRelRentropy_DPI` and `qRelativeEnt_DPI`: data processing for `D̃_ α` with `α ≥ 1/2`,
  and for `𝐃`, under any `CPTPOp`.
* `depolarizingChannel_eq_replacement`: on coordinate spaces, LeanQuantum's depolarizing channel is
  physlib's replacement channel onto the maximally mixed state.
-/

@[expose] public section

open QuantumState

universe u

namespace CPTPOp

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
variable [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [StdBasis ℂ E ι]
variable [Fintype κ] [DecidableEq κ] [StdBasis ℂ F κ]

/-- A channel acts on the operator of a state as its `OpMap`. (`Φ ρ` is defined through density
matrices in the preferred bases; this says the bases drop out.) -/
theorem op_apply (Φ : CPTPOp E F) (ρ : DensityOp E) : (Φ ρ).op.op = Φ.toLinearMap ρ.op.op := by
  apply (StdBasis.toMat ℂ F κ).injective
  change (((Φ.toPTPOp ρ).M : HermitianMat κ ℂ)).mat = _
  rw [PTPOp.M_apply_MState, PTPOp.mat_apply, HPOp.map_eq]
  exact OpMap.toMat_apply_toMat _ _

end CPTPOp

namespace SandwichedRenyiRelativeEntropy

variable {ℋ 𝒦 : Type u} [Qudit ℋ] [Qudit 𝒦]

/-- A density operator lives on a nontrivial space, since its trace is `1`. -/
theorem nontrivial_of_densityOp (ρ : DensityOp ℋ) : Nontrivial ℋ := by
  by_contra h
  rw [not_nontrivial_iff_subsingleton] at h
  have htr := ρ.op_trace
  rw [HermitianOp.trace, show (ρ.op.op : ℋ →ₗ[ℂ] ℋ) = 0 from Subsingleton.elim _ _, map_zero,
    map_zero] at htr
  exact zero_ne_one htr

/-- A nonnegative `HermitianOp` is a nonnegative operator. -/
theorem op_nonneg {A : HermitianOp ℋ} (hA : 0 ≤ A) : (0 : L ℋ) ≤ A.op :=
  (ContinuousLinearMap.nonneg_iff_isPositive _).2 (HermitianOp.zero_le_iff.1 hA)

/-- physlib's real powers of a nonnegative `HermitianOp` are Mathlib's `CFC.rpow`. -/
theorem op_rpow {A : HermitianOp ℋ} (hA : 0 ≤ A) (r : ℝ) : (A ^ r).op = CFC.rpow A.op r := by
  rw [show CFC.rpow A.op r = A.op ^ r from rfl, CFC.rpow_eq_cfc_real (op_nonneg hA)]
  rfl

/-- The trace of a `HermitianOp` is the real part of `Tr`. -/
theorem trace_eq_re_Tr (A : HermitianOp ℋ) : A.trace = (Tr A.op).re :=
  rfl

/-- The support condition `suppLE` is physlib's kernel inclusion. -/
theorem suppLE_iff_ker_le [Nontrivial ℋ] (ρ σ : HermitianOp ℋ) :
    suppLE ρ.op σ.op ↔ σ.ker ≤ ρ.ker :=
  Iff.rfl

/-- LeanQuantum's quasi-entropy is physlib's `Tr (σ^β ρ σ^β)^α`, with `β = (1 - α) / (2α)`. -/
theorem sandwichedQuasi_re_eq_trace {ρ σ : HermitianOp ℋ} (hρ : 0 ≤ ρ) (hσ : 0 ≤ σ) (α : ℝ) :
    (sandwichedQuasi α ρ.op σ.op).re =
      ((ρ.conj ((σ ^ ((1 - α) / (2 * α))).op)) ^ α).trace := by
  have hB : star (σ ^ ((1 - α) / (2 * α))).op = (σ ^ ((1 - α) / (2 * α))).op :=
    (σ ^ ((1 - α) / (2 * α))).H.star_eq
  rw [trace_eq_re_Tr, op_rpow (HermitianOp.conj_nonneg hρ _), HermitianOp.op_conj, hB,
    op_rpow hσ, sandwichedQuasi]

/-- On density operators, LeanQuantum's divergence is the expression in physlib's definition of
`D̃_ α`. -/
theorem sandwichedRenyiDiv_eq (α : ℝ) (ρ σ : DensityOp ℋ) :
    sandwichedRenyiDiv α ρ.op.op σ.op.op =
      ((ρ.op.conj ((σ.op ^ ((1 - α) / (2 * α))).op)) ^ α).trace.log / (α - 1) := by
  have htr : (Tr ρ.op.op).re = 1 := ρ.op_trace
  rw [sandwichedRenyiDiv, sandwichedQuasi_re_eq_trace ρ.op_nonneg σ.op_nonneg, htr, div_one,
    one_div, inv_mul_eq_div]

/-- physlib's relative entropies are finite values `⟨v, _⟩ : ℝ≥0` in `ℝ≥0∞`; as an `EReal`, such a
value is `v`. -/
private theorem coe_ofNNReal_mk (v : ℝ) (hv : 0 ≤ v) :
    ((ENNReal.ofNNReal ⟨v, hv⟩ : ENNReal) : EReal) = (v : EReal) :=
  rfl

/-- On density operators, `D̃_ α` is `sandwichedRenyiDivNN` for `α > 1`. -/
theorem coe_sandwichedRelRentropy_of_one_lt [Nontrivial ℋ] {α : ℝ} (hα : 1 < α)
    (ρ σ : DensityOp ℋ) :
    (D̃_ α(ρ‖σ) : EReal) = sandwichedRenyiDivNN α ρ.op.op σ.op.op := by
  rw [SandwichedRelRentropy, dif_pos (by linarith), sandwichedRenyiDivNN]
  by_cases h : σ.op.ker ≤ ρ.op.ker
  · have hLQ : ¬((1 < α ∧ ¬suppLE ρ.op.op σ.op.op) ∨
        (α < 1 ∧ ρ.op.op ≠ 0 ∧ (sandwichedQuasi α ρ.op.op σ.op.op).re = 0)) := by
      rintro (⟨-, h'⟩ | ⟨h', -⟩)
      · exact h' h
      · linarith
    rw [dif_pos h, if_neg hLQ, coe_ofNNReal_mk, if_neg hα.ne', sandwichedRenyiDiv_eq]
  · rw [dif_neg h, if_pos (Or.inl ⟨hα, h⟩), EReal.coe_ennreal_top]

/-- On density operators with `ker σ ≤ ker ρ`, `D̃_ α` is `sandwichedRenyiDivNN` for
`0 < α < 1`. (Without the kernel inclusion physlib's value is `⊤` and LeanQuantum's is finite.) -/
theorem coe_sandwichedRelRentropy_of_lt_one [Nontrivial ℋ] {α : ℝ} (hα₀ : 0 < α) (hα : α < 1)
    (ρ σ : DensityOp ℋ) (h : σ.op.ker ≤ ρ.op.ker) :
    (D̃_ α(ρ‖σ) : EReal) = sandwichedRenyiDivNN α ρ.op.op σ.op.op := by
  have hρ0 : ρ.op.op ≠ 0 := fun h0 ↦ by
    have htr := ρ.op_trace
    rw [trace_eq_re_Tr, h0, map_zero, Complex.zero_re] at htr
    exact zero_ne_one htr
  have hQ := sandwichedQuasi_re_ne_zero_of_suppLE hα₀ (op_nonneg ρ.op_nonneg)
    (op_nonneg σ.op_nonneg) h hρ0
  have hLQ : ¬((1 < α ∧ ¬suppLE ρ.op.op σ.op.op) ∨
      (α < 1 ∧ ρ.op.op ≠ 0 ∧ (sandwichedQuasi α ρ.op.op σ.op.op).re = 0)) := by
    rintro (⟨h', -⟩ | ⟨-, -, h'⟩)
    · linarith
    · exact hQ h'
  rw [SandwichedRelRentropy, dif_pos hα₀, sandwichedRenyiDivNN, dif_pos h, if_neg hLQ,
    coe_ofNNReal_mk, if_neg hα.ne, sandwichedRenyiDiv_eq]

/-- On density operators, physlib's `𝐃` is LeanQuantum's Umegaki relative entropy. -/
theorem coe_qRelativeEnt [Nontrivial ℋ] (ρ σ : DensityOp ℋ) :
    (𝐃(ρ‖σ) : EReal) = umegakiRelEntropyNN ρ.op.op σ.op.op := by
  rw [qRelativeEnt, SandwichedRelRentropy, dif_pos one_pos, umegakiRelEntropyNN]
  by_cases h : σ.op.ker ≤ ρ.op.ker
  · have htr : (Tr ρ.op.op).re = 1 := ρ.op_trace
    rw [dif_pos h, if_pos ((suppLE_iff_ker_le _ _).2 h), coe_ofNNReal_mk, if_pos rfl, umegakiNorm,
      htr, div_one]
    rfl
  · rw [dif_neg h, if_neg ((suppLE_iff_ker_le _ _).not.2 h), EReal.coe_ennreal_top]

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [StdBasis ℂ ℋ ι]
variable [Fintype κ] [DecidableEq κ] [StdBasis ℂ 𝒦 κ]

/-- **Data processing for the quantum relative entropy**, under any channel between
finite-dimensional Hilbert spaces: `𝐃(Φ ρ‖Φ σ) ≤ 𝐃(ρ‖σ)`. From LeanQuantum's
`umegakiRelEntropyNN_monotone`. -/
theorem qRelativeEnt_DPI (Φ : CPTPOp ℋ 𝒦) (ρ σ : DensityOp ℋ) : 𝐃(Φ ρ‖Φ σ) ≤ 𝐃(ρ‖σ) := by
  have := nontrivial_of_densityOp ρ
  have := nontrivial_of_densityOp (Φ ρ)
  rw [← EReal.coe_ennreal_le_coe_ennreal_iff, coe_qRelativeEnt, coe_qRelativeEnt,
    CPTPOp.op_apply, CPTPOp.op_apply]
  exact umegakiRelEntropyNN_monotone Φ (op_nonneg ρ.op_nonneg) (op_nonneg σ.op_nonneg)

/-- **Data processing for the sandwiched Rényi relative entropy**, for every `α ≥ 1/2` and under
any channel between finite-dimensional Hilbert spaces: `D̃_ α(Φ ρ‖Φ σ) ≤ D̃_ α(ρ‖σ)`. From
LeanQuantum's `sandwichedRenyiDivNN_monotone` for `α ≠ 1`, and `qRelativeEnt_DPI` at `α = 1`.
physlib's `sandwichedRenyiEntropy_DPI` is the case `α ≥ 1` with `Φ : CPTPMap d₁ d₂`. -/
theorem sandwichedRelRentropy_DPI {α : ℝ} (hα : 1 / 2 ≤ α) (Φ : CPTPOp ℋ 𝒦)
    (ρ σ : DensityOp ℋ) : D̃_ α(Φ ρ‖Φ σ) ≤ D̃_ α(ρ‖σ) := by
  have := nontrivial_of_densityOp ρ
  have := nontrivial_of_densityOp (Φ ρ)
  have hρ := op_nonneg ρ.op_nonneg
  have hσ := op_nonneg σ.op_nonneg
  rcases lt_trichotomy α 1 with hlt | rfl | hgt
  · have hα₀ : 0 < α := by linarith
    by_cases h : σ.op.ker ≤ ρ.op.ker
    · have hΦ : (Φ σ).op.ker ≤ (Φ ρ).op.ker := by
        rw [← suppLE_iff_ker_le, CPTPOp.op_apply, CPTPOp.op_apply]
        exact suppLE_of_CPTP Φ hρ hσ h
      rw [← EReal.coe_ennreal_le_coe_ennreal_iff, coe_sandwichedRelRentropy_of_lt_one hα₀ hlt _ _ hΦ,
        coe_sandwichedRelRentropy_of_lt_one hα₀ hlt _ _ h, CPTPOp.op_apply, CPTPOp.op_apply]
      exact sandwichedRenyiDivNN_monotone Φ hα hlt.ne hρ hσ
    · have htop : D̃_ α(ρ‖σ) = ⊤ := by
        rw [SandwichedRelRentropy, dif_pos hα₀, dif_neg h]
      rw [htop]
      exact le_top
  · exact qRelativeEnt_DPI Φ ρ σ
  · rw [← EReal.coe_ennreal_le_coe_ennreal_iff, coe_sandwichedRelRentropy_of_one_lt hgt,
      coe_sandwichedRelRentropy_of_one_lt hgt, CPTPOp.op_apply, CPTPOp.op_apply]
    exact sandwichedRenyiDivNN_monotone Φ hα hgt.ne' hρ hσ

/-- On coordinate spaces, the depolarizing channel `γ ↦ (Tr γ / d) • 1` is physlib's replacement
channel onto the maximally mixed state. -/
theorem depolarizingChannel_eq_replacement {a b : Type u} [Fintype a] [DecidableEq a] [Nonempty a]
    [Fintype b] [DecidableEq b] [Nonempty b] :
    depolarizingChannel (EuclideanSpace ℂ a) (EuclideanSpace ℂ b) =
      CPTPOp.replacement (dIn := a) MState.uniform := by
  refine CPTPOp.ext (OpMap.toMat_injective (ι := a) (κ := b) (LinearMap.ext fun M ↦ ?_))
  change _ = (CPTPOp.replacement (dIn := a) (MState.uniform : MState b)).map M
  have htr : Tr ((StdBasis.toMat ℂ (EuclideanSpace ℂ a) a).symm M) = M.trace := by
    rw [Tr_apply, ← StdBasis.trace_toMat, StarAlgEquiv.apply_symm_apply]
  have hu : (MState.uniform : MState b).m = ((Fintype.card b : ℂ)⁻¹) • (1 : Matrix b b ℂ) := by
    rw [← DensityOp.mat_M, MState.uniform, MState.coe_ofClassical, HermitianMat.diagonal_mat]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp [ProbDistribution.uniform_def]
    · simp [hij]
  rw [CPTPOp.replacement_map, OpMap.toMat_apply, depolarizingChannel_apply, map_smul, map_one, htr,
    hu, finrank_euclideanSpace, smul_smul, div_eq_mul_inv]

end SandwichedRenyiRelativeEntropy
