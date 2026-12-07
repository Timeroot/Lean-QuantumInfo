/-
Copyright (c) 2026 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alex Meiburg
-/
module

public import QuantumInfo.Channels.CPTP

/-!
# Relabelling and isometry channels

Channels that move a state from one register into another without losing information, together
with the channels that undo them.

* `CPTPOp.ofEquiv e` (physlib's) relabels the basis along `e`; `ofEquiv_symm_comp` and
  `ofEquiv_comp_symm` say that relabelling back undoes it.
* `CPTPOp.ofIsometry W` is the channel `ρ ↦ W ρ Wᴴ` of an isometry `W : Matrix b a ℂ`, `Wᴴ W = 1`,
  embedding `a` into the subspace of `b` spanned by the columns of `W`. `CPTPOp.unIsometry W hW a₀`
  retracts it: it applies `Wᴴ` and sends whatever lies outside the range of `W` to the basis state
  `|a₀⟩`, so that `unIsometry_comp_ofIsometry` holds.

The encoders of `QuantumLib.QECC` are built from these, and so are the channels that Lean-QIT
attaches to a `QIT.ReferenceIsometry` and to a relabelling.
-/

@[expose] public section

open scoped Matrix

namespace QuantumLib

namespace CPTPOp
variable {a b : Type*} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-! ### Relabelling -/

/-- Relabelling by `e` and then by `e.symm` is the identity channel. -/
theorem ofEquiv_symm_comp (e : a ≃ b) :
    CPTPOp.ofEquiv e ∘ₘ CPTPOp.ofEquiv e.symm = CPTPOp.id := by
  apply CPTPOp.funext
  intro ρ
  simp only [CPTPOp.compose_eq, CPTPOp.ofEquiv_apply, Equiv.symm_symm,
    MState.relabel_relabel, Equiv.symm_trans_self, MState.relabel_refl, CPTPOp.id_MState]

/-- Relabelling by `e.symm` and then by `e` is the identity channel. -/
theorem ofEquiv_comp_symm (e : a ≃ b) :
    CPTPOp.ofEquiv e.symm ∘ₘ CPTPOp.ofEquiv e = CPTPOp.id := by
  have := ofEquiv_symm_comp e.symm
  rwa [Equiv.symm_symm] at this

/-! ### Channels from isometries -/

/-- The channel `ρ ↦ W ρ Wᴴ` of an isometry `W : Matrix b a ℂ` (`Wᴴ W = 1`). It embeds the space
`a` into the subspace of `b` spanned by the columns of `W`. -/
noncomputable def ofIsometry (W : Matrix b a ℂ) (hW : W.conjTranspose * W = 1) : CPTPMap a b :=
  CPTPOp.of_kraus_CPTPMap (fun _ : Unit => W) (by simpa using hW)

theorem ofIsometry_map (W : Matrix b a ℂ) (hW : W.conjTranspose * W = 1) (X : Matrix a a ℂ) :
    (ofIsometry W hW).map X = W * X * W.conjTranspose := by
  rw [ofIsometry, CPTPOp.map_of_kraus_CPTPMap, MatrixMap.of_kraus_apply]
  simp

/-- The Kraus operators of `unIsometry`: the adjoint `Wᴴ` of the isometry, together with one
operator per basis vector that dumps the part orthogonal to the range of `W` onto `|a₀⟩`. -/
noncomputable def unIsometryKraus (W : Matrix b a ℂ) (a₀ : a) : Option b → Matrix a b ℂ :=
  fun k => k.elim W.conjTranspose
    fun x => Matrix.single a₀ x (1 : ℂ) * (1 - W * W.conjTranspose)

theorem unIsometryKraus_tp (W : Matrix b a ℂ) (hW : W.conjTranspose * W = 1) (a₀ : a) :
    ∑ k, (unIsometryKraus W a₀ k).conjTranspose * unIsometryKraus W a₀ k = 1 := by
  set Q : Matrix b b ℂ := 1 - W * W.conjTranspose with hQ
  have hP : (W * W.conjTranspose) * (W * W.conjTranspose) = W * W.conjTranspose := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc W.conjTranspose, hW, Matrix.one_mul]
  have hQh : Q.conjTranspose = Q := by
    simp [hQ, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul]
  have hQQ : Q * Q = Q := by
    have h : Q * Q = 1 - W * W.conjTranspose - W * W.conjTranspose
        + (W * W.conjTranspose) * (W * W.conjTranspose) := by
      rw [hQ]
      noncomm_ring
    rw [h, hP, hQ]
    abel
  have hterm : ∀ x : b,
      (unIsometryKraus W a₀ (some x)).conjTranspose * unIsometryKraus W a₀ (some x)
        = Q * Matrix.single x x (1 : ℂ) * Q := by
    intro x
    show (Matrix.single a₀ x (1 : ℂ) * Q).conjTranspose * (Matrix.single a₀ x (1 : ℂ) * Q) = _
    rw [Matrix.conjTranspose_mul, hQh, Matrix.conjTranspose_single, star_one, Matrix.mul_assoc,
      ← Matrix.mul_assoc (Matrix.single x a₀ (1 : ℂ)), Matrix.single_mul_single_same, mul_one,
      ← Matrix.mul_assoc]
  have hnone : (unIsometryKraus W a₀ none).conjTranspose * unIsometryKraus W a₀ none
      = W * W.conjTranspose := by
    show (W.conjTranspose).conjTranspose * W.conjTranspose = _
    rw [Matrix.conjTranspose_conjTranspose]
  rw [Fintype.sum_option, hnone]
  have hsum : ∑ x : b, Q * Matrix.single x x (1 : ℂ) * Q = Q := by
    calc ∑ x : b, Q * Matrix.single x x (1 : ℂ) * Q
        = Q * (∑ x : b, Matrix.single x x (1 : ℂ)) * Q := by
          simp only [Finset.mul_sum, Finset.sum_mul]
      _ = Q * Q := by rw [Matrix.sum_single_one, Matrix.mul_one]
      _ = Q := hQQ
  rw [Finset.sum_congr rfl fun x _ => hterm x, hsum, hQ]
  abel

/-- The retraction of an isometry `W`, as a channel: apply `Wᴴ`, and dump everything orthogonal to
the range of `W` onto the fixed state `|a₀⟩`. It is a left inverse of `ofIsometry W`. -/
noncomputable def unIsometry (W : Matrix b a ℂ) (hW : W.conjTranspose * W = 1) (a₀ : a) :
    CPTPMap b a :=
  CPTPOp.of_kraus_CPTPMap (unIsometryKraus W a₀) (unIsometryKraus_tp W hW a₀)

theorem unIsometry_map (W : Matrix b a ℂ) (hW : W.conjTranspose * W = 1) (a₀ : a)
    (Y : Matrix b b ℂ) :
    (unIsometry W hW a₀).map Y
      = W.conjTranspose * Y * W
        + ∑ x : b, (Matrix.single a₀ x (1 : ℂ) * (1 - W * W.conjTranspose)) * Y *
            (Matrix.single a₀ x (1 : ℂ) * (1 - W * W.conjTranspose)).conjTranspose := by
  rw [unIsometry, CPTPOp.map_of_kraus_CPTPMap, MatrixMap.of_kraus_apply, Fintype.sum_option]
  simp only [unIsometryKraus, Option.elim, Matrix.conjTranspose_conjTranspose]

/-- The retraction really is a left inverse: `unIsometry W ∘ ofIsometry W = id`. -/
theorem unIsometry_comp_ofIsometry (W : Matrix b a ℂ) (hW : W.conjTranspose * W = 1) (a₀ : a) :
    unIsometry W hW a₀ ∘ₘ ofIsometry W hW = CPTPOp.id := by
  have hQW : ((1 : Matrix b b ℂ) - W * W.conjTranspose) * W = 0 := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hW, Matrix.mul_one, sub_self]
  apply CPTPOp.ext_map (ι := a) (κ := a)
  rw [CPTPOp.compose_map, CPTPOp.id_map]
  refine LinearMap.ext fun X => ?_
  rw [LinearMap.comp_apply, LinearMap.id_apply, ofIsometry_map, unIsometry_map]
  have hzero : ∀ x : b,
      (Matrix.single a₀ x (1 : ℂ) * ((1 : Matrix b b ℂ) - W * W.conjTranspose)) *
        (W * X * W.conjTranspose) *
        (Matrix.single a₀ x (1 : ℂ) * ((1 : Matrix b b ℂ) - W * W.conjTranspose)).conjTranspose
          = 0 := by
    intro x
    have h : ((1 : Matrix b b ℂ) - W * W.conjTranspose) * (W * X * W.conjTranspose) = 0 := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hQW]
      simp
    rw [Matrix.mul_assoc (Matrix.single a₀ x (1 : ℂ)), h]
    simp
  rw [Finset.sum_congr rfl fun x _ => hzero x, Finset.sum_const_zero, add_zero,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc, hW, Matrix.one_mul, Matrix.mul_assoc, hW,
    Matrix.mul_one]

end CPTPOp

end QuantumLib
