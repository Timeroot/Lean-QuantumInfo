# Integration into QuantumLib

Source: <https://github.com/Hayata-Yamasaki-Group/lean-quantum> at `bf1c4f6aaec84948f1a1c76c0728432813404a0f`.

The branch preserves every ancestor of that commit, with original commit IDs,
authors, and messages. A separate relocation commit puts the entire original
repository in `QuantumLib/LeanQuantum/`; a merge then joins it to Core.
The integration commit ports and deduplicates that snapshot using the saved
integration, keeping project-specific theory and examples in this directory.

Core never imports this project. This project imports Core where needed and
does not import the other project folders. Declaration namespaces are unchanged.
The adjacent README and license are the original upstream documents.

## Shared infrastructure

| Previous integrated path | Shared module |
| --- | --- |
| `QuantumLib/Channels/Superoperator.lean` | `QuantumLib/Core/Channels/Superoperator.lean` |
| `QuantumLib/ForMathlib/CFCDeriv.lean` | `QuantumLib/Core/ForMathlib/CFCDeriv.lean` |
| `QuantumLib/ForMathlib/TensorCFC.lean` | `QuantumLib/Core/ForMathlib/TensorCFC.lean` |
| `QuantumLib/States/Qudit.lean` | `QuantumLib/Core/States/Qudit.lean` |

Like the rest of Core, these four files are modules (`module`, `public import`), and so is every
file in this directory. `Matrix.trace_rpow_eq_sum_eigenvalues`, which this project proved at the
top of `Entropy/YoungInequality.lean`, is now in `QuantumLib/Core/ForMathlib/Matrix/PosSqrt.lean`,
where Lean-QIT's `QIT.psdTracePower_eq_sum_eigenvalues_rpow`, the same statement for the real
part, is derived from it.

## Relative entropies shared with physlib

On density operators, this project's sandwiched Rényi and Umegaki relative entropies are physlib's
`D̃_ α` and `𝐃`. `Bridge.lean` proves the identifications, as `EReal`s, for `ρ σ : DensityOp ℋ`:

| This project | physlib | Theorem |
| --- | --- | --- |
| `sandwichedRenyiDivNN α ρ σ`, `α > 1` | `D̃_ α(ρ‖σ)` | `coe_sandwichedRelRentropy_of_one_lt` |
| `sandwichedRenyiDivNN α ρ σ`, `0 < α < 1`, `ker σ ≤ ker ρ` | `D̃_ α(ρ‖σ)` | `coe_sandwichedRelRentropy_of_lt_one` |
| `umegakiRelEntropyNN ρ σ` | `𝐃(ρ‖σ)` | `coe_qRelativeEnt` |

The kernel inclusion for `α < 1` reflects a difference in convention: physlib sets
`D̃_ α(ρ‖σ) = ⊤` whenever `ker σ ⊄ ker ρ`, while this project keeps the finite Frank–Lieb value
below `α = 1`. With the identifications, this project's data-processing inequalities give physlib's
for every `α ≥ 1/2` and every channel `Φ : CPTPOp ℋ 𝒦` between finite-dimensional Hilbert spaces:
`sandwichedRelRentropy_DPI`, and `qRelativeEnt_DPI` at `α = 1`. physlib's own
`DensityOp.sandwichedRenyiEntropy_DPI` covers `α ≥ 1` for the same channels, and
`DensityOp.qRelativeEnt_DPI` is its case `α = 1`.

Joint convexity goes the same way. physlib works with the trace functional
`Q̃_ α(ρ‖σ) = Tr (σ^β ρ σ^β)^α` of states `ρ σ : MState d`, and proves it jointly convex for
`α > 1` (`sandwichedTraceFunctional_jointly_convex`). `Bridge.lean` identifies it with this
project's quasi-entropy (`sandwichedTraceFunctional_eq`) and brings over the other half of
Frank–Lieb, joint concavity for `α ∈ [1/2, 1)`:

| Theorem in `Bridge.lean` | Statement, for `α ∈ [1/2, 1)` | From |
| --- | --- | --- |
| `sandwichedTraceFunctional_joint_concavity` | `p Q̃_ α(ρ₁‖σ₁) + (1 - p) Q̃_ α(ρ₂‖σ₂) ≤ Q̃_ α(p [ρ₁ ↔ ρ₂]‖p [σ₁ ↔ σ₂])` | `sandwichedQuasi_re_jointlyConcave_nonneg` |
| `sandwichedRelRentropy_joint_convexity` | `D̃_ α(p [ρ₁ ↔ ρ₂]‖p [σ₁ ↔ σ₂]) ≤ p D̃_ α(ρ₁‖σ₁) + (1 - p) D̃_ α(ρ₂‖σ₂)` | the above, and concavity of `log` |

The second is the counterpart, below `α = 1`, of physlib's `qRelativeEnt_joint_convexity`.

## Channels shared with physlib

This project builds channels basis-free, from Kraus operators. physlib builds them from matrices in
a preferred basis. On the overlap the two agree:

| This project | Equal to | Theorem |
| --- | --- | --- |
| `QuantumChannel.ofKraus V hV` | physlib's `CPTPOp.of_kraus_CPTPMap` of the matrices of the `V r` | `QuantumChannel.ofKraus_eq_of_kraus_CPTPMap` |
| `depolarizingChannel (EuclideanSpace ℂ a) (EuclideanSpace ℂ b)` | physlib's `CPTPOp.replacement MState.uniform` | `depolarizingChannel_eq_replacement` |

The first is in `QuantumLib/Core/Channels/Superoperator.lean`, the second in `Bridge.lean`. Core's
`QuantumLib.CPTPOp.ofIsometry W` is `of_kraus_CPTPMap` with the single Kraus operator `W`, so it
too is an `ofKraus`.

## Overlaps left in place

These are the same mathematics in different settings, which the files here do not identify:

* The Haar measure. `haarUnitary ℋ` is the Haar probability measure on `unitary (L ℋ)`, built in
  the same way, `haarMeasure ⊤`, as Lean-QIT's `unitaryHaarMeasure` on `Matrix.unitaryGroup a ℂ`.
  Lean-QIT's first-moment twirls, `unitaryTwirl_one_eq_trace_smul_one` and
  `ambientSideTwirl_integral_eq_kronecker_partialTrace` in `OneShot/Decoupling.lean`, are private
  matrix versions of `twirl_eq_smul_one` and `twirl_eq_partialTrace_smul_id`. Identifying the two
  measures needs the isomorphism of topological groups
  `unitary (L (EuclideanSpace ℂ a)) ≃ Matrix.unitaryGroup a ℂ`, and the projects do not import each
  other.
* Lean-QIT's sandwiched Rényi divergence `sandwichedRenyiPSDReferenceE` (on matrices, in bits) has
  the same conventions as `sandwichedRenyiDivNN`. physlib is the natural meeting point: a Lean-QIT
  counterpart of `Bridge.lean` would identify it with `D̃_ α`, carrying `CFC.rpow` across
  `StdBasis.toMat` (physlib's `HermitianOp.toMat_cfc`) and dividing by `log 2`.
* Operator and matrix twins: `rpow_tensorProduct` (in Core's `TensorCFC.lean`) and physlib's
  `HermitianMat.rpow_kron` and Lean-QIT's `cMatrix_rpow_kronecker`; `trace_young_inequality` and
  physlib's `HermitianMat.trace_young`; `traceConjPow` and Lean-QIT's `epsteinTraceTerm`.
* physlib's max-relative entropy `RelEntropy.max`, in `Entropy/Axiomatized/Defs.lean`, leaves
  `max_not_top` and `toReal_max` unproved. `maxRelEntropyNN` is fully proved, with its
  data-processing inequality and the limit `α → ∞`, and could fill them upstream.
