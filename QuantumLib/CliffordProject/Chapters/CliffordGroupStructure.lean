/-
Copyright (c) 2026 The Clifford Project authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Māris Ozols
-/
module

/-!
# Clifford group structure

This chapter of the Clifford project blueprint was converted from Verso. It is not formalized
yet: it has the natural-language statements and proofs only.

**Blueprint group `Structure_core`.**
Structure of the Clifford group.

Let us define the semidirect product of $\SL(2,ℤ_d)$ and $ℤ_d^2$.

**Definition `semidirect_product`**.
The *semidirect product* $\SL(2,ℤ_d) \ltimes ℤ_d^2$ consists of pairs $(F, \bchi) \in \SL(2,ℤ_d) \times ℤ_d^2$ with composition given by
$$(F_1, \bchi_1) \cdot (F_2, \bchi_2) = (F_1 F_2,\, \bchi_1 + F_1 \bchi_2).$$

The main result of our formalization is the following theorem that describes the structure of the Clifford group in dimension $d$ that is an odd prime.
It corresponds to Theorem 1 in Appleby [arXiv:quant-ph/0412001].

**Theorem `Clifford_group_structure`**.
Let $d$ be an odd prime.
Let $\mathrm{I}(d) = \{ e^{i\theta} I : \theta \in \mathbb{R} \}$ be the subgroup of $\Cliff(d)$ from `cliffordGroup` consisting of all scalar multiples of the identity.
There exists a unique group isomorphism
$$f \colon \SL(2,ℤ_d) \ltimes ℤ_d^2 \to \Cliff(d)/\mathrm{I}(d)$$
such that for each $U$ in the coset $f(F, \bchi)$ and all $\p \in ℤ^2$,
$$U D_{\p} U^\dagger = \omega^{\langle \bchi, F\p \rangle} D_{F\p}$$
where $\omega$ is the $d$-th root of unity from `ω`, $D_\p$ is the displacement operator from `D`, and $\braket{\cdot,\cdot}$ is the symplectic inner product from `symp`.

This theorem allows us to compute the size of the Clifford group, see Lemma 5 in Appleby [arXiv:quant-ph/0412001].

**Lemma `Clifford_group_size`**.
If $d$ is an odd prime then
$$|\Cliff(d)/\mathrm{I}(d)| = d^3 (d^2 - 1).$$
-/
