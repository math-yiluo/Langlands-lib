# Orbits of an automorphism of a root datum preserving a positive system

This module is the root-theoretic core of Labesse, *Stable twisted trace formula*
(2004), §II.2 (the three types of restricted roots) and §II.4.1. It works with an
arbitrary Mathlib root datum `P : RootDatum ι X Y` and does not use group schemes.

## The data

`Twist P` consists of a permutation `σ` of the indices, linear automorphisms `θ` of
`X` and `θ'` of `Y` with `root (σ i) = θ (root i)`, `coroot (σ i) = θ' (coroot i)` and
`⟨θ x, θ' y⟩ = ⟨x, y⟩`, and a cocharacter `ν` that is nonzero on every root and whose
sign on `root (σ i)` is its sign on `root i`. So the automorphism preserves the
positive system cut out by `ν`. This is the root-datum form of a quasi-semisimple
automorphism, one that preserves a Borel pair.

For an index `a` (with `ι` finite): `per a` is the minimal period of `σ` at `a`,
`N a` and `Nc a` are the sums of the roots and coroots over the orbit, and
`S a = ⟨a, Nc a⟩`.

## Results

* `sum_ne_zero`: a sum of roots along an orbit is never zero, since all its terms
  have the same sign on `ν`.
* `root_ne_sub`: no root is the difference of two roots of one orbit. Summing the
  orbit of such a root would give `N a - N a = 0`.
* `pairing_nonpos`, `pairing_nonpos_pow`: distinct roots of one orbit have
  nonpositive pairing. A positive pairing would make their difference a root
  (`RootPairing.root_sub_root_mem_of_pairingIn_pos`).
* `S_one_or_two`: `S a` is `1` or `2`. Positivity of the canonical root form
  (`rootForm_root_N_pos`) gives `S a > 0`, and `S_le_two` gives the bound.
* `S_two_orth'`: if `S a = 2` the roots of the orbit are pairwise orthogonal.
* If `S a = 1`, the period is even (`S_one_structure`). In the sum for `S a`,
  the self-pairing contributes `2` and the pairing of `a` with the coroot of
  `σ^{per a / 2} a` contributes `-1`. All other terms vanish.
  The sum `c a = a + σ^{per a/2} a` is a root (`root_c`, `coroot_c`). It has half the period
  (`per_c`), the same orbit sums (`N_c`, `Nc_c`) and `S (c a) = 2` (`S_c`).
* `per_mul_pairing_N`: `per e * ⟨N a, e^∨⟩ = per a * ⟨a, Nc e⟩`.
* `orbit_of_forall_eq`: if `⟨a, Nc e⟩ = ⟨b, Nc e⟩` for every `e`, then `b` lies in the
  orbit of `a`.
* `orbit_of_forall_two` (reduced `P`): if `2 ⟨a, Nc e⟩ = ⟨b, Nc e⟩` for every `e`, then
  `S a = 1` and `b` lies in the orbit of `c a`.
* `orbit_compare` (reduced `P`): if `p ⟨a, Nc e⟩ = q ⟨b, Nc e⟩` for all `e` with
  `p, q > 0`, then either `p = q` and `b` is in the orbit of `a`, or `p = 2q`, `S a = 1`
  and `b` is in the orbit of `c a`, or the symmetric case.

The last three results compare the functionals `x ↦ ⟨x, Nc e⟩` on roots. They are
the "restriction to the fixed torus" in Labesse's description of the types. The
proofs use only the sign functional, the canonical form `RootForm` and
reducedness. They do not use the classification of root systems.
