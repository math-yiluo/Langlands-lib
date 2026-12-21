# Central-character test functions

Lean module: `Langlands.TraceFormula.Ordinary.CentralTest`, namespace
`Langlands.TraceFormula.Ordinary`. It builds on
`Langlands.HarmonicAnalysis.HarishChandraSchwartz.Basic`, which defines the Harish-Chandra
Schwartz levels `C_K(G)`, the space `C(G)` and the seminorms `ν_r` for arbitrary weights
`Ξ σ : G → ℝ`.

## Source and conventions

J. Arthur, *A stable trace formula I. General expansions*, J. Inst. Math. Jussieu 1 (2002);
page numbers are those of the author's version (math.toronto.edu/arthur/pdf/54.pdf), §1,
pp. 13–14. Arthur fixes a central induced torus `Z` of `G` with a character `ζ` of
`Z(F)` and writes `C(G_V^H, ζ_V)` for "the space of `ζ_V⁻¹`-equivariant Schwartz functions",
with the Hecke algebra `H(G_V^H, ζ_V)` as a subalgebra. The equivariance convention is the
one in his definition of `u^V` on p. 14: `u^V(kz) = ζ(z)⁻¹`, that is

    f(z x) = ζ(z)⁻¹ f(x),   z ∈ Z.

J. Arthur, *A stable trace formula III. Proof of the main theorems*, Ann. of Math. 158
(2003); author's version (math.toronto.edu/arthur/pdf/55.pdf), §6, p. 74: for a local field `F` and `V = {v₁, v₂}` an index set of order two,
`F_V = F ⊕ F`, `G_V = G(F) × G(F)` and `ζ_V = ζ × ζ⁻¹`, and the test function on `G_V` is
`f₁ × f̄₂` with `fᵢ ∈ C(G, ζ)`.

Everything here is generic: `G` is a group (a topological group where topology enters),
`Z` an arbitrary subgroup and `ζ : Z →* Circle` an arbitrary homomorphism to the unit circle.
The applications take `G = G(F)`, `Z = Z(F)` central and `ζ` a continuous unitary character;
the definitions do not need these hypotheses. Since `ζ` takes values in the unit circle, the
absolute value of a `ζ⁻¹`-equivariant function is invariant under `Z`
(`IsEquivariant.norm_apply`).

## Definitions

- `IsEquivariant Z ζ f`: `∀ z x, f (z * x) = ζ(z)⁻¹ * f x`; `equivariantSubmodule Z ζ` is
  the complex subspace of such `f : G → ℂ`.
- `HasCompactSupportModulo Z f`: there is a compact `C ⊆ G` with `tsupport f ⊆ Z * C`
  (support compact modulo `Z`). It holds for `0`, is stable under sums and scalar multiples,
  and follows from compact support (`HasCompactSupport.hasCompactSupportModulo`).
- `prodCharacter ζ₁ ζ₂`: the character `(z₁, z₂) ↦ ζ₁(z₁) ζ₂(z₂)` of
  `Z₁.prod Z₂ ≤ G₁ × G₂`. `piCharacter ζ`: the character `z ↦ ∏ᵢ ζᵢ(zᵢ)` of
  `Subgroup.pi univ Y ≤ ∏ᵢ Hᵢ` for a finite family.
- `locallyConvexTopologies V`: the topologies on a complex vector space `V` making it a
  topological additive group with continuous complex scalar multiplication that is locally
  convex over `ℝ`. `finestLocallyConvexTopology V` is the infimum (the finest) of them;
  `inductiveLimitTopology j` for a family of linear maps `j i : E i → V` from topological
  spaces is the finest of them making every `j i` continuous: the locally convex inductive
  limit (Bourbaki, *Espaces vectoriels topologiques*, II §4.4).
- `CentralSchwartz.levelSubmodule Ξ σ Z ζ H`: the functions bi-invariant under `H` with
  every `ν_r` finite (Waldspurger's `C_H`) that are `ζ⁻¹`-equivariant.
  `CentralSchwartz.submodule Ξ σ Z ζ`: `HarishChandraSchwartz.schwartzSubmodule Ξ σ` meet the
  equivariant functions.
- `CentralSchwartz.Level Ξ σ Z ζ K` (for a compact open subgroup `K`) and
  `CentralSchwartz Ξ σ Z ζ`: these subspaces as types. The level carries the subspace
  topology from `HarishChandraSchwartz.Level Ξ σ K` (the topology of the norms `ν_r`), and
  `CentralSchwartz Ξ σ Z ζ` carries the locally convex inductive-limit topology of its levels.

The applications take for `Ξ` the Harish-Chandra function of `G` and for `σ` a norm on
`G / Z` (a `Z`-invariant function), so that `CentralSchwartz Ξ σ Z ζ` is Arthur's
`C(G, ζ)`: `ζ⁻¹`-equivariant functions, bi-invariant under a compact open subgroup, with
`sup_x |f(x)| Ξ(x)⁻¹ (1 + σ(x))^r` finite for all `r`. The supremum may be taken over `G` or
over `G / Z` alike, since the expression is invariant under `Z` when `Ξ` and `σ` are. These
properties of the weights are not part of the definitions; the results using them state
them as hypotheses.

## Results

- `IsEquivariant.add`, `IsEquivariant.smul`, `isEquivariant_zero`, `IsEquivariant.mul_left`
  (`ζ(z) f(z x) = f(x)`), `IsEquivariant.norm_apply` (`‖f (z x)‖ = ‖f x‖`).
- `IsEquivariant.conj`: if `f` is `ζ⁻¹`-equivariant then `conj ∘ f` is equivariant for
  `ζ⁻¹` in the same convention, i.e. `conj f(z x) = ζ(z) conj f(x)`; this uses
  `conj ζ(z) = ζ(z)⁻¹` on the unit circle.
- `IsEquivariant.tensor`: `f₁ ⊗ f₂ : (x₁, x₂) ↦ f₁(x₁) f₂(x₂)` is equivariant for
  `prodCharacter ζ₁ ζ₂`. `IsEquivariant.tensor_conj`: Arthur's `f₁ × f̄₂` of STF III §6 is
  equivariant for `prodCharacter ζ ζ⁻¹`, that is `ζ_V = ζ × ζ⁻¹`.
  `IsEquivariant.piTensor`: `⊗ᵢ fᵢ` is equivariant for `piCharacter ζ`, as for
  `G_V = ∏_{v ∈ V} G(F_v)`, `Z_V = ∏ Z(F_v)`, `ζ_V = ∏ ζ_v`.
- `continuous_of_finestLocallyConvexTopology`: for the finest locally convex topology every
  linear map to a locally convex space is continuous, because the topology induced by the
  map is locally convex.
- `inductiveLimitTopology_mem`, `continuous_inductiveLimitTopology` and the universal property
  `continuous_inductiveLimitTopology_iff`: a linear map from the inductive limit to a locally
  convex space is continuous if and only if its compositions with all `j i` are. The proofs
  are those of `HarishChandraSchwartz.Space.continuous_iff_continuous_comp`: the topology
  induced by the map is locally convex, and the inductive-limit topology is the infimum of a
  set of topologies containing it exactly when the compositions are continuous.
- `CentralSchwartz.mem_submodule_iff`: when `G` has a compact open subgroup, `C(G, ζ)` is the
  union of its levels (the levels are directed by `CompactOpenSubgroup.inf`).
- `CentralSchwartz.Level.withSeminorms`: the level topology is the topology of the norms
  `ν_r` (`LinearMap.withSeminorms_induced`).
- `CentralSchwartz.continuous_ofLevel`, `CentralSchwartz.continuous_iff_continuous_comp`: the
  inclusions of the levels are continuous, and the universal property of the inductive limit.
- `CentralSchwartz.continuous_toSpace`: the inclusion `C(G, ζ) → C(G)` (same weights) is
  continuous, by the universal property and the continuity of the inclusions of levels.
- `CentralSchwartz.continuous_toFunLinear`, `CentralSchwartz.t2Space`: for `Ξ > 0`, `σ ≥ 0`
  the map to functions on `G` (with the product topology) is continuous, by composing with
  `HarishChandraSchwartz.Space.continuous_toFunLinear`; hence `C(G, ζ)` is Hausdorff.
