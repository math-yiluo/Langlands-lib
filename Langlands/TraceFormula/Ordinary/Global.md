# Global test functions: `G_V^Z`, `u^V`, the adelic extension and enlargement

Lean module: `Langlands.TraceFormula.Ordinary.Global`, namespace
`Langlands.TraceFormula.Ordinary`. It builds on `Langlands.TraceFormula.Ordinary.CentralTest`
(`IsEquivariant`, `prodCharacter`, `HasCompactSupportModulo`) and
`Langlands.TraceFormula.Ordinary.Nonarchimedean` (and through it
`Langlands.Hecke.CentralCharacterTest` and
`Langlands.HarishChandraSchwartz.IsBiInvariant`).

## Source

J. Arthur, *A stable trace formula I. General expansions*, J. Inst. Math. Jussieu 1 (2002),
§1, pp. 13–15 (author's version, math.toronto.edu/arthur/pdf/54.pdf).

- p. 13: for a connected reductive subgroup `H` of `G` and a subset `Γ ⊆ G(A)`,
  `Γ^H = {x ∈ Γ : H_G(x) ∈ image(a_H → a_G)}`, where `H_G : G(A) → a_G` is the Harish-Chandra
  map; `G(A)^1 = {x : H_G(x) = 0}`; if `H ⊇ Z` then `G(A)^H ⊇ Z(A)`. For a finite set `V` of
  places, `G_V = G(F_V)`, and `ζ_V` is the restriction of `ζ` to `Z_V`.
- p. 14: `H(G, V, ζ) = H(G_V^Z, ζ_V)`. With `K^V = ∏_{v ∉ V} K_v`, `u^V = u^{V,ζ}` is the
  function on `G^V = G(A^V)` with support `K^V Z^V` such that `u^V(k z) = ζ(z)⁻¹`
  (`k ∈ K^V`, `z ∈ Z^V`). The map `f ↦ ḟ = f u^V` sends `H(G, V, ζ)` to
  `H(G, ζ) = H(G(A)^Z, ζ)`. If `Z = 1`, `f ∈ H(G, V) = H(G_V^Z)` gives `ḟ = f u^V` in
  `H(G) = H(G(A)^1)`.
- pp. 14–15: for a finite `S ⊇ V`, `K^V_S = ∏_{v ∈ S - V} K_v` in
  `G^V_S = ∏_{v ∈ S - V} G(F_v)`, `u^V_S` is the function on `G^V_S` with support
  `K^V_S Z^V_S` and `u^V_S(k z) = ζ(z)⁻¹`, and `f ↦ ḟ_S = f u^V_S` maps `H(G, V, ζ)` to
  `H(G, S, ζ)`.

## Scope and model

The module is generic in the groups. The adelic group is taken as a product `G_V × G^V` of
groups. On actual adelic points this is an identification `G(A) ≅ G_V × G^V`, which this
module does not construct.

- **Heights.** `H_G` is modelled by homomorphisms `H_V : G_V →* Multiplicative a` and
  `H^V : G^V →* Multiplicative a` into an additive group `a` (in the applications the real
  vector space `a_G`). On `G_V × G^V` the height is `H_V.coprod H^V`, i.e.
  `(x_V, x^V) ↦ H_V(x_V) + H^V(x^V)`, as `H_G` is the sum of the local heights. The image of
  `a_Z → a_G` is an additive subgroup `L` of `a`.
- **Away data.** `K` and `Z` are subgroups of `G^V`, the roles of `K^V` and `Z^V`, with
  `ζ : Z →* Circle` (the unitary character `ζ^V`). The hypotheses used are: `Z` central;
  `H^V` trivial on `K` (`H_G` vanishes on compact subgroups); `H^V(Z) ⊆ L` (heights of
  points of `Z` lie in the image of `a_Z`); and `ζ` trivial on `K ∩ Z`, the condition for
  `u^V` to be well defined (`ζ` is unramified outside `V` when `V ⊇ V_ram(G, ζ)`).
- **Test functions on `G_V^Z`** are functions on the subgroup `heightSubgroup H_V L` (with
  its subspace topology where topology is used). Their central character is stated for a
  subgroup `Z_V ≤ G_V^Z` with `ζ_V : Z_V →* Circle`, through
  `restrictCharacter : Z.subgroupOf S →* Circle`.

The archimedean smoothness and `K_∞`-finiteness that cut `H(G_V^Z, ζ_V)` out of the
continuous test functions are not defined in this module. What it proves about the
regularity of `ḟ` is the slice formula `ḟ(y, k z) = ζ(z)⁻¹ f(y)`, the level `K^V` (two-sided
invariance), continuity, and that `ḟ` vanishes off `G_V^Z × K^V Z^V`. So any smoothness of
`f` along `G_V^Z` carries over to `ḟ`.

## Contents

### Height subgroups

- `heightSubgroup H L : Subgroup G` is `{x | toAdd (H x) ∈ L}`: Arthur's `Γ^H` for `Γ = G`,
  with `L` the image of `a_H`. `mem_heightSubgroup` gives membership.
  `heightSubgroup_top` gives `L = a` (`H = G`, `Γ^G = Γ`). `heightSubgroup_bot` gives
  `heightSubgroup H ⊥ = H.ker`, the norm-one group `Γ^1`. Also: `heightSubgroup_mono`, and
  `isClosed_heightSubgroup` (closed if `H` is continuous and `L` closed).
- On products: `mk_mem_heightSubgroup_coprod`, `fst_mem_heightSubgroup_of_coprod`, and
  `prod_le_heightSubgroup` (`Z_V × Z^V ≤ G(A)^Z` when `Z_V ≤ G_V^Z` and `H^V(Z^V) ⊆ L`;
  Arthur's `G(A)^Z ⊇ Z(A)`).

### Restriction and extension by zero

- `restrictCharacter h ζ`: the character `ζ` of `Z ≤ S`, as a character of
  `Z.subgroupOf S`. `IsEquivariant.restrict`: restricting a `ζ⁻¹`-equivariant function to
  `S` keeps it equivariant.
- `extendByZero S : (S → ℂ) →ₗ[ℂ] (G → ℂ)` extends by zero, with `extendByZero_of_mem`,
  `extendByZero_of_notMem` and `extendByZero_coe`. `IsEquivariant.extendByZero`: the
  extension of an equivariant function on `S ⊇ Z` is `ζ⁻¹`-equivariant on `G`.

### The function `u^V`

- `awayUnit K Z ζ : G → ℂ` is `0` off `K Z` (`awayUnit_eq_zero`). At `x ∈ K Z` it is
  `ζ(z)⁻¹` for a chosen decomposition `x = k z`. `awayUnit_mul`: when `ζ` is trivial on
  `K ∩ Z`, `u(k z) = ζ(z)⁻¹` for every `k ∈ K` and `z ∈ Z`. `support_awayUnit`: then the
  support is `K Z`.
- `isEquivariant_awayUnit`: `u` is `ζ⁻¹`-equivariant (`Z` central).
- `isBiInvariant_awayUnit`: `u` is bi-invariant under `K`.
- `isLocallyConstant_awayUnit`: `u` is locally constant for open `K`.
- `isLocallyConstant_of_trivialOn` and `smoothCharacterOfTrivialOn`: a character trivial on
  `K ∩ Z` for an open `K` is locally constant. So `ζ^V` is a `Hecke.SmoothUnitaryCharacter`.
- `awayUnit_mem_centralCharacterTest`: for a compact open `K`, `u^V` lies in
  `Hecke.CentralCharacterTest.submodule Z ω`, the nonarchimedean Hecke space `H(G^V, ζ^V)`.
- `awayUnit_prod`: for `K = K₁ × K₂`, `Z = Z₁ × Z₂` and `ζ = ζ₁ × ζ₂` (`prodCharacter`),
  `u(x₁, x₂) = u₁(x₁) u₂(x₂)`. This is the factorization `u^V = u^V_S u^S` along
  `G^V = G^V_S × G^S`.
- `awayUnit_bot`: for `Z = 1`, `u^V` is the characteristic function of `K`.

### The adelic extension `ḟ = f u^V`

`adelicExtension H_V H^V L K Z ζ` is a linear map
`(heightSubgroup H_V L → ℂ) →ₗ[ℂ] (heightSubgroup (H_V.coprod H^V) L → ℂ)`, given by
`ḟ(x_V, x^V) = f(x_V) u^V(x^V)`, where `f` is extended by zero off `G_V^Z`. The extension by
zero is invisible: by `fst_mem_heightSubgroup`, if `(x_V, x^V) ∈ G(A)^Z` and
`x^V ∈ K^V Z^V`, then `x_V ∈ G_V^Z`. Conversely `mk_mem_heightSubgroup` puts
`G_V^Z × K^V Z^V` inside `G(A)^Z`. The following results are proved.

- Values: `adelicExtension_apply` gives `ḟ(y, k z) = ζ(z)⁻¹ f(y)`.
  `adelicExtension_apply_one` gives `ḟ(y, 1) = f(y)`, so `ḟ` extends `f`.
  `adelicExtension_eq_zero`: `ḟ` vanishes when `x^V ∉ K^V Z^V`.
  `adelicExtension_injective`: the map is injective.
- Character law: `IsEquivariant.adelicExtension`. If `f` is `ζ_V⁻¹`-equivariant on `G_V^Z`
  under `Z_V`, then `ḟ` is `(ζ_V × ζ^V)⁻¹`-equivariant under `Z_V × Z^V` (inside `G(A)^Z`).
- Level: `adelicExtension_mul_level` gives `ḟ((1, k₁) x (1, k₂)) = ḟ(x)` for
  `k₁, k₂ ∈ K^V`.
- Support: `HasCompactSupportModulo.adelicExtension`. If `f` has compact support modulo
  `Z_V` on `G_V^Z`, then `ḟ` has compact support modulo `Z_V × Z^V` on `G(A)^Z`. This needs
  `K^V` compact and `Z^V`, `Z_V` closed in topological groups `G^V`, `G_V`.
- Continuity: `continuous_adelicExtension`. If `K^V` is open and `f` is continuous, so is
  `ḟ`.
- `continuousTestSubmodule Z ζ` is the space of continuous `ζ⁻¹`-equivariant functions with
  compact support modulo `Z`. `adelicExtension_mem_continuousTestSubmodule`: for compact
  open `K^V` (and closed `Z^V`, `Z_V`), the adelic extension maps
  `continuousTestSubmodule` on `G_V^Z` into `continuousTestSubmodule` on `G(A)^Z`.

### Enlargement and transitivity

For a finite `S ⊇ V`, take `G_S = G_V × G^V_S`. Arthur's map `f ↦ f u^V_S` from
`H(G, V, ζ)` to `H(G, S, ζ)` is then `adelicExtension H_V H^V_S L K^V_S Z^V_S ζ^V_S`, with
`G^V_S` in place of `G^V`. All results above apply to it: its values, character law, level,
support and continuity.

`adelicExtension_adelicExtension` is the compatibility. Take `G^V = G^V_S × G^S`, and give
`G^V` the data `K^V = K^V_S × K^S`, `Z^V = Z^V_S × Z^S` and `ζ^V = ζ^V_S × ζ^S`. Then
enlarging from `V` to `S` and then extending from `S` to the adeles gives the adelic
extension from `V`. That is, `(f u^V_S) u^S = f u^V` up to the reassociation
`(G_V × G^V_S) × G^S ≅ G_V × (G^V_S × G^S)` (`prodAssoc_mem_heightSubgroup`). Read with `G^S`
replaced by `G^S_{S'}` for `S ⊆ S'`, the same theorem is the transitivity
`(f u^V_S) u^S_{S'} = f u^V_{S'}` of the enlargement maps. The hypotheses are: `H^S` trivial
on `K^S`, `H^S(Z^S) ⊆ L`, and `ζ^V_S` and `ζ^S` trivial on `K ∩ Z`.

### The case `Z = 1`

Take `L = ⊥`, `Z^V = ⊥` and `Z_V = ⊥`. Then `G_V^Z = heightSubgroup H_V ⊥ = ker H_V = G_V^1`
and `G(A)^Z = G(A)^1` (`heightSubgroup_bot`), and `u^V = 1_{K^V}` (`awayUnit_bot`). So
`adelicExtension` is Arthur's map `f ↦ f 1_{K^V}` from functions on `G_V^1` to functions
on `G(A)^1`.
