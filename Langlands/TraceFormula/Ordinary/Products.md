# Products, components and convolution of central-character test functions

Lean module: `Langlands.TraceFormula.Ordinary.Products`, namespace
`Langlands.TraceFormula.Ordinary`. It imports `Langlands.TraceFormula.Ordinary.Global`, and
through it `Langlands.TraceFormula.Ordinary.CentralTest` (`IsEquivariant`, `prodCharacter`,
`piCharacter`, `HasCompactSupportModulo`, `CentralSchwartz`),
`Langlands.TraceFormula.Ordinary.Nonarchimedean` (`CentralCharacterTestSupport`) and
`Langlands.Hecke.CentralCharacterTest`.

## Source

- J. Arthur, *A stable trace formula I. General expansions*, J. Inst. Math. Jussieu 1
  (2002), §1, pp. 13–14: the spaces `H(G_V^Z, ζ_V) ⊆ C(G_V^Z, ζ_V)` of `ζ_V⁻¹`-equivariant
  functions, the Hecke space being a subalgebra of the Schwartz space; `ζ_V` on
  `Z_V = ∏_{v ∈ V} Z(F_v)` is the product of the local characters. §4, p. 51: from that
  section on `G` is a multiple group `G = ∐_α G_α`, a variety whose connected components
  `G_α` are reductive groups; a local `K`-group over `R` can have several components.
- J. Arthur, *A stable trace formula III. Proof of the main theorems*, Ann. of Math. 158
  (2003), §6, p. 74: for `V = {v₁, v₂}` and the group `G × G`, the character
  `ζ_V = ζ × ζ⁻¹` and the test function `f = f₁ × conj(f₂)`.

## Scope and model

The constructions are generic in the groups, as in `CentralTest`: `G`, `G₁`, `G₂`, `Gᵢ` are
topological groups, `Z ≤ G` a subgroup (central where stated), and `ζ : Z →* Circle` a
unitary character. Equivariance is `IsEquivariant Z ζ f`: `f(z x) = ζ(z)⁻¹ f(x)`.

- A multiple group is modelled as the disjoint union `Σ i, G i` of its components, each with
  its own central subgroup `Z i` and character `ζ i`. The common central torus of Arthur's
  `K`-groups enters through `IsEquivariant.sigma`, which takes a group `A` with maps
  `φ i : A →* G i` into the `Z i` and a character of `A` compatible with the `ζ i`.
- Products of groups are the Lean products `G₁ × G₂` and `∀ i, H i`, with the subgroups
  `Z₁.prod Z₂` and `Subgroup.pi Set.univ Y` and the characters `prodCharacter`,
  `piCharacter`.
- The quotient `G ⧸ Z` is the quotient by left cosets. The convolution integrates over an
  arbitrary measure `μ` on `G ⧸ Z`; no Haar measure, integrability or convergence is
  constructed here.

## Contents

### Components (multiple groups)

- `sigmaFunEquiv : ((Σ i, G i) → ℂ) ≃ₗ[ℂ] (∀ i, G i → ℂ)`: functions on the disjoint union
  are the families of functions on the components (`LinearEquiv.piCurry`).
- `componentSubmodule S`: the functions whose restriction to each `G i` lies in the subspace
  `S i`; `mem_componentSubmodule`.
- `componentEquiv S : componentSubmodule S ≃ₗ[ℂ] (∀ i, S i)`: the test space of the multiple
  group is the product of the component spaces. For finitely many components, as in
  Arthur's `K`-groups, the product is the direct sum `⊕_α H(G_α, ζ_α)`.
- `mem_componentSubmodule_continuousTestSubmodule`: with `S i` the continuous test spaces
  `continuousTestSubmodule (Z i) (ζ i)`, membership is continuity on `Σ i, G i` (the sum
  topology) together with equivariance and compact support modulo `Z i` on each component.
- `exists_isCompact_componentSupport`: for finitely many components, one compact
  `C ⊆ Σ i, G i` serves all of them: `tsupport (f|G i) ⊆ Z i · (C ∩ G i)`.
- `IsEquivariant.sigma`: if `φ i a ∈ Z i` and `ζ i (φ i a) = ζ_A a`, componentwise
  equivariance gives `f(φ(a) x) = ζ_A(a)⁻¹ f(x)` on the whole disjoint union.

### Tensor products of continuous test functions

- `support_tensor`: `support (f₁ ⊗ f₂) = support f₁ × support f₂`;
  `tsupport_tensor_subset`: the closed support of `f₁ ⊗ f₂` lies in the product of the
  closed supports; `prod_mul_prod_subset`: `(Z₁ C₁) × (Z₂ C₂) ⊆ (Z₁ × Z₂)(C₁ × C₂)`.
- `HasCompactSupportModulo.tensor`: compact support modulo `Z₁ × Z₂`.
- `tensor_mem_continuousTestSubmodule`: `f₁ ⊗ f₂` is continuous, `(ζ₁ × ζ₂)⁻¹`-equivariant
  and compactly supported modulo `Z₁ × Z₂`.
- `conj_mem_continuousTestSubmodule`: `conj(f)` is a continuous test function for `ζ⁻¹`.
- `tensorConj_mem_continuousTestSubmodule`: Arthur's `f₁ ⊗ conj(f₂)` on `G × G` is a
  continuous test function for `Z × Z` and `ζ × ζ⁻¹` (STF III, p. 74).
- Finite products (`G_V = ∏_{v ∈ V} G_v`, `ζ_V = ∏ ζ_v`): `tsupport_piTensor_subset`,
  `pi_mul_subset`, `HasCompactSupportModulo.piTensor` and
  `piTensor_mem_continuousTestSubmodule`: `⊗ᵥ fᵥ` is a continuous test function on
  `∏ᵥ Gᵥ` for `∏ᵥ Yᵥ` and `piCharacter ζ`. The equivariance is
  `IsEquivariant.piTensor` from `CentralTest`.

### Nonarchimedean Hecke spaces

For locally compact topological groups `G₁`, `G₂` with normal subgroups `Z₁`, `Z₂` and
locally constant unitary characters `ω₁`, `ω₂` (`Hecke.SmoothUnitaryCharacter`):

- `smoothProdCharacter ω₁ ω₂`: the locally constant character `ω₁ × ω₂` of `Z₁ × Z₂`, with
  underlying character `prodCharacter`; `smoothInvCharacter ω`: the character `ω⁻¹`.
- `quotientSupport_subset_image`: if `support f ⊆ Z C`, the image of the support in `G ⧸ Z`
  lies in the image of `C`.
- `tensor_mem_centralCharacterTest` and `heckeTensor f₁ f₂`: `f₁ ⊗ f₂` lies in
  `Hecke.CentralCharacterTest (Z₁.prod Z₂) (smoothProdCharacter ω₁ ω₂)`. It is locally
  constant and equivariant, and its projected support is a closed subset of the image of
  the compact `C₁ × C₂`, where `support fᵢ ⊆ Zᵢ Cᵢ`
  (`CentralCharacterTestSupport.exists_support_subset`).
- `heckeConj f`: `conj(f)` in `Hecke.CentralCharacterTest Z (smoothInvCharacter ω)`.
- `heckeTensorConj f₁ f₂ = heckeTensor f₁ (heckeConj f₂)`: Arthur's `f₁ ⊗ conj(f₂)` as a
  Hecke function for `Z × Z` and `ω × ω⁻¹`; `heckeTensorConj_apply` gives its values.

### Harish-Chandra Schwartz spaces

The Schwartz statements concern `CentralSchwartz Ξ σ Z ζ` from `CentralTest`, the union
over compact open subgroups `K` of the levels; this is the nonarchimedean model, and the
archimedean Schwartz spaces are not treated in this module. On `G₁ × G₂` the weights are
`Ξ₁ ⊗ Ξ₂ : (x, y) ↦ Ξ₁(x) Ξ₂(y)` and `σ₁ + σ₂ : (x, y) ↦ σ₁(x) + σ₂(y)`. These are the
standard choices for a product: Harish-Chandra's function `Ξ` of a product group is the
product of the functions of the factors, and `σ₁ + σ₂` is a height function on the
product. The module takes the product weights as given and does not compare them with any
other choice.

- `compactOpenProd K₁ K₂`: the compact open subgroup `K₁ × K₂`.
- `isBiInvariant_tensor`: `f₁ ⊗ f₂` is bi-invariant under `H₁ × H₂`.
- `one_add_add_rpow_le`: `(1 + a + b)^r ≤ (1 + a)^{r⁺} (1 + b)^{r⁺}` for `a, b ≥ 0`,
  `r⁺ = max r 0`; `weight_prod_le` bounds the weight of the product by the product of the
  weights (for `Ξᵢ > 0`, `σᵢ ≥ 0`).
- `nu_tensor_le`: `ν_r(f₁ ⊗ f₂) ≤ ν_{r⁺}(f₁) ν_{r⁺}(f₂)`.
- `tensor_mem_levelSubmodule`: `f₁ ⊗ f₂` lies in the level `C_{H₁ × H₂}` for the product
  weights and the character `ζ₁ × ζ₂`.
- `tensor_mem_centralSchwartz`: the same for the Schwartz spaces `CentralSchwartz.submodule`.
- `tensorConj_mem_centralSchwartz`: Arthur's `f₁ ⊗ conj(f₂)` lies in the Schwartz space of
  `G × G` for `Z × Z`, `ζ × ζ⁻¹` and the weights `Ξ ⊗ Ξ`, `σ + σ`.

### Quotients and convolution

- `onQuotient φ q = φ (q.out)`: evaluation at the chosen representative of a coset.
  `onQuotient_mk`: for normal `Z` and `Z`-invariant `φ` (`IsEquivariant Z 1 φ`;
  `IsEquivariant.one_apply` gives `φ(z x) = φ(x)`), `onQuotient φ (x Z) = φ(x)`, so the
  choice of representatives does not matter.
- `IsEquivariant.mul_conj`: for `ζ⁻¹`-equivariant `f₁`, `f₂`, the product `f₁ conj(f₂)` is
  `Z`-invariant; it is the integrand of the inner product on `G ⧸ Z`. (`|f|` is
  `Z`-invariant by `IsEquivariant.norm_apply` in `CentralTest`.)
- `IsEquivariant.convolution_integrand`: for central `Z` and `ζ⁻¹`-equivariant `f₁`, `f₂`,
  `y ↦ f₁(y) f₂(y⁻¹ x)` is `Z`-invariant.
- `IsEquivariant.convolution_integrand_mul`: for central `Z` and `ζ⁻¹`-equivariant `f₂`,
  the integrand at `z x` is `ζ(z)⁻¹` times the integrand at `x`.
- `convolution μ f₁ f₂ x = ∫_{G/Z} f₁(y) f₂(y⁻¹ x) dμ(y)`, with `y` running through the
  chosen representatives (the Bochner integral, so it is `0` when the integrand is not
  integrable).
- `IsEquivariant.convolution`: for central `Z`, if `f₂` is `ζ⁻¹`-equivariant then so is
  `convolution μ f₁ f₂`, for every measure `μ` on `G ⧸ Z`.

## What this module does not contain

It does not prove that the convolution of two test functions is again a test function
(support, smoothness, integrability), does not construct the quotient Haar measure on
`G ⧸ Z`, and does not prove continuity of the tensor maps between the topological test
spaces. The multiple-group model is the disjoint union of the components; the passage from
the points of an actual `K`-group over a local or global field to this model is not made
here.
