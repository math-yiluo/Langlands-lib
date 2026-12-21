# The case `Z = 1`, the norm-one comparison, and an example with nontrivial centre

Lean module: `Langlands.TraceFormula.Ordinary.Examples`, namespace
`Langlands.TraceFormula.Ordinary`. It imports `Langlands.TraceFormula.Ordinary.Products` (and
through it `Global`, `CentralTest`, `Nonarchimedean` and `Langlands.Hecke.CentralCharacterTest`),
`Langlands.TraceFormula.Ordinary.NormOneTest` (`TestCompacts`), `Langlands.Global.AdelicCharacterLog`
(`characterLogHom`, `realCharacterDualMap`, `normOneSubgroup`) and the Mathlib modules on the
`p`-adic numbers as a proper space and on the closed unit ball as a submonoid.

## Source

J. Arthur, *A stable trace formula I. General expansions*, J. Inst. Math. Jussieu 1 (2002),
§1, pp. 13–14 (`arthur-stable-trace-formula-I`).

- p. 13: `H_G : G(A) → a_G` is the Harish-Chandra map, `G(A)^1 = {x : H_G(x) = 0}`, and for a
  connected reductive subgroup `H` the set `G(A)^H` consists of the `x` with `H_G(x)` in the
  image of `a_H → a_G`; if `H ⊇ Z` then `G(A)^H ⊇ Z(A)`.
- pp. 13–14: the Hecke spaces `H(G_V^Z, ζ_V)` of smooth `ζ_V⁻¹`-equivariant functions with
  compact support modulo `Z_V`.
- p. 14: if `Z = 1`, the function `u^V` is the characteristic function of `K^V`, and
  `f ↦ ḟ = f u^V` maps `H(G, V) = H(G_V^Z)` into `H(G) = H(G(A)^1)`.

## Scope and model

The definitions of the test spaces are those of `CentralTest`, `Nonarchimedean` and `Global`:
equivariance is `IsEquivariant Z ζ f` (`f(z x) = ζ(z)⁻¹ f(x)`), compact support modulo `Z` is
`HasCompactSupportModulo Z f`, the continuous test space is `continuousTestSubmodule Z ζ`, and
the nonarchimedean Hecke space is `Langlands.Hecke.CentralCharacterTest Z ω`. The height
subgroup `heightSubgroup H L` is `{x : H(x) ∈ L}` for a homomorphism `H : G →* Multiplicative a`.
This module specializes these objects; it adds no new test space.

## Contents

### The trivial central subgroup

For `Z = ⊥` (Arthur's `Z = 1`), in a topological group `G`:

- `hasCompactSupportModulo_bot_iff`: compact support modulo `⊥` is compact support.
- `isEquivariant_bot`: every function is equivariant for the (unique) character of `⊥`.
- `mem_continuousTestSubmodule_bot_iff`: the continuous test functions are the continuous
  functions with compact support.
- `continuousTestBotEquiv G : continuousTestSubmodule ⊥ 1 ≃ₗ[ℂ] C_c(G, ℂ)`, the identity on
  underlying functions (`continuousTestBotEquiv_apply`, `continuousTestBotEquiv_symm_apply`).
- `adelicExtension_bot_apply`: for `Z = ⊥` the adelic extension is
  `ḟ(y, k) = f(y) 1_K(k)`, where `f` is extended by zero off the height subgroup. This is
  Arthur's `ḟ = f u^V` with `u^V = 1_{K^V}`.

### Actual adelic points

Let `F` be a number field and `G` a group scheme over `F`. Arthur's map `H_G` is
`characterLogHom F G`, with `H_G(x)(χ) = log |χ(x)|` on the rational characters `χ`.

- `heightSubgroup_characterLogHom_bot`: the height subgroup of `characterLogHom F G` for
  `L = 0` is `normOneSubgroup F G`, that is `G(A)^1`.
- `map_mem_heightSubgroup_characterLogHom`: for a homomorphism `i : Z → G` of group schemes and
  `z ∈ Z(A)`, the point `i(z)` lies in the height subgroup for `L` the range of
  `realCharacterDualMap F Z G i : a_Z → a_G`. With `L` this image the height subgroup is
  `G(A)^Z`, so this is Arthur's `G(A)^Z ⊇ Z(A)`. The proof is `characterLog_map`
  (`H_G(i(z)) = i_*(H_Z(z))`); no centrality or injectivity of `i` is used.

### Norm-one tests

For an affine group scheme `G` over `F` and `D : TestCompacts F G`, the space `D.normOne`
consists of the restrictions to `G(A)^1` of the ordinary adelic tests.

- `normOneToContinuousTest D : D.normOne →ₗ[ℂ] continuousTestSubmodule ⊥ 1`, on the group
  `normOneSubgroup F G`, is the inclusion into `C_c(G(A)^1, ℂ)` followed by
  `continuousTestBotEquiv`. It does not change functions (`normOneToContinuousTest_apply`,
  `normOneToContinuousTest_toNormOne`) and is injective (`normOneToContinuousTest_injective`).
  So the norm-one tests are `Z = 1` continuous test functions on `G(A)^1`.

### A nontrivial centre: `G = ℚ_pˣ`

Take `G = ℚ_pˣ = GL₁(ℚ_p)`, which is commutative, so its centre is the whole group
(`top_le_center_padicUnits`) and is nontrivial (`center_padicUnits_ne_bot`, since `-1 ≠ 1`).
Take `Z = ⊤`.

- `padicUnitBall p`: the units `u` with `‖u‖ ≤ 1` and `‖u⁻¹‖ ≤ 1`, i.e. `ℤ_pˣ`
  (`mem_padicUnitBall_iff`: `‖u‖ = 1`). It is open (`isOpen_padicUnitBall`) and compact
  (`isCompact_padicUnitBall`), giving `padicUnitBallCompactOpen p : CompactOpenSubgroup ℚ_[p]ˣ`.
- `padicUnramifiedCharacter p s`: the unramified unitary character
  `ω_s(x) = exp(i s log ‖x‖) = ‖x‖^{is}` for real `s`. Its restriction to `Z = ⊤` is
  `padicCentralCharacter p s`, which is trivial on `ℤ_pˣ` (`padicCentralCharacter_trivial`), and
  hence a locally constant unitary character `padicSmoothCharacter p s`.
- `padic_awayUnit_apply`: with `K = ℤ_pˣ`, the function `u = awayUnit K Z ω_s` of `Global` is
  `x ↦ ω_s(x)⁻¹ = ‖x‖^{-is}`.
- `padicHeckeExample p s : CentralCharacterTest ⊤ (padicSmoothCharacter p s)`: this function as
  an element of Arthur's Hecke space `H(ℚ_pˣ, ω_s)`, the locally constant `ω_s⁻¹`-equivariant
  functions with compact support modulo the centre. It is nonzero
  (`padicHeckeExample_ne_zero`), and `padicHeckeExample_apply` gives its values.
- `eq_smul_padicHeckeExample`: every `f` in this Hecke space equals `f(1) • padicHeckeExample p s`,
  because `f(x) = f(x · 1) = ω_s(x)⁻¹ f(1)`. So `H(ℚ_pˣ, ω_s)` is the line spanned by
  `padicHeckeExample p s`.

## What this module does not contain

- No Harish-Chandra Schwartz example and no archimedean example.
- No ramified character of `ℚ_pˣ`.
- No example where `Z` is a proper central subgroup of a nonabelian group.
- No identification of the height subgroup of `characterLogHom F G` with a product over a finite
  set of places. The comparison with `G_V^Z` on actual points is not made here.
