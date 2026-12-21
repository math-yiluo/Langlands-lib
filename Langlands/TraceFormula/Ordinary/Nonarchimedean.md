# The nonarchimedean test spaces `H(G, ζ) ⊆ C(G, ζ)`

Lean module: `Langlands.TraceFormula.Ordinary.Nonarchimedean`, namespace
`Langlands.TraceFormula.Ordinary`. It builds on `Langlands.TraceFormula.Ordinary.CentralTest`
(equivariance, `CentralSchwartz`, locally convex topologies),
`Langlands.Representation.Hecke.CentralCharacterTest` (the space
`Langlands.Hecke.CentralCharacterTest Z ω`) and
`Langlands.HarmonicAnalysis.HarishChandraSchwartz.TestFunctions` (truncation along `σ`).

## Source

J. Arthur, *A stable trace formula I. General expansions*, J. Inst. Math. Jussieu 1 (2002),
§1, pp. 13–14 (author's version, math.toronto.edu/arthur/pdf/54.pdf): for a central induced
torus `Z` with character `ζ`, the Hecke algebra `H(G, ζ)` is a subalgebra of the space
`C(G, ζ)` of `ζ⁻¹`-equivariant Schwartz functions. At a nonarchimedean place `H(G, ζ)`
consists of the locally constant `ζ⁻¹`-equivariant functions compactly supported modulo `Z`
(J. Arthur, *On elliptic tempered characters*, Acta Math. 171 (1993), §1, p. 82: `H(G(F))`
is the space of bi-`K`-finite functions in `C_c^∞(G(F))`, a condition that is empty at a
nonarchimedean place). The inclusion is continuous with dense image; without central
character this is J.-L. Waldspurger, *La formule de Plancherel pour les groupes p-adiques,
d'après Harish-Chandra*, J. Inst. Math. Jussieu 2 (2003), III.6, proved in the Library as
`Langlands.HarishChandraSchwartz.denseRange_ofSchwartzBruhat`. The central-character form
here follows the same truncation argument.

## Scope

`G` is a Hausdorff, locally compact, totally disconnected topological group (for example
`G(F)` for a `p`-adic field `F`), `Z` a normal subgroup contained in the centre of `G`, and
`ω : Hecke.SmoothUnitaryCharacter Z` a locally constant homomorphism `Z → Circle`
(`ω.toMonoidHom` plays the role of `ζ`). The weights `Ξ σ : G → ℝ` are arbitrary; each result
lists the properties of the weights it uses:

- `Ξ` continuous, positive and invariant under `Z` (`Ξ(z g) = Ξ(g)`);
- `σ` continuous, nonnegative and invariant under `Z`;
- for the density, in addition: `σ` bi-invariant under a compact open subgroup `K₀`, and each
  sublevel set `{g | σ g ≤ N}` contained in `Z * C` for a compact `C` (compact modulo `Z`).

These are the expected properties of the Harish-Chandra function `Ξ` of `G` and of a norm
`σ` on `G / Z(F)`; this module does not construct the weights.

## Definitions

- `NonarchimedeanHecke Z ω`: a type synonym of `Hecke.CentralCharacterTest Z ω` (locally
  constant functions `f` with `f(z g) = ω(z)⁻¹ f(g)` whose support has compact image in
  `G ⧸ Z`), with the finest locally convex topology. `equivCentralCharacterTest` is the
  identity, as a linear equivalence. Since `H(G, ζ)` is the union of the finite-dimensional
  spaces of functions bi-invariant under a compact open `K` and supported in `Z C`, the finest
  locally convex topology is the inductive-limit topology of these spaces; this comparison is
  not formalized here.
- `NonarchimedeanHecke.toCentralSchwartz hZ hΞc hΞ hσc hσ hΞZ hσZ`: the inclusion
  `H(G, ζ) → C(G, ζ)` into `CentralSchwartz Ξ σ Z ω.toMonoidHom`; it does not change the
  underlying function (`coe_toCentralSchwartz`).

## Results

- `CentralCharacterTestSupport.exists_isCompact_image_superset`: in a locally compact group a
  compact subset of `G ⧸ Z` is contained in the image of a compact subset of `G` (cover by the
  open images of interiors of compact neighbourhoods and take a finite subcover).
  `exists_support_subset` and `hasCompactSupportModulo`: every element of
  `CentralCharacterTest Z ω` has support in `Z * C` with `C` compact, so it satisfies
  `HasCompactSupportModulo`.
- `CentralCharacterTest.eventually_invariant`: for central `Z`, `f` is left and right
  invariant under a neighbourhood of `1`. Proof: on the compact `C`, local constancy and the
  continuity of multiplication give, by `IsCompact.eventually_forall_of_forall_eventually`, a
  neighbourhood of `1` translating every `c ∈ C` without changing `f(c)`. Centrality of `Z`
  and equivariance transport this to `Z * C`, and points outside `Z * C` are handled by
  applying the same statement to `g⁻¹`.
- `CentralCharacterTest.exists_isBiInvariant`: every element of `H(G, ζ)` is bi-invariant
  under a compact open subgroup. The stabilizer subgroup is open by the previous result, and
  contains a compact open subgroup by
  `HarishChandraSchwartz.exists_isBiInvariant_schwartzBruhat` (applied to the zero function).
- `CentralCharacterTest.nu_lt_top`: every `ν_r(f)` is finite. On `Z * C` the expression
  `|f| Ξ⁻¹ (1 + σ)^r` takes the values it takes on `C`, where it is continuous and hence
  bounded.
- `CentralCharacterTest.mem_centralSchwartz`, `NonarchimedeanHecke.continuous_toCentralSchwartz`
  (every linear map from the finest locally convex topology to a locally convex space is
  continuous) and `NonarchimedeanHecke.injective_toCentralSchwartz`.
- `truncate_mem_centralCharacterTest`: the truncation `F · 1_{σ ≤ N}` of a `K`-bi-invariant
  `ζ⁻¹`-equivariant `F` lies in `H(G, ζ)`: it is bi-invariant under `K ∩ K₀`, hence locally
  constant; it is equivariant since `σ` is `Z`-invariant; its projected support is closed
  (`Hecke.CentralCharacterTest.isClopen_quotientSupport_of_equivariant`) and lies in the
  compact image of `C`.
- `NonarchimedeanHecke.denseRange_toCentralSchwartz`: `H(G, ζ)` is dense in `C(G, ζ)`. For `F`
  in the level of `K`, the truncations `F · 1_{σ ≤ n}` lie in the level of `K ∩ K₀` and
  `ν_r(F - F · 1_{σ ≤ n}) ≤ (1 + n)⁻¹ ν_{r+1}(F)`
  (`HarishChandraSchwartz.nu_sub_truncate_le`), so they converge to `F` in the level and hence,
  by continuity of `CentralSchwartz.ofLevel`, in `C(G, ζ)`.
