# Test spaces on the central height domains of a global `K`-group

Lean module: `Langlands.TraceFormula.Ordinary.HeightDomainTests`, namespace
`Langlands.TraceFormula.Ordinary`. It imports `Langlands.TraceFormula.Ordinary.Products`
(`componentSubmodule`, and through `Global` the height subgroups `heightSubgroup` and
`HasCompactSupportModulo`) and `Langlands.Stabilization.Geometric.DistributionBasis`
(`GeometricTests`, and through it the global `K`-groups `GlobalKGroup`, the central tori
`GlobalCentralTorus`, their characters and the height domains `Z.domain V j`).

## Source

J. Arthur, *A stable trace formula I. General expansions*, J. Inst. Math. Jussieu 1 (2002)
(`arthur-stable-trace-formula-I`).

- §1, p. 13: for a finite set `V` of places, `G_V^Z` is the set of `x ∈ G_V` whose height
  `H_G(x)` lies in the image of `a_Z → a_G`, and `ζ_V` is the restriction of `ζ` to `Z_V`.
- §1, p. 14: `H(G, V, ζ) = H(G_V^Z, ζ_V)`, the `ζ_V⁻¹`-equivariant test functions on `G_V^Z`.
- §4, p. 51: `G` is a `K`-group, a disjoint union of connected reductive groups.

## Scope and model

The global `K`-group `G : GlobalKGroup F` over a number field `F`, its central induced torus
`Z : GlobalCentralTorus G` and the character `ζ : Z.Character` are those of
`Langlands.Stabilization.Geometric`. For a finite set `V` of places, `G_V` is the disjoint union
`G.Points V = Σ j, G.ComponentPoints V j` over tuples `j` of local components, `Z_V` is
`Z.Points V`, embedded in each `G.ComponentPoints V j` by `Z.embedAt V j`, and `ζ_V` is
`ζ.onPlaces V` (values in `ℂˣ`; unitarity is not used). The height domain on the tuple `j` is
`Z.domain V j`, and `GeometricTests ζ V` asks for a space of functions on `Σ j, Z.domain V j`
satisfying `f(z x) = ζ_V(z)⁻¹ f(x)`.

Membership of `Z_V` in the domain, `Z.embedAt V j z ∈ Z.domain V j` (Arthur's
`G_V^Z ⊇ Z_V`), is a field of `GeometricTests`. Here it is the hypothesis `hc` of the
constructions. It is not proved in this module.

## Contents

### The height domains

- `componentDomain_eq_heightSubgroup`: `Z.componentDomain V i` is
  `heightSubgroup (G.height V i) L`, with `G.height V i` the product of the local heights and
  `L` the range of `realCharacterDualMap F Z G_i (Z.embed i) : a_Z → a_{G_i}`. This holds by
  definition, so the lemmas on `heightSubgroup` of the module `Global` apply to the domains.
- `adelicDomain_eq_heightSubgroup`: likewise `Z.adelicDomain i` is the height subgroup of
  `characterLogHom F G_i` for the same `L`.
- `domain_indices`: if `V` contains every archimedean place, then
  `Z.domain V (G.indices V i) = Z.componentDomain V i`. The domain on a tuple `j` is defined
  through a chosen global component `i` with `G.indices V i = j`; this chosen component is `i`
  because `G.indices V` is injective in that case (`GlobalKGroup.oneToOne`).

### Spaces from component spaces

- `IsDomainEquivariant ζ V hc j f`: the equivariance law of `GeometricTests` on the component
  `j`, `f(embedAt z · x) = ζ_V(z)⁻¹ f(x)`. It is preserved by sums, scalar multiples and `0`
  (`IsDomainEquivariant.add`, `IsDomainEquivariant.smul`, `isDomainEquivariant_zero`).
- `geometricTestsOfFamily ζ V harch hc S hS : GeometricTests ζ V`: for any family of submodules
  `S j` of functions on `Z.domain V j` whose elements satisfy `IsDomainEquivariant`, the space
  is `componentSubmodule S`, the functions on the disjoint union whose restriction to every
  component `j` lies in `S j` (`geometricTestsOfFamily_space`). Any choice of local test spaces,
  for example with all archimedean places grouped into one factor, gives such a family.

### The continuous test space

With the point topologies `Component.pointTopology` at the places of `V` and their product on
`G.ComponentPoints V j`, and the subspace topology on `Z.domain V j`:

- `domainCenter V j`: the image of `Z_V` under `Z.embedAt V j`, as a subgroup of
  `Z.domain V j`.
- `continuousDomainSubmodule ζ V hc j`: the continuous `ζ_V⁻¹`-equivariant functions on
  `Z.domain V j` with compact support modulo `domainCenter V j`
  (`mem_continuousDomainSubmodule`).
- `continuousGeometricTests ζ V hc harch : GeometricTests ζ V`, built by
  `geometricTestsOfFamily` from these spaces. `mem_continuousGeometricTests_space`: a function
  on `Σ j, Z.domain V j` belongs to it if and only if it is continuous and on every component
  it is equivariant with compact support modulo the image of `Z_V`.

## What this module does not contain

- No proof of `Z.embedAt V j z ∈ Z.domain V j`; it is the hypothesis `hc`.
- No smoothness or `K`-finiteness on `G_V`: the instance is the continuous space, not
  Arthur's Hecke space `H(G_V^Z, ζ_V)`.
- No topological group structure or local compactness of the point topologies, and no
  closedness of the domains.
