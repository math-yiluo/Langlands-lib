# The continuous test space on `G_V^Z` without a hypothesis on the centre

Lean module: `Langlands.TraceFormula.Ordinary.CentralHeightTests`, namespace
`Langlands.TraceFormula.Ordinary`. It imports `Langlands.TraceFormula.Ordinary.HeightDomainTests`
(`continuousGeometricTests`, `IsDomainEquivariant`, `domainCenter`) and
`Langlands.Stabilization.Geometric.CentralHeightProof` (the theorem `centralHeight`, a proof of
`CentralHeightStatement`).

## Source

J. Arthur, *A stable trace formula I. General expansions*, J. Inst. Math. Jussieu 1 (2002)
(`arthur-stable-trace-formula-I`).

- §1, p. 13: for a finite set `V` of places, `G_V^Z` is the set of `x ∈ G_V` whose height
  `H_G(x)` lies in the image of `a_Z → a_G`.
- §1, p. 14: `H(G, V, ζ) = H(G_V^Z, ζ_V)`, the `ζ_V⁻¹`-equivariant test functions on `G_V^Z`.

## Scope and model

The objects are those of `HeightDomainTests`: a global `K`-group `G : GlobalKGroup F` over a
number field `F`, a central induced torus `Z : GlobalCentralTorus G`, a character
`ζ : Z.Character`, and a finite set `V` of places containing the archimedean places. The
module `HeightDomainTests` builds the continuous test space `continuousGeometricTests ζ V hc
harch` from the hypothesis `hc : ∀ j z, Z.embedAt V j z ∈ Z.domain V j` that `Z_V` lies in
each component domain. The last conjunct of `CentralHeightStatement` is this membership for
every `V`, so `centralHeight` removes the hypothesis. Mathematically, `Z_V ⊆ G_V^Z` because
the height of the image of a central tuple is the image of its height in `a_Z` (the second
conjunct of `CentralHeightStatement`).

## Contents

- `embedAt_mem_domain V j z : Z.embedAt V j z ∈ Z.domain V j`, the conjunct
  `(centralHeight Z).2.2.2 V j z`.
- `centralGeometricTests ζ V harch : GeometricTests ζ V`, defined as
  `continuousGeometricTests ζ V (embedAt_mem_domain V) harch`. Its component spaces are the
  continuous `ζ_V⁻¹`-equivariant functions on `Z.domain V j` with compact support modulo the
  image of `Z_V`, for the product of the point topologies `Component.pointTopology` at the
  places of `V`.
- `centralGeometricTests_eq`: for any proof `hc` of the membership, `centralGeometricTests ζ V
  harch = continuousGeometricTests ζ V hc harch`. This holds by `rfl` (proof irrelevance), so
  the results stated for `continuousGeometricTests` apply here.
- `mem_centralGeometricTests_space`: a function on `Σ j, Z.domain V j` belongs to the space if
  and only if it is continuous and on every component `j` it is equivariant with compact
  support modulo `domainCenter V j`.

## What this module does not contain

- No smoothness or `K`-finiteness on `G_V`: the space is the continuous one, not Arthur's
  Hecke space `H(G_V^Z, ζ_V)`.
