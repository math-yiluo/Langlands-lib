# The incidence family over the nonvanishing open

Module `StacksFrontier.AlgebraicGeometry.GoodNeighbourhood.IncidenceGraph`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over a field `k`, let `L` be invertible on `X`, with global sections `vⱼ`, `w₀`, and let `V ⊆ X` be an open disjoint from the support of the zero scheme of `w₀`. The family cut out in `X ×ₖ 𝔸ᶜₖ` by all the incidence equations `vⱼ − tⱼ w₀` restricts over `V` to the graph of the map with coordinates `vⱼ/w₀`. In Lean, `exists_isOpenImmersion_incidence` gives an open immersion from `V` into the incidence scheme; its composite with the first projection is the inclusion into `X`, and its range is exactly the inverse image of `V` under that projection.

The proof uses `existsUnique_smul_eq_of_forall_notMem_support`: multiplication by a nowhere vanishing section identifies functions with sections of the invertible module, giving a unique quotient. These quotients define a graph on which all the equations vanish. Conversely, the equations force the coordinate functions on the restricted incidence scheme to equal the pulled-back quotients, so projection and graph are inverse as morphisms of schemes. No division is asserted along the zero scheme.

For the pullback computation, `exists_pullbackGlobalSections_transport` takes `m ≫ pr = m'` and supplies an injective additive, scalar-compatible map on global sections from `m* pr* L` to `m'* L` carrying successive pullback of each section to direct pullback. It is induced by the composition isomorphism for pullbacks.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/GoodNeighbourhood/IncidenceGraph.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
