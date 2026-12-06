# Transport of twisting coefficients along a graded Proj map

Module `StacksFrontier.AlgebraicGeometry.Blowup.TwistOneBaseTransport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

All three results live in `Stacks.ProjTwistComparison` and concern a graded ring map `φ : 𝒜 →+*ᵍ ℬ` with `ℬ₊ ≤ 𝒜₊.map φ`, so that `AlgebraicGeometry.Proj.map φ` is defined. `val_app_proj_map` expresses the pullback of a structure-sheaf section pointwise: at a point y its underlying fraction is the fibre map applied to the value at the point below. `fibreMap_trivializingFun` shows that, for `φ f = g` and any integer n, the fibre map carries the trivializing value `f ^ n.toNat / f ^ (-n).toNat` of f (over an open inside the basic open of f) to that of g.

`app_trivializingEquiv_symm` applies these facts in degree one. Let f ∈ 𝒜 1 and g ∈ ℬ 1 with `φ f = g`, and let W be an open inside the basic open of f whose preimage lies inside the basic open of g. A section t of the twist `𝒪(1)` over W is a function times the trivializing section of f. Pulling that coefficient back along `Proj.map φ` gives the coefficient of the transported section `sectionsMap φ hφ 1 W t` against the trivializing section of g. The proof compares the two coefficients after multiplying by the trivializing value pointwise, where the coefficient is unique. The comparison uses the map between the two structure rings; it is not a linear-map identity over a fixed common ring.

The module docstring also announces the blowup statements built on this: that the Tag 01NO chart transition lies over the base, and the transports of `baseSection` and `chartCoeff` along it. Those results are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Blowup/TwistOneBaseTransport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 3 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
