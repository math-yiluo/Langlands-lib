# Derived pushforward commutes with uniformly bounded direct sums

Module `StacksFrontier.AlgebraicGeometry.Duality.DerivedPushforward.BoundedDirectSums`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : X → Y be a quasi-compact quasi-separated morphism. For a family E indexed in the scheme universe with a common lower bound a and upper bound b, `isIso_sigmaComparison_of_isGE_isLE` proves that the canonical map from the direct sum of Rf_*E to Rf_* of the direct sum is invertible. No quasi-coherence assumption on the family is imposed, and the models of D(𝒪_X) and D(𝒪_Y) are arbitrary instances `HasDerivedCategory.{w}`. The reformulation as preservation of the direct sum, announced in the module docstring, is absent.

Placing a module in degree a preserves direct sums (`preservesColimitsOfShape_discrete_singleFunctor`). For n = m − a ≥ 0, `singleCompDerivedPushforwardHomologyIso` identifies Hᵐ(Rf_*(ℱ[a])) with Rⁿf_*ℱ naturally in the module ℱ; below degree a both sides of the comparison vanish. Since higher direct images of f commute with direct sums (Tag 07TB), `isIso_sigmaComparison_singleFunctor_obj` follows for modules placed in degree a by detection of isomorphisms on cohomology, and `isIso_sigmaComparison_of_isGE_isLE_self` extends it to families concentrated in degree a. The general uniformly bounded statement then follows by induction on the width of the common interval using a truncation triangle and the comparison at its two outer terms.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/DerivedPushforward/BoundedDirectSums.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 8 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.Duality.DerivedPushforward.preservesColimit_discrete_of_isGE_isLE`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
