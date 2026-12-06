# Transport of internal Hom along a ringed-site equivalence

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.InternalHom.SheafHomSiteEquivalence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X and Y be ringed sites with all three universes equal (`RingedSite.{u, u, u}`), whose underlying categories are equivalent by functors continuous in both directions, with structure-ring maps φ and ψ in the two directions compatible with the unit and counit. `pushComplex` applies module pushforward termwise; on a slice `sliceFunctor` uses the induced equivalence of module categories. `siteEquivSectionIso` identifies the local section complexes of the transported Hom through `homComplexMapIso`, the isomorphism of Hom complexes induced by a fully faithful additive functor, applied to that equivalence. Its component formulas apply the slice functor to the local Hom maps.

The naturality of `φ` (`phi_naturality_apply`) makes this comparison linear over the destination ring (`siteEquivSectionLinearEquiv`), and it is compatible with further restriction (`siteEquivSectionLinearEquiv_natural`). Thus `siteEquivSheafHomComplexIso` assembles it into a chain isomorphism `φ_* SheafHom^•(A, B) ≅ SheafHom^•(φ_* A, φ_* B)` for complexes `A`, `B`. `siteEquivDerivedSheafHomIso` gives `φ_* RSheafHom(K, L) ≅ RSheafHom(φ_* K, φ_* L)` in the derived category: it takes a representative of `K` and the chosen K-injective resolution of `L`, keeps the transport of the latter K-injective because the inverse pushforward is an exact left adjoint (Tag 08BJ), and takes the class of the chain-level transport. Exactness of `φ_*` is an instance hypothesis of this result, not an instance; `pushforward_preservesFiniteLimits` and `pushforward_preservesFiniteColimits` discharge it.

When `φ` is itself an isomorphism, the inverse structure map and its two compatibilities are built from `φ⁻¹`. `siteEquivSheafHomComplexIsoOfIso` and `siteEquivDerivedSheafHomIsoOfIso` give those specialized comparisons, the latter again with exactness of `φ_*` as instance hypotheses (`pushforward_preservesFiniteLimitsOfIso`, `pushforward_preservesFiniteColimitsOfIso`).

The module docstring also announces the naturality of the chain-level transport in both variables, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/SheafHomSiteEquivalence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 29 declarations of the source file 24 are kept. The 5 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.homComplexMapIso_apply`, `AlgebraicGeometry.RingedSite.sheafHomSection_ext_v`, `AlgebraicGeometry.RingedSite.siteEquivSheafHomComplexIsoOfIso_natural`, `AlgebraicGeometry.RingedSite.siteEquivSheafHomComplexIso_natural`, `AlgebraicGeometry.RingedSite.sliceFunctor_isEquivalence`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
