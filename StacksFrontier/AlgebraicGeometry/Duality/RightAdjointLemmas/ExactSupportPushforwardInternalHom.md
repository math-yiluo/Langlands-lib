# Naturality of ordinary internal Hom with exact support

Module `StacksFrontier.AlgebraicGeometry.Duality.RightAdjointLemmas.ExactSupportPushforwardInternalHom`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a closed quotient morphism i : Z ⟶ X of ringed spaces and N a sheaf of 𝒪_Z-modules, `pushforwardInternalHom` packages the underived isomorphism 𝓗om_X(i_* N, F) ≅ i_* 𝓗om_Z(N, i^! F), natural in F, with i^! F the ordinary sheaf Hom with exact support; the isomorphism is the imported `sheafHomPushforwardNatIso`. The package records that it is contravariantly natural in N, with the induced maps spelled as precomposition on internal Hom sheaves.

The categorical lemmas `conjugateEquiv_comp_left` and `conjugateEquiv_comp_right` move conjugates (mates) through compositions of adjunctions, using `Adjunction.comp_homEquiv_apply`. `conjugateEquiv_sheafTensor_map_precomp` identifies the conjugate of tensoring by a map with precomposition on internal Hom, in the form `internalHomPrecompNatTrans`, whose components are the precomposition maps. Thus `sheafHomPushforwardMap_app` identifies the induced map on the ambient Hom as precomposition by i_* g, and `pushforwardSheafHomExactSupportMap_app` identifies the induced map on the closed-space Hom followed by pushforward, after stripping the pullback and pushforward factors of the composite adjunction. Substituting these descriptions into the conjugate naturality square gives the precomposition square. This is an ordinary sheaf comparison, not yet a derived one.

The module docstring also lists a lemma cancelling a pair of isomorphisms across a commuting square; it is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/RightAdjointLemmas/ExactSupportPushforwardInternalHom.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 18 are kept. The 1 left out are not needed by the results for which the extract is made: `CategoryTheory.isoInvCompCancel`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
