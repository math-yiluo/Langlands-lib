# Derived internal Hom and pushforward with exact support

Module `StacksFrontier.AlgebraicGeometry.Duality.RightAdjointLemmas.ExactSupportDerivedInternalHomBifunctor`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a closed quotient morphism i : Z ⟶ X of ringed spaces, with derived categories at `HasDerivedCategory.standard`, `derivedSheafHomPushforwardNatIso` identifies, for each fixed M in D(𝒪_Z), the functors on D(𝒪_X)

R𝓗om_X(Ri_* M, −) ≅ Ri_* R𝓗om_Z(M, i^!(−)),

where i^! here denotes derived sheaf Hom with exact support and Ri_* is induced by the exact underived direct image. Both sides are the abbreviations `derivedSheafHomPushforward` and `pushforwardDerivedSheafHomExactSupport`.

`derivedSheafHomComparison_naturality` and `derivedSheafHomComparison_naturality_target` say that the K-injective model of derived internal Hom on a ringed space is natural, with `sheafHomComplexHomMap` the induced map of internal Hom complexes. The structure `PushforwardSheafHomComplex` records an isomorphism i_* SheafHom^•_Z(M, ℰom(𝒪_Z, I)) ≅ SheafHom^•_X(i_* M, I) of complexes natural in I, with ℰom(𝒪_Z, I) the termwise exact-support Hom, and `pushforwardSheafHomComplex` builds it from the underived identification. For a cochain complex M and a K-injective I, exact-support Hom of I is K-injective on Z, so `derivedSheafHomPushforwardModelIso` identifies the two sides at the class of I. `derivedSheafHomPushforwardModelIso_natural` gives compatibility with maps between K-injective targets, and `exists_derivedSheafHomPushforwardCochainNatIso` extends the identification along the functorial K-injective resolution to a natural isomorphism, chosen as `derivedSheafHomPushforwardCochainNatIso`. For arbitrary M, conjugation by the chosen isomorphism with the class of a representative complex (`derivedSheafHomPushforwardRepresentative`, `pushforwardDerivedSheafHomExactSupportRepresentative`) transports it.

`derivedSheafHomExactSupportPushforwardNatIso` specializes to the structure sheaf of Z, whose derived internal Hom functor is the identity, giving Ri_* ∘ i^! ≅ R𝓗om_X(Ri_* 𝒪_Z, −).

The module docstring also announces naturality in the source complex, the identification on K-injective representatives for an arbitrary object of D(𝒪_Z), and formulas for the components of both isomorphisms; none of these is in the file, so the isomorphisms are stated in the target variable only and their components are not described.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0E2I](https://stacks.math.columbia.edu/tag/0E2I) | `derivedSheafHomPushforwardNatIso` | the derived isomorphism, as an isomorphism of functors on D(O_X) |
| [0A77](https://stacks.math.columbia.edu/tag/0A77) | `derivedSheafHomExactSupportPushforwardNatIso` | via the derived internal Hom bifunctor |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/RightAdjointLemmas/ExactSupportDerivedInternalHomBifunctor.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 36 declarations of the source file 22 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
