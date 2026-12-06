# Cohomology when all positive higher direct images vanish

Module `StacksFrontier.AlgebraicGeometry.LeraySectionsCollapse.Leray`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism of ringed spaces f : X ⟶ Y and a sheaf F of 𝒪_X-modules whose higher direct images `(modulePushforward f).rightDerived q` are zero for every q > 0, `cohomologyIsoOfVanishingHigherDirectImages` gives an isomorphism Hᵖ(X, F) ≅ Hᵖ(Y, f_*F) of cohomology over the top opens, for every p : ℕ (Tag 01F4, part (1)). `schemeCohomologyIsoOfVanishingHigherDirectImages` is the same statement for a morphism of schemes, obtained by applying the ringed-space version to the underlying morphism.

The proof does not use the Leray spectral sequence. Abelian-group-valued global sections on X are literally f_* followed by global sections on Y. `derivedSectionsUnit` is the comparison transformation of Tag 05T2 from this functor to the composite R f_* ⋙ RΓ(Y, -) of the two bounded-below right derived functors, built from their units. The instance `isRightDerivedFunctor_derivedSectionsUnit` shows that this composite is a right derived functor of Γ(X, -) (Tag 015M), because the pushforward of an injective module sheaf has right acyclic global sections (`rightAcyclic_secF_modulePushforward_obj`). Uniqueness of right derived functors then gives `rightDerivedFunctorPlusCompIso`: RΓ(X, -) ≅ R f_* ⋙ RΓ(Y, -) as functors from D⁺(Mod(𝒪_X)) to D⁺(Ab).

`derivedPushforwardSingleIso` gives R f_*(F[0]) ≅ (f_*F)[0] for F right acyclic for f_*, and `rightDerivedPlusObjPushforwardIso` evaluates `rightDerivedFunctorPlusCompIso` at F[0], applies this collapse and takes homology in degree p : ℤ. `rightAcyclic_modulePushforward_of_isZero_rightDerived` turns the vanishing hypothesis into right acyclicity for the pushforward, which is left exact, by part (2) of Tag 015C. The main isomorphism composes these with the identification of the ℕ-indexed and ℤ-indexed right derived functors.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01F4](https://stacks.math.columbia.edu/tag/01F4) | `cohomologyIsoOfVanishingHigherDirectImages` | part (1) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4½ Arcata 2.3.5 | `cohomologyIsoOfVanishingHigherDirectImages` | H^p(X,F)=H^p(Y,f_*F) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LeraySectionsCollapse/Leray.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
