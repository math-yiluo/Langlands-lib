# Spreading out proper modifications from a closed-point stalk

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.RationalSingularities.LocalBirationalExtensions`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`IsZeroFirstStructureSheafCohomology X` is the vanishing `H¹(X, 𝒪_X) = 0`, in the spelling that `DefinesRationalSingularity` uses. `definesRationalSingularity_iff`: a domain defines a rational singularity exactly when this vanishing holds on each normal modification of its spectrum (by definition).

`exists_isPullback_fromSpecStalk_of_isProper` concerns a closed point `x` of a scheme `X` whose open complement has quasi-compact inclusion. A proper morphism `p : Y ⟶ Spec 𝒪_{X,x}` of finite presentation that is an isomorphism over the preimage of the complement is the base change along `Spec 𝒪_{X,x} ⟶ X` of a proper morphism `g : X′ ⟶ X` of finite presentation that is an isomorphism over `X ∖ {x}`. The proof uses the equivalence of [Stacks, Tag 0B3X] for `g` and the properness criterion of [Stacks, Tag 0BFN].

`ModificationIsFinitePresentationAway x hx` (for `𝒪_{X,x}` a domain) says that every normal modification of `Spec 𝒪_{X,x}` is of finite presentation and an isomorphism over the punctured spectrum.

The module docstring also announces the argument of [Stacks, Tag 0BG0] at a closed point and the two properties of the spread-out morphism it uses; these are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 8.1.2 | `exists_isPullback_fromSpecStalk_of_isProper` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/RationalSingularities/LocalBirationalExtensions.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 5 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.SpreadOutIsNormalModification`, `AlgebraicGeometry.SpreadOutVanishingDescends`, `AlgebraicGeometry.definesRationalSingularity_stalk`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
