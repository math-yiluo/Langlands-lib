# Bounded coherent derived direct images with proper support

Module `StacksFrontier.AlgebraicGeometry.ProperSupportCoherent.DerivedDirectImage`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`HasCoherentBoundedDirectImages` requires every integer-indexed `Rᵖ f_* M` to be coherent and all sufficiently high ones zero. `nonempty_homology_derivedPushforward_single_zero` identifies these modules with the cohomology of `Rf_*(M[0])`. So `Rf_*(M[0])` lies in D^b_Coh(𝒪_S) when `M` has this property (`derivedCategoryBBounded_derivedPushforward_single_zero`); shifting gives `M[c]` (`derivedCategoryBBounded_derivedPushforward_singleFunctor`) and hence any `E` concentrated in one degree (`derivedCategoryBBounded_derivedPushforward_of_pure`). `derivedCategoryBBounded_derivedPushforward_of_bounded`, with no hypothesis on `f` or `S`, inducts on the length of the window along truncation triangles: `Rf_*` is exact, and D^b_Coh(𝒪_S) is closed under extensions in distinguished triangles because coherent modules form a weak Serre subcategory (`isCoherent_isWeakSerre`).

Let `S` be Noetherian and `f : X ⟶ S` locally of finite type. `hasCoherentBoundedDirectImages_of_isProperOver_supp` applies to a coherent module whose support is proper over `S`. The reduction to a coherent module on the scheme-theoretic support, proper over `S`, and the proper coherence input (`forall_isCoherent_rightDerivedPlus_of_isProper`) give coherence; eventual vanishing comes from the uniform vanishing degree for that proper, hence quasi-compact and quasi-separated, morphism over the quasi-compact base. `derivedCategoryBBounded_derivedPushforward_of_isProperOver_supp` then gives bounded coherent cohomology of `Rf_*E` for a bounded `E` whose cohomology sheaves are coherent with supports proper over `S` (the dévissage behind Stacks, Tag 08E2). Both proper-support conclusions take the affine-base proper coherence statement `HigherDirectImageIsCoherentOverAffineBase` as a hypothesis.

The module docstring also lists the case of an affine `f`, which is not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 I 3.4 | `isCoherent_isWeakSerre` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProperSupportCoherent/DerivedDirectImage.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 14 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.ProperSupportCoherent.derivedCategoryBBounded_derivedPushforward_of_isAffineHom`, `Stacks.AlgebraicGeometry.ProperSupportCoherent.hasCoherentBoundedDirectImages_of_isAffineHom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
