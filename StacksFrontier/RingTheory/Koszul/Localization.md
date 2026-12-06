# Localization tests for Koszul regularity

Module `StacksFrontier.RingTheory.Koszul.Localization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f be a finite sequence in a commutative ring R.

- `Koszul.seqComplexTensorCongr` and `Koszul.homologyTensorCongr` turn a linear equivalence of coefficient modules into isomorphisms of Koszul complexes and of their homology, so `Koszul.isKoszulRegularOn_of_linearEquiv` and `Koszul.isH1RegularOn_of_linearEquiv` transport both regularity predicates. `Koszul.ridLocalization` identifies Rₚ ⊗[R] R with Rₚ.
- `Koszul.subsingleton_homology_of_forall_localization_maximal`: if the degree-i Koszul homology of the image of f with coefficients in Rₚ ⊗[R] M vanishes for every maximal ideal P, so does the degree-i homology over R. The proof combines flat base change of Koszul homology (`KoszulC.homology_baseChange_linearEquiv`) with detection of zero modules at maximal ideals.
- `Koszul.isKoszulRegularOn_of_forall_localization_maximal` deduces Koszul regularity on M from that on every Rₚ ⊗[R] M; `Koszul.isKoszulRegular_of_forall_localization_maximal` and `Koszul.isKoszulRegular_of_forall_localization_prime` are the versions for the sequence itself, over maximal or over all prime ideals.
- `Koszul.isKoszulRegular_map_of_flat` and `Koszul.isH1Regular_map_of_flat`: both regularity notions pass to the image of f in a flat R-algebra S.

The localization results require M, and the flat-map lemmas S, to lie in the universe of R. They give only the local-to-global direction, for Koszul regularity; the module docstring also announces equivalences and the corresponding statements for H₁-regularity, which are not in the file. The file cites Tags 063G and 062E.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Koszul/Localization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 12 are kept. The 5 left out are not needed by the results for which the extract is made: `Koszul.isH1RegularOn_of_forall_localization_maximal`, `Koszul.isH1Regular_iff_forall_localization_maximal`, `Koszul.isH1Regular_of_forall_localization_maximal`, `Koszul.isH1Regular_of_forall_localization_prime`, `Koszul.isKoszulRegular_iff_forall_localization_maximal`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
