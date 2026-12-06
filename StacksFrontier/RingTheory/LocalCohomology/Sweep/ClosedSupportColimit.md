# The derived supported-sections comparison on K-injectives

Module `StacksFrontier.RingTheory.LocalCohomology.Sweep.ClosedSupportColimit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Every cochain complex of A-modules has a quasi-isomorphism to a K-injective cochain complex. `exists_quasiIso_isKInjective_moduleCat` records this with the hypotheses in the order used by the derived-functor criterion.

For a K-injective complex, the instance `isIso_derivedSectionsWithSupportInUnit_app` shows that the supported-sections comparison into the total right derived functor is invertible. The proof applies the pointwise derived-functor criterion for K-injective replacements to supported sections on the homotopy category followed by localization. The module docstring announces the colimit comparison over closed supports (Tag 0EF1) and further results, which the file does not hold.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/LocalCohomology/Sweep/ClosedSupportColimit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 47 declarations of the source file 2 are kept. The 45 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
