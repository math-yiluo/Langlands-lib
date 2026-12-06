# Comparing local cohomology modules over a Noetherian ring

Module `StacksFrontier.RingTheory.LocalCohomology.HigherDegree.CohomologyWithSupportComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a Noetherian ring `A` in `Type u`, a finitely generated ideal `I`, an `A`-module `M` in the same universe and any degree `i : ℤ`, `localCohomologyWithSupportInIsoLocalCohomologyModule` identifies the degree-`i` local cohomology of `M[0]` with support in `V(I)` (`localCohomologyWithSupportIn`, computed by the total right derived functor of `V(I)`-supported sections) with `localCohomologyModule A I hI M i`, the degree-`i` local cohomology in the coreflection model of Stacks 0A6Q. It applies the degree-`i` cohomology functor to the canonical comparison map of the two models at `M[0]` (Stacks 0A6U), which is invertible over a Noetherian ring (Stacks 0955).

The module docstring announces the comparison `H^p(U, M̃) ≅ H^{p+1}_{V(I)}(M)` of Stacks 0DWR above degree zero and the vanishing results leading to it; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/LocalCohomology/HigherDegree/CohomologyWithSupportComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 14 declarations of the source file 1 are kept. The 13 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 3 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
