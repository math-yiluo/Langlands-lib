# Completing a finite algebra by scalar extension

Module `StacksFrontier.RingTheory.AdicCompletion.Algebraization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finite algebra D over a commutative Noetherian ring R, `ofTensorProductAlgEquiv` identifies R̂⊗ᵣD with the completion of D along the extended ideal ID, as R-algebras, where R̂ is the I-adic completion of R. The underlying linear equivalence `ofTensorProductLinearEquiv` has a formula at each finite truncation: on a pure tensor it multiplies the image of the first factor's evaluation by the image of the second factor (`ofTensorProductLinearEquiv_tmul_eval`). Testing at every truncation proves multiplicativity and the unit identity. The module docstring also announces an algebraization theorem for quotients of adic completions; it is not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 1 III 1.6 | `ofTensorProductAlgEquiv` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/AdicCompletion/Algebraization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 22 declarations of the source file 3 are kept. The 19 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
