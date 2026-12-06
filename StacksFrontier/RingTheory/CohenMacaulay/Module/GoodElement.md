# Associated primes and the depth–coheight bound

Module `StacksFrontier.RingTheory.CohenMacaulay.Module.GoodElement`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a finite module over a Noetherian local ring, a regular element in the maximal ideal allows an annihilator witness to be chosen outside its multiple of the module. The argument uses injectivity of multiplication and separatedness for powers of the element. This gives an associated prime of the quotient strictly containing each original associated prime (`associatedPrime_lift_of_regular`).

Iterating through a regular sequence in the maximal ideal bounds its length by the dimension of the closed set defined by any original associated prime (`reg_seq_len_le_krullDim_zeroLocus`). The theorem `depth_le_krullDim_zeroLocus_of_mem_associatedPrimes` takes the supremum of these lengths: for a finite nonzero module and an associated prime p, depth ≤ dim V(p). The file also defines `IsCohenMacaulay`, for a finite nonzero module over a local ring, as equality of support dimension and depth.

The module docstring announces the good-element quotient theorem and maximal regular sequences; neither is in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 16.5.1 | `IsCohenMacaulay` | nonzero-module clause |
| EGA | IV 5.7.1 | `IsCohenMacaulay` | F is Cohen–Macaulay at x |
| EGA | IV 7.5.3 | `IsCohenMacaulay` |  |
| EGA | 0 16.4.6 | `depth_le_krullDim_zeroLocus_of_mem_associatedPrimes` | (iii) |
| EGA | IV 21.1.10 | `depth_le_krullDim_zeroLocus_of_mem_associatedPrimes` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/CohenMacaulay/Module/GoodElement.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 22 declarations of the source file 9 are kept. The 13 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 11 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 5 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 7 others belong to declarations left out.
