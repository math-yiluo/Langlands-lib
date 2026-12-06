# Regular scalars and associated primes

Module `StacksFrontier.RingTheory.Depth.Ext`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a Noetherian commutative ring R and an R-module N, `isSMulRegular_iff_forall_notMem_associatedPrimes` says that multiplication by a on N is injective if and only if a lies in no associated prime of N. The theorem does not require N to be finite or nonzero.

If a lies in an associated prime, some power of a annihilates a nonzero element witnessing the prime as the radical of its annihilator; this contradicts injectivity of powers. Conversely, noninjectivity yields a nonzero z killed by a. Its cyclic submodule has an associated prime, also associated to N by inclusion, and annihilation of that submodule puts a in the prime.

The module docstring announces the characterization of the depth of a finite module over a Noetherian local ring as the least i with Ext^i(κ, M) ≠ 0 (Tag 00LW), which is not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 3.1.9 | `isSMulRegular_iff_forall_notMem_associatedPrimes` | affine case X = Spec R |
| SGA | 2 III 2.1 | `isSMulRegular_iff_forall_notMem_associatedPrimes` | (ii) ⇔ (iv) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Depth/Ext.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 1 are kept. The 19 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 2 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 39 others belong to declarations left out.
