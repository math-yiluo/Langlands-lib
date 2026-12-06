# Parity submodules under graded ring homomorphisms

Module `StacksFrontier.RingTheory.DividedPowers.TateResolution.UniversalProperty`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `Aᵢ` and `Dᵢ` be families of submodules indexed by degree, and let `g : A →+* D` send `Aᵢ m` into `Dᵢ m` for every `m`. Then `ringHom_mem_positiveEvenPart` sends the positive even part of `A` into that of `D`, and `ringHom_mem_oddPart` does the same for the odd parts. Both parts are suprema of the homogeneous pieces of the given parity, and the private `ringHom_mem_iSup` handles a supremum by induction on membership, using that `g` preserves zero and addition. No grading instance, divided-power hypothesis or extension property is needed.

The module docstring also announces the lift out of an odd-variable extension, with its uniqueness and grading, the Koszul commutation rule and the divided-power vanishing lemmas (Tags 09PH and 09PN); none of these is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/DividedPowers/TateResolution/UniversalProperty.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 22 declarations of the source file 3 are kept. The 19 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 9 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
