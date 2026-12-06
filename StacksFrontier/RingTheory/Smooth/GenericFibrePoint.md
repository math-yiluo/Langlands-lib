# The generic point of a smooth geometrically irreducible fibre

Module `StacksFrontier.RingTheory.Smooth.GenericFibrePoint`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a ring map R → B and an ideal r of R, `Ideal.map_le_of_comap_eq` shows that every ideal of B contracting to r contains the extension rB, and `Ideal.comap_map_eq_self_of_exists_comap_eq` that rB contracts to r as soon as some ideal of B does.

Now let R → B be smooth, with the morphism of spectra geometrically irreducible, and let r be prime. The morphism of spectra is then surjective, so `Ideal.comap_map_eq_self_of_smooth_of_geometricallyIrreducible` gives that rB contracts to r. By `Ideal.comap_mk_map_eq`, the point of Spec B defined by rB, prime by `Ideal.isPrime_map_of_smooth_of_geometricallyIrreducible`, lies in the fibre over r. `Ideal.eq_map_of_mem_fiber_of_fiber_le` shows that a point of that fibre lying below every point of the fibre has ideal rB.

R and B lie in one universe. The module docstring also announces that rB is the generic point of the fibre; that theorem is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Smooth/GenericFibrePoint.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 5 are kept. The 1 left out are not needed by the results for which the extract is made: `Ideal.isGenericPoint_map_of_smooth_of_geometricallyIrreducible`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
