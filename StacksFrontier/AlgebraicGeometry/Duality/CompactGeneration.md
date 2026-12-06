# Detecting derived objects by cohomology and projective separators

Module `StacksFrontier.AlgebraicGeometry.Duality.CompactGeneration`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let 𝒜 be an abelian category with a derived category D(𝒜). By `Stacks.Duality.isZero_of_forall_isZero_homology`, an object of D(𝒜) whose cohomology vanishes in every degree is zero. The theorem `isZero_homology_of_forall_hom_single_shift_eq_zero` detects a single cohomology object: if `P` is projective and detects zero objects by maps out of it, vanishing of all maps P[0]⟦−q⟧ → Y forces Hᑫ(Y) = 0. For projective `P` those derived maps compute maps from `P` to the cohomology object. The regular module of a ring R is a separator of `ModuleCat R` (`isZero_of_forall_hom_unit_eq_zero`) because every element of a module is the image of `1` under a module homomorphism.

The theorem `isZero_of_rightOrthogonal_shiftClosure_map_of_equivalence` transports generation by shifts along an additive equivalence that commutes with shift: if the shifts of a family E have zero right orthogonal in D, so do the shifts of its image in D′.

The module docstring announces that P[0] is a compact generator of D(𝒜), Brown representability for D(𝒜) and D(R), and the transfer of compactness along an equivalence; none of these results is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/CompactGeneration.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 16 declarations of the source file 4 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
