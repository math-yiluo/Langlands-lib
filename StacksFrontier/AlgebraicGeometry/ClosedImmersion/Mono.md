# A closed immersion of locally ringed spaces is a monomorphism

Module `StacksFrontier.AlgebraicGeometry.ClosedImmersion.Mono`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`mono_of_isClosedEmbedding_of_isLocallySurjective`: let `i : Z → X` be a morphism of locally ringed spaces whose base map is a closed embedding and whose structure-sheaf comorphism `i.c` is locally surjective for the topology of opens of `X`. Then `i` is a monomorphism. `subsingleton_factorization` records that a morphism factors in at most one way through any monomorphism of locally ringed spaces, so factorizations through such an `i` are unique, as in the uniqueness part of [Tag 01HP](https://stacks.math.columbia.edu/tag/01HP).

To cancel `i` from two composites, first cancel its injective base map. By `eq_of_isLocallySurjective_comp_eq`, a locally surjective morphism of presheaves can be cancelled on the left against morphisms into a separated presheaf, since every section has lifts on a covering sieve. Apply this with the pushed-forward sheaf of the source of the two maps. By `pushforward_map_injective`, pushforward along an inducing map is faithful, since each source open is the inverse image of a target open, so equality after pushforward recovers equality of the original maps. The intermediate result `presheafedSpaceHom_eq_of_comp_eq`, for presheafed spaces, requires the presheaf of the test object to be a sheaf; no local generation of the kernel is needed.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ClosedImmersion/Mono.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
