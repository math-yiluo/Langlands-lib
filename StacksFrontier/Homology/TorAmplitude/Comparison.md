# Computing certified derived tensor by termwise tensor

Module `StacksFrontier.Homology.TorAmplitude.Comparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring `R` (modules in the universe of `R`) and an `R`-module `N`, the file constructs the total left derived functor of termwise tensoring by `N` and uses it to compute any certified derived tensor product with `N[0]` on bounded above complexes of flat modules.

- `exists_projective_resolution`: every strictly bounded above complex receives a quasi-isomorphism from a strictly bounded above complex of projectives; by `kFlat_of_isStrictlyLE_projective` such a complex is K-flat. Tensoring on either side with a K-flat complex preserves quasi-isomorphisms (`quasiIso_tensorRight_map`, `quasiIso_tensorLeft_map`), and `quasiIso_tensorModuleRight_map` gives the same for termwise tensoring by `N` when source and target are K-flat.
- `termwiseTensorSingleIso` identifies termwise tensoring by `N` with the total tensor product with `N[0]`. `termwiseDerived` and `termwiseDerivedCounit` give the total left derived functor and its counit, invertible on K-projective complexes (`isIso_termwiseDerivedCounit_app`).
- For a bifunctor `derivedTensor` with maps `comparison N` that `isLeftDerived N` certifies as exhibiting `- ⊗ᴸ N[0]` as the left derived functor of termwise tensoring for every `N`, `isIso_comparison_app_of_isKProjective` and `isIso_comparison_app_of_flat` make `comparison N` invertible at K-projective complexes and at bounded above complexes of flat modules. Then `certifiedTensorHomologyIsoOfFlat` identifies the cohomology of the derived tensor with that of the termwise tensor complex, and `hasTorAmplitude_iff_termwise_of_flat` equates Tor amplitude in `[a, b]` with vanishing of the termwise tensor cohomology outside `[a, b]` for every module.

The counit is computed at K-projective complexes by pointwise derivation on the homotopy category; uniqueness of left derived functors transfers this to the certified comparison, and a projective resolution with the tensor interchange square extends it to flat complexes. Nothing here constructs the derived tensor of two arbitrary objects.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4½ Etat_0 3.1.9 | `exists_projective_resolution` | Part 1, special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/TorAmplitude/Comparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
