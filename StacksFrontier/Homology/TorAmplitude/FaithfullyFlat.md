# Chain models for comparing Tor along scalar extension

Module `StacksFrontier.Homology.TorAmplitude.FaithfullyFlat`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

All rings and modules live in one universe `u`. For a commutative ring `R` and an `R`-module `M`, `projResComplex M` is the chosen projective resolution of `M` placed in degrees `≤ 0`; for a cochain complex `K` of `R`-modules, `derivedTensorHomology K M i` is the degree-`i` cohomology of the total tensor complex `K ⊗ projResComplex M`, and `HasTorAmplitude K a b` asks that it vanish for all `M` and all `i` outside `[a, b]`.

For an `R`-algebra `A` and a complex `K` of `A`-modules, `derivedTensorHomologyA` computes the same cohomology over `A`, using the resolution extended to `A`. `restrictTensorLeftExtendIso` is the projection formula `restrict (K ⊗_A (A ⊗_R P)) ≅ (restrict K) ⊗_R P` on complexes, and `derivedTensorHomologyARestrictIso` identifies the restriction of `derivedTensorHomologyA` to `R` with `derivedTensorHomology` of the restricted complex. For a tower `R → A → B` with `B` flat over `A`, `extendTensorLeftIso` (extension of scalars commutes with the total tensor product), `extendComplexTowerIso` and `derivedTensorHomologyBIso` identify the test cohomology of the termwise base change of `K` to `B`, restricted to `R`, with the extension to `B` of `derivedTensorHomologyA`. The isomorphisms are built degreewise on the summands of the total tensor complexes and checked against both differential components; flatness enters through exactness of extension of scalars.

`singleTensorLeftMapHomologicalComplexIso`: tensoring a complex with a module placed in degree zero is termwise tensoring by that module.

The module docstring also announces the faithfully flat invariance of Tor amplitude (Tag 0DJF) and the comparison of `derivedTensorHomology` with Mathlib's `Tor`, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/TorAmplitude/FaithfullyFlat.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 52 declarations of the source file 38 are kept. The 14 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
