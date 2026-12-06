# Lifting the coefficient ring without changing derived modules

Module `StacksFrontier.Homology.TorAmplitude.DerivedComparison`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative ring `R : Type u`, `scalarLift` restricts scalars along `ULift.ringEquiv`, a functor `ModuleCat.{max u v} R ⥤ ModuleCat.{max u v} (ULift.{v} R)`: the coefficient ring changes, the module universe does not, and the target ring lives in the universe of its own modules. The instances `scalarLift_isEquivalence` and `scalarLift_mapHomologicalComplex_isEquivalence` make it an equivalence on modules and on ℤ-indexed cochain complexes. For the induced localizer morphism between the quasi-isomorphism localizers, `scalarLift_localizerMorphism_functor_isEquivalence`, `scalarLift_localizerMorphism_isInduced` (a map is a quasi-isomorphism iff its image is) and `scalarLift_localizerMorphism_isLocalizedEquivalence` hold, and `scalarLift_mapDerivedCategory_isEquivalence` gives an equivalence of derived categories.

The module docstring also announces the comparison of derived and termwise Tor amplitude and the flatness of the cokernel of a complex with Tor amplitude in `[a, b]` (Tag 0653), which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/TorAmplitude/DerivedComparison.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 26 declarations of the source file 7 are kept. The 19 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
