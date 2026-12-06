# Pullback of generating sections with an arbitrary index type

Module `StacksFrontier.AlgebraicGeometry.StalkwiseGeneration.PullbackUniverse`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism `f : X → Y` of schemes, an invertible `𝒪_Y`-module L, and a stalkwise generating family `(s_i)_{i ∈ I}` of global sections, `AlgebraicGeometry.generatesStalks_pullbackGlobalSections'` gives stalkwise generation of `f^*L` by the pulled-back family. The index type I can lie in a universe independent of the schemes. At `x ∈ X`, choose a section nonvanishing at `f(x)`. The proof applies the rank-one spanning criterion to the singleton family consisting of its pullback, then uses monotonicity of span to pass to all the pulled-back sections.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/StalkwiseGeneration/PullbackUniverse.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
