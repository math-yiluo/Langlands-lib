# Generator sections on an open

Module `StacksFrontier.AlgebraicGeometry.NormInvertible.Generators`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a sheaf of modules `L` on a ringed space `X`, `GeneratorSections X L U` consists of the sections `t` over `U` such that for every open `V ⊆ U`, multiplication by `t|_V` is a bijection from `𝒪_X(V)` to `L(V)`. Thus a generator section supplies a basis on all smaller opens, not just a generator of the module of sections on `U`. The definition assumes neither invertibility of `L` nor local stalks. The file holds only this definition: the calculus of comparison scalars, restriction and transition units described in the module docstring is not in it.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/NormInvertible/Generators.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 27 declarations of the source file 1 are kept. The 26 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
