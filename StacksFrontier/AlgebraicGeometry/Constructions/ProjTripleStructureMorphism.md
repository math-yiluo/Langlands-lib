# Degree-zero elements in homogeneous localization

Module `StacksFrontier.AlgebraicGeometry.Constructions.ProjTripleStructureMorphism`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be an `ℕ`-graded commutative ring and g homogeneous of degree m. For `z ∈ A₀`, `Stacks.AlgebraicGeometry.ProjTripleStructureMorphism.fromZeroRingHom_eq_awayMk` identifies the image of z in the degree-zero localization at g with `z/g⁰`, using z in degree `0 ⋅ m`. The fractions agree in the ordinary localization since `g⁰ = 1`, and the embedding of the homogeneous localization is injective. No positivity assumption on m is needed for the formula.

The module docstring describes the degree-zero ring map of a triple and its compatibility with the structure morphism `Proj(A) ⟶ Spec(A₀)`; neither is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/ProjTripleStructureMorphism.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 28 declarations of the source file 1 are kept. The 27 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 8 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
