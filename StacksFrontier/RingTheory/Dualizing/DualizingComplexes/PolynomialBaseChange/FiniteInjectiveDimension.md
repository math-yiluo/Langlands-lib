# Finite injective dimension under exact transport

Module `StacksFrontier.RingTheory.Dualizing.DualizingComplexes.PolynomialBaseChange.FiniteInjectiveDimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

- `Dualizing.finiteInjectiveDimension_mapDerivedCategory`: let `F : ModuleCat R ⥤ ModuleCat S` be additive and exact (preserving finite limits and finite colimits), with `S` small in the target universe, and suppose `F` sends every injective module to one of finite injective dimension. Then `F.mapDerivedCategory` sends an object of finite injective dimension to one of finite injective dimension.

The proof applies `F` termwise to a bounded complex of injectives representing `K`; the result is bounded in the same interval and has terms of finite injective dimension, so it has finite injective dimension.

The other declarations are private auxiliaries for polynomial base change: `isDualizingComplex_of_iso`, `finiteCohomology_mapDerivedCategory` (an exact functor preserving finite generation preserves finitely generated cohomology), finiteness under extension and restriction of scalars, and comparisons of Hom complexes under fully faithful additive functors. The module docstring announces preservation of finite injective dimension by extension of scalars to `A[X]`; no such statement is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/DualizingComplexes/PolynomialBaseChange/FiniteInjectiveDimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 15 declarations of the source file 13 are kept. The 2 left out are not needed by the results for which the extract is made: `Dualizing.finiteInjectiveDimension_polynomialExtension`, `Dualizing.isIso_homComplexMap`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
