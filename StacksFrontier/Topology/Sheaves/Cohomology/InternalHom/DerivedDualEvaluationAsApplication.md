# The application morphism into the structure sheaf is the evaluation of the dual

Module `StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.DerivedDualEvaluationAsApplication`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space with a sheaf of commutative rings 𝒪_X (`Rc`), with sheafification of abelian sheaves on its opens, `WEqualsLocallyBijective`, and an additive tensor product of 𝒪_X-modules whose total tensor complexes exist. For L in D(𝒪_X), `derivedSheafHomCounit_structureSheaf_eq_derivedDualEvaluation` proves that the application morphism RSheafHom(L, 𝒪_X) ⊗^L L → 𝒪_X of Tag 08J8 (`derivedSheafHomCounit Rc L` at the derived structure sheaf) equals the evaluation L^∨ ⊗^L L → 𝒪_X of Tag 0FPU (`RingedSite.derivedDualEvaluation` on the site of opens). Both are the bijection of Tag 08DI applied to the identity of RSheafHom(L, 𝒪_X) = L^∨, and the proof rewrites each side to that form.

The two sides are stated over two spellings of the same sheaf of rings; the file makes `TopCat.Sheaf`, `sheafCompose` and `Tensor.ringSheaf` locally `implicit_reducible` so that the rewriting applies. The module docstring also announces a second result, on the canonical map of Tag 08I1 followed by the application morphism, which the file does not contain.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedDualEvaluationAsApplication.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 2 declarations of the source file 1 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.derivedTensorDualToSheafHom_whiskerRight_comp_derivedSheafHomCounit_of_doubleContraction`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
