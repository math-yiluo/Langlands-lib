# The evaluation of the derived dual on a ringed space

Module `StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.DerivedDualPairing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space with a sheaf of commutative rings 𝒪_X (`Rc`), and K an object of D(𝒪_X), with dual K^∨ = RSheafHom(K, 𝒪_X) (`derivedDual`). The file defines one morphism, `derivedDualEvaluation Rc K : K^∨ ⊗^L K → 𝒪_X`, the evaluation ε of Tag 0FPU. Its type is written with the monoidal structure `derivedMonoidalStructure` on D(𝒪_X) of Tag 0FPT, whose tensor product is the derived tensor product and whose unit is 𝒪_X in degree zero; its value is the ringed-site evaluation `RingedSite.derivedDualEvaluation` on the site of opens, the morphism matched with the identity of K^∨ by the tensor–internal-Hom bijection of Tag 08DI.

No hypothesis is asked of K or of X: the additivity of the tensor product of 𝒪_X-modules and the existence of total tensor complexes are supplied by file-local instances, and the derived category is the one of the local instance `HasDerivedCategory.standard`. The module docstring also announces the comparison of K^∨ with a left dual of K and the identification of the monoidal unit, which the file does not contain.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedDualPairing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.derivedDualToLeftDual`, `Stacks.SheafOfModules.tensorUnit_derivedMonoidalStructure`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
