# Families of functors into discrete diagrams and exact products of modules

Module `StacksFrontier.Topology.Sheaves.Cohomology.CechOfPresheavesOfModules.TermFunctorExactness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a family of functors F_j : A ⥤ B indexed by a type J, `piDiscreteFunctor F` is the functor A ⥤ (Discrete J ⥤ B) that sends a to the discrete diagram j ↦ F_j(a); followed by the limit functor it gives the product ∏_j F_j. Assuming that B has products, `piDiscreteFunctorCompEval F j` identifies its evaluation at j with F_j, and the instances `piDiscreteFunctor_preservesFiniteLimits` and `piDiscreteFunctor_preservesFiniteColimits` show that it preserves finite limits (finite colimits) when every F_j does, since these are computed pointwise in the functor category. The simp lemmas `piDiscreteFunctor_obj`, `piDiscreteFunctor_map`, `piDiscreteFunctorCompEval_hom_app` and `piDiscreteFunctorCompEval_inv_app` unfold the definitions.

The instance `moduleCat_hasExactLimitsOfShape_discrete` is the axiom AB4* for modules: for a ring R and an index type J in `Type` (universe 0), products indexed by J are exact in `ModuleCat R`. The limit functor preserves epimorphisms because an element of a product lifts componentwise along surjections.

The declarations are in the root namespace. The module docstring describes the Čech cochain modules of a covering and their degreewise exactness (Tag 01EJ); the file contains neither.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/CechOfPresheavesOfModules/TermFunctorExactness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 35 declarations of the source file 9 are kept. The 26 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 4 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
