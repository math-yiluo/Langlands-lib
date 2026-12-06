# Injective abelian sheaves are flasque and Čech-acyclic

Module `StacksFrontier.Topology.Sheaves.Cohomology.AbelianFilteredColimits.CechAcyclicityOfInjectives`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X : Type u be a topological space and F an injective object of the category of sheaves of abelian groups (`AddCommGrpCat.{u}`) on X, written `Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}`.

- `Stacks.Cohomology.AbelianVanishing.isFlasque_of_injective` is an instance: F is flasque (`TopCat.Sheaf.IsFlasque` on `TopCat.of X`). The restriction maps of an injective abelian sheaf are surjective by `Stacks.Cohomology.InjectiveRestriction.injective_abelian_restriction_surjective` (Tag 01EA), and a surjection of abelian groups is an epimorphism.
- `Stacks.Cohomology.AbelianVanishing.isZero_cechComplex_homology_of_injective`: for every family U : ι → Opens X with ι : Type u and every p > 0, the degree-p homology of Mathlib's Čech complex `cechComplexFunctor U` of F vanishes. This is the flasque case `Stacks.Cohomology.FlasqueCech.isZero_cechComplex_homology_of_isFlasque` (Tag 09SZ), applied with the union of the U i as the covered open.

The module docstring also announces that the Čech complex of a finite cover by quasi-compact opens commutes with filtered colimits of abelian sheaves and that higher Čech cohomology of a filtered colimit of injective abelian sheaves vanishes; the file holds neither, and its section on colimits is empty.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 V 4.6 | `isFlasque_of_injective` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/AbelianFilteredColimits/CechAcyclicityOfInjectives.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 2 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.AbelianVanishing.isZero_cechComplex_homology_colimit_of_injective`, `Stacks.Cohomology.AbelianVanishing.preservesColimitsOfShape_cechComplexFunctor_sheaf`, `Stacks.Cohomology.AbelianVanishing.preservesColimitsOfShape_piEval_sheaf`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
