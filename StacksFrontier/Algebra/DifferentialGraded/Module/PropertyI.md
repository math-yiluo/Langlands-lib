# Property-(I) filtrations of differential graded modules

Module `StacksFrontier.Algebra.DifferentialGraded.Module.PropertyI`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a DG algebra A over a commutative ring R and a right DG A-module I, `DifferentialGradedModule.PropertyIFiltration` (property (I), Tag 09KQ) records a decreasing sequence of DG modules embedded into I, starting at all of I, with compatible transition inclusions that are admissible monomorphisms. Separatedness says that an element in the image of every stage is zero. Completeness is degreewise: a sequence of homogeneous representatives compatible modulo the stages has a homogeneous representative inducing all of them.

Each successive graded piece is specified by a surjection from its stage with kernel equal to the image of the next stage. Its target is `productDualShifts`, presented by taking the graded character dual of the direct sum of oppositely shifted copies of the left regular module. `DifferentialGraded.LeftModule.directSumShifts` constructs this sum and gives the formula for its homogeneous components. The left shifts use the unchanged component differentials, since the left Leibniz sign depends on the algebra element's degree rather than the module element's.

The notion is the library's own and slightly stronger than property (I) of Tag 09KQ: it asks that the inclusions F_{i+1} → F_i be admissible monomorphisms, where Tag 09KQ asks that I/F_{i+1} → I/F_i be admissible epimorphisms. The ring, the algebra, the modules and the index types live in one universe u. The module docstring also announces elementwise separation and lifting for the product of shifted duals; they are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/PropertyI.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 31 declarations of the source file 22 are kept. The 9 left out are not needed by the results for which the extract is made: `DifferentialGradedModule.PropertyIFiltration.bottom_bijective`, `DifferentialGradedModule.PropertyIFiltration.incl_injective`, `DifferentialGradedModule.PropertyIFiltration.quotientMap_eq_zero_iff`, `DifferentialGradedModule.addMonoidHom_directSum_eq_sum`, `DifferentialGradedModule.char_directSum_eq_sum`, `DifferentialGradedModule.productDualShiftsComp`, `DifferentialGradedModule.productDualShiftsComp_apply`, `DifferentialGradedModule.productDualShifts_lift`, `DifferentialGradedModule.productDualShifts_separated`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
