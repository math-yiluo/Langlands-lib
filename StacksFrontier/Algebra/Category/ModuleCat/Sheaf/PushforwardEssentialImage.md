# Kernel annihilation under restriction of scalars

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.PushforwardEssentialImage`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let α : R → R′ be a map of sheaves of rings on a site. For an R′-module sheaf M, a local section a of R in the kernel of α acts by zero on the scalar restriction of M (`Stacks.Sheaves.PushforwardEssentialImage.smul_restrictScalars_eq_zero`), since its action is multiplication by α(a). Annihilation over a fixed object is invariant under module-sheaf isomorphism (`smul_eq_zero_of_iso`), by applying the inverse isomorphism to the section.

It follows that the sectionwise kernel annihilates any R-module sheaf in the essential image of Φ followed by restriction of scalars along α (`smul_eq_zero_of_essImage_restrictScalars`), for any functor Φ into R′-module sheaves. No surjectivity of α or commutativity of the rings is assumed. This is the algebraic implication used in [Stacks Project, Tag 08M3](https://stacks.math.columbia.edu/tag/08M3); the module docstring also describes closed-immersion results not proved here.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PushforwardEssentialImage.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 3 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.Sheaves.PushforwardEssentialImage.closedComplement_moduleSheaf`, `Stacks.Sheaves.PushforwardEssentialImage.moduleSheaf_mem_essImage_pushforward`, `Stacks.Sheaves.PushforwardEssentialImage.one_eq_zero_of_closedComplement_ringSheaf`, `Stacks.Sheaves.PushforwardEssentialImage.pushforwardModules`, `Stacks.Sheaves.PushforwardEssentialImage.smul_eq_zero_of_essImage_pushforwardModules`, `Stacks.Sheaves.PushforwardEssentialImage.subsingleton_hom_of_closedComplement`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The one reference to EGA or SGA that the source writes as an attribute of that library belongs to a declaration left out.
