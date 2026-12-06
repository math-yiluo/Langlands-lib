# Finite type for right graded modules on a site

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.GradedFiniteType`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a sheaf of ℤ-graded algebras over a sheaf of rings `R` on a site, and let `M` be a right graded `A`-module. In `SheafOfModules.GradedModule`, `smulSection` multiplies a section in degree `d` by an algebra section in degree `k−d`, giving degree `k`, compatibly with restriction.

For homogeneous sections `sᵢ` of degrees `dᵢ` over `U`, `combinationSieve` records arrows to `V` over `U` on which a given degree-`k` section is a finite sum of restrictions of `sᵢ` multiplied on the right by sections of `A^{k−dᵢ}`. The predicate `Generates` requires this sieve to cover for every such section; `generates_iff_combinationSieve_mem` restates this as the existence, for every such section, of a covering sieve on which it is such a combination. The class `IsFiniteType` requires a family of objects covering the site (`J.CoversTop`), indexed in the universe of objects, with finitely many homogeneous generators on each member.

The theorem `generates_of_degreeZero` applies if finitely many sections in degree zero generate `M⁰` over `U` as a sheaf of `R`-modules (`GeneratesDegreeZeroPiece`) and every homogeneous section of `M` is locally a finite sum of degree-zero factors times algebra sections. The same degree-zero sections then generate `M` over `U`. The proof takes a cover with such product expressions, refines to express the degree-zero factors in the given generators, and combines the expressions using bilinearity. Generation is local on objects over `U`, not surjectivity on sections over `U` itself. The module docstring also lists the stability of generation under restriction to an object over `U`; that is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedFiniteType.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 18 are kept. The 3 left out are not needed by the results for which the extract is made: `SheafOfModules.GradedModule.Generates.restrict`, `SheafOfModules.GradedModule.smulSectionFlip_apply`, `SheafOfModules.GradedModule.smulSection_zero_left`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
