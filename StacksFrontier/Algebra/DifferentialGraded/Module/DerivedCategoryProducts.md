# The cycle-and-boundary criterion for quasi-isomorphisms

Module `StacksFrontier.Algebra.DifferentialGraded.Module.DerivedCategoryProducts`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a differential graded algebra A over a commutative ring R, with the ring, the algebra and the modules in one universe, `DifferentialGradedModule.isQuasiIsomorphism_of_quasiIso` shows that a homomorphism f : M ⟶ N of right differential graded A-modules whose underlying cochain map is a quasi-isomorphism satisfies the cycle-and-boundary criterion `IsQuasiIsomorphism`: in each degree, a cycle of M whose image is a boundary is a boundary, and every cycle of N is the image of a cycle of M modulo a boundary. This is the converse of `quasiIso_of_isQuasiIsomorphism`, proved elsewhere.

The proof works with short complexes of modules over a ring. The private `cycleClass` sends a cycle to its homology class through the description of homology as cycles modulo boundaries; it is natural, surjective, and vanishes exactly on the boundaries. The private `shortComplex_criteria_of_quasiIso` deduces both halves of the criterion for a quasi-isomorphism of short complexes, and it is applied in degrees n − 1, n, n + 1 of the underlying cochain complexes. `toCochainComplex_d_val` identifies the differential of the underlying cochain complex from degree n to m, where n + 1 = m, with the differential of the module.

The module docstring announces products in the homotopy and derived categories; none of them is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/DerivedCategoryProducts.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 28 declarations of the source file 8 are kept. The 20 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
