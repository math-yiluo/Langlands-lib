# The absolute DG tensor product as an extension-of-scalars complex

Module `StacksFrontier.Algebra.DifferentialGraded.Module.AbsoluteTensorModuleExtTotal`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let f : R → A be a homomorphism of commutative rings, L a right DG module over a DG R-algebra, and N a right DG module over the DG algebra obtained by placing A in degree zero, with R-algebra structure from f. The module N itself can have components in arbitrary degrees. The complexes in the comparison are complexes of A-modules; all carriers use one universe.

## Main definitions and results

- `DifferentialGraded.absExtTotalIso` identifies the total tensor complex of the scalar extension of L's underlying cochain complex with N's A-linear cochain complex, and the A-linear cochain complex of the absolute tensor product L ⊗_R N. `absExtTensorRightIso` states the same isomorphism with the source written as the output of `extendScalarsLarge f ⋙ tensorRightLarge (degreeZeroComplex N)`.
- In total degree n, the comparison uses the decomposition indexed by p+q=n (`DifferentialGradedModule.absModComponentAEquiv`) and the A-linear base-change isomorphism (A ⊗_R Lᵖ) ⊗_A N^q ≅ Lᵖ ⊗_R N^q (`DifferentialGradedModule.absModSummandBaseChange`). `absExtForward` assembles the summand maps `absExtSummand`; `absExtBackward` first decomposes the degree-n piece and then applies the inverse base-change comparisons. The two compositions are identities (`absExtForward_backward`, `absExtBackward_forward`), by the formulas on summands and direct-sum extensionality.
- `absExtSummand_d` identifies the two components of the total differential on a summand: the base-changed differential of L tensored with the identity, and the differential of N tensored with the identity on the first factor and multiplied by (−1)ᵖ. Consequently `absExtForward_comm` proves the forward map commutes with the differentials, once `curriedTensor_extendScalarsLarge_d` and `curriedTensor_degreeZeroComplex_d` have identified the total complex's two legs with these maps; the degreewise isomorphisms then assemble to an isomorphism of complexes.

## Watch for

This is an isomorphism of ordinary cochain complexes. It supplies a comparison for the derived change-of-rings API of Stacks Tag 06Y6, not a derived-functor or quasi-isomorphism preservation theorem. The total complex uses the lifted monoidal structure on A-modules. The module docstring also cites a lemma relating `f.toAlgebra` to an ambient `Algebra R A` instance and an `R`-linear analogue (`DifferentialGraded.absModTotalIso`, `absModTotalForward_comm`), and the file's comments two further lemmas on the bifunctor's actions; none of them is in this file or its imports.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/AbsoluteTensorModuleExtTotal.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 20 are kept. The 3 left out are not needed by the results for which the extract is made: `DifferentialGraded.curriedTensor_map_app`, `DifferentialGraded.curriedTensor_obj_map`, `DifferentialGraded.degreeZeroComplex_d`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
