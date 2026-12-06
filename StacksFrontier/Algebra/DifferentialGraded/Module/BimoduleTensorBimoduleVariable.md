# Functoriality of the ordinary DG tensor product in the bimodule variable

Module `StacksFrontier.Algebra.DifferentialGraded.Module.BimoduleTensorBimoduleVariable`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For DG algebras B and C over a commutative ring, view a right DG module Y over the graded tensor algebra Bᵒᵖ ⊗_R C as a DG (B,C)-bimodule. `DifferentialGraded.Bimodule.ofTensorHom` and `ofTensorGradedHom` transfer homomorphisms and graded homomorphisms respectively; in the latter case the map need not respect differentials. The former map is obtained from the fully faithful comparison, and the underlying maps are unchanged. The file checks identity and composition and transfers admissible short exact sequences, including their graded splittings (`ofTensorIsAdmissibleShortExact`). A homomorphism or isomorphism of the underlying right C-modules that commutes with the total left B-action is one of bimodules (`homOfLeftActionTotal`, `isoOfRightIso`).

For a fixed right DG B-module W, `tensorBimoduleFunctor` applies W ⊗_B − to these modules, with `tensorBimoduleFunctor_map_pure` sending x ⊗ y to x ⊗ g(y). The theorem `isAdmissibleShortExact_tensorBimoduleFunctor_map` proves preservation of short exact sequences split in the graded category, using the transferred splittings and preservation of bimodule admissible sequences. It does not assert preservation of arbitrary short exact sequences.

A map ρ : W ⟶ W′ induces `tensorBimoduleNatTrans`, with component obtained by tensoring ρ with the chosen bimodule. These are ordinary DG module functors, using one universe for the base, algebras and carriers. The module docstring also lists a functor to bimodules, its action on isomorphisms and a pure-tensor formula for the components of `tensorBimoduleNatTrans`; they are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Module/BimoduleTensorBimoduleVariable.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 16 are kept. The 5 left out are not needed by the results for which the extract is made: `DifferentialGraded.Bimodule.ofTensorFunctor`, `DifferentialGraded.Bimodule.ofTensorGradedHom_rightHom_toFun`, `DifferentialGraded.Bimodule.ofTensorHom_rightHom_toFun`, `DifferentialGraded.Bimodule.ofTensorModuleIso`, `DifferentialGraded.Bimodule.tensorBimoduleNatTrans_app_pure`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
