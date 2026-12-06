# Totalizing cochains and algebra actions on differential graded modules

Module `StacksFrontier.Algebra.DifferentialGraded.Endomorphism.BimoduleTotalization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a right differential graded module `M` over a differential graded algebra `C` over a commutative ring `R`, `DifferentialGradedModule.totalizeCochain` sends a cochain `f` of degree `n` to the linear endomorphism of `M` given on Mᵖ by the component Mᵖ → Mᵖ⁺ⁿ. It uses the direct-sum decomposition and the universal property of the direct sum. The formulas for additions, scalar multiples, identity and reversed composition follow by checking homogeneous elements. By `totalizeCochain_delta_apply`, the cochain differential becomes the graded commutator `d f − (−1)^n f d` on totalizations. The lemma `totalizeCochain_rightLinear` transfers right-linearity from the cochain to its assembled map.

For a left differential graded action on the complex underlying a right module, `DifferentialGraded.leftActionTotal` totalizes all the action cochains. It shifts degree by the degree of the algebra element, satisfies the graded Leibniz rule, and commutes with the right action under right-linearity. The multiplicativity and unit formulas give `leftActionAlgHom` into the endomorphism algebra.

The original right action gives `DifferentialGradedModule.rightActionAlgHom` into the opposite endomorphism algebra. The constructions `transportRightActionAlgHom` and `moduleOfAlgHom` respectively transport such a homomorphism along a linear equivalence and turn it into a right module. The map `liftTensorActionAlgHom` extends two algebra maps satisfying the Koszul commutation relation on homogeneous elements to the graded tensor product, with `liftedTensorAction_smul_tmul` giving the action on pure tensors.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/DifferentialGraded/Endomorphism/BimoduleTotalization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 32 declarations of the source file 31 are kept. The 1 left out are not needed by the results for which the extract is made: `DifferentialGraded.moduleOfAlgHom_smul`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
