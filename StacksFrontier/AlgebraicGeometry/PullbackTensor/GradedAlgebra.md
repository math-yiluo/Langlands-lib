# Pullback of a graded algebra on a ringed space

Module `StacksFrontier.AlgebraicGeometry.PullbackTensor.GradedAlgebra`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism `f : X ⟶ Y` of ringed spaces and an integer-graded sheaf algebra A on Y, `pullbackGradedAlgebra` has homogeneous pieces f⁎Aₙ and multiplication induced by the pullback of the bilinear maps. The degree-zero unit is the pulled-back global unit. The lemmas `pullbackGradedAlgebra_mul_pullbackUnit` and `pullbackGradedAlgebra_one_eval` compute these operations on the images of sections over an open of Y.

The construction `stalkBilin` evaluates a bilinear sheaf map on stalks through the tensor product over the local scalar ring; `stalkMul_grpGerm` computes it on two germs over the same open. At x ∈ X the stalk of f⁎M is a scalar extension of M at f(x). Thus `pullbackStalk_linearMap_ext` checks equality of linear maps on germs of pulled-back sections from neighbourhoods of f(x). These generate over the stalk ring of X but need not exhaust the stalk. Applying this in each argument reduces associativity and the unit laws to those of A on a common neighborhood of f(x). Equality of germs gives equality of sections, using the degree identifications for addition of indices. The file does not prove commutativity of the pulled-back multiplication, although a section comment in it describes that argument.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PullbackTensor/GradedAlgebra.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 46 declarations of the source file 40 are kept. The 6 left out are not needed by the results for which the extract is made: `Stacks.RingedSpace.comm_stalk`, `Stacks.RingedSpace.comm_stalk_common`, `Stacks.RingedSpace.comm_stalk_gen`, `Stacks.RingedSpace.comm_stalk_y`, `Stacks.RingedSpace.pullbackGradedAlgebra_mul_comm`, `Stacks.RingedSpace.pullbackMul_mul_comm`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
