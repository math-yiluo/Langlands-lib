# Presheaves of homogeneous tensor-algebra pieces

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SectionwiseTensorAlgebra`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a module M over a commutative ring R, `TensorAlgebra.intPiece` is the ordinary degree-n submodule of `T_R(M)` when `n ≥ 0`, defined as the nth submodule power of the image of `TensorAlgebra.ι`. It is zero when `n < 0`. A semilinear map over `R → S` induces the map `TensorAlgebra.intPowMapₛₗ` on the piece of the same degree; the nonnegative case uses preservation of the powers of the degree-one submodule and the negative case uses vanishing.

For a presheaf of modules F over a commutative ring presheaf `𝒪`, `PresheafOfModules.tensorAlgebraPiece` takes the degree-n submodule of `T_(𝒪(U))(F(U))` at each U, with restrictions induced by the semilinear restrictions of F. The identity and composition laws follow from those of the semilinear maps on tensor algebras. Nothing is sheafified. The module docstring also announces the graded algebra structure, its degree-one generator and their properties; they are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SectionwiseTensorAlgebra.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 38 declarations of the source file 13 are kept. The 25 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
