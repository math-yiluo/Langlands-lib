# Multiplication and unit on sectionwise symmetric powers

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorAlgebraBundle`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a module M over a commutative ring R, `SymPow.one_mem_symmetricPower` places the algebra unit in `Sym⁰_R(M)`, using the description of degree zero as the scalar submodule. The lemma `SymPow.mul_mem_symmetricPower` places a product of homogeneous elements of degrees i and j in degree i + j, by the product inclusion for the degree submodules.

For a presheaf F of modules over a commutative ring presheaf O, `PresheafOfModules.symPowMulSections` restricts multiplication in `Sym_{O(U)}(F(U))` to these degree submodules at each object `U`, as a map `Symⁱ × Symʲ → Symⁱ⁺ʲ`; `F` has module universe `max w a`, with `w` the ring universe. It is additive in both arguments, and `symPowMulSections_coe` identifies the result with the product in the ambient algebra after forgetting membership in the degree submodule. `symPowOneSection` is the algebra unit, as an element of `(symPow 0 F).obj X` over each object `X`.

The module docstring also announces the identification of the graded pieces of the tensor algebra with tensor powers, the multiplication isomorphisms between them and the low-degree identifications, their sectionwise versions, the sectionwise symmetric algebra as a graded algebra with its degree-one generator, and its sheafification with pairwise commuting generator and no pieces in negative degree; none of these is in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorAlgebraBundle.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 53 declarations of the source file 5 are kept. The 48 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
