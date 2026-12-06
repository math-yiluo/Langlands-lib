# The stalk of a tensor product of sheaves of modules

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorBifunctorStalk`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space with a sheaf of commutative rings 𝒪 and let F and G be sheaves of 𝒪-modules. The file identifies the stalk of the sheaf tensor product at x with the tensor product of Fₓ and Gₓ, as a linear equivalence over 𝒪ₓ.

`PresheafOfModules.ringedSpaceOfSheaf` packages X and 𝒪 as a ringed space (all declarations are in the namespace `PresheafOfModules`), and `tensorSheafVal` takes the presheaf underlying the tensor product given by the sheaf tensor bifunctor. For sections m and n on an open U containing x, `tensorSheafGerm` sends the pure tensor of sections into the sheafification and takes its germ. `tensorSheafStalkEquiv_tensorSheafGerm` states that `tensorSheafStalkEquiv` sends this to the tensor of the two germs.

The two spellings of the tensor product agree definitionally. `exists_tensorSheafStalkEquiv_of_moduleEq` transports the existing ringed-space comparison and its germ formula along equalities of the three stalk module structures. `exists_tensorSheafStalkEquiv` uses the equalities with Mathlib's stalk structures and supplies the equivalence and its formula together; `tensorSheafStalkEquiv` is chosen from this existence statement, so it is known only through its formula on germs. The space, ring and module sections are all in the same universe. This is the comparison of Tag 01CB for the sheaf tensor bifunctor. The module docstring also lists a restatement of `tensorSheafGerm` that is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorBifunctorStalk.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 7 are kept. The 1 left out are not needed by the results for which the extract is made: `PresheafOfModules.tensorSheafGerm_eq`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
