# Tensor products of morphisms of sheaves of modules

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LeftDualSheaf`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let 𝒪 be a presheaf of commutative rings whose underlying ring presheaf is a sheaf. Assume weak sheafification for abelian groups and that its inverted maps are precisely the locally bijective maps. Rings and modules use the same universe.

The identification of a sheaf with its sheafification is natural, in both orientations (`sheafifyFunctor_map_comp_sheafifyValIso_hom`, `comp_sheafifyValIso_inv`), by naturality of the counit. In the monoidal structure `Stacks.SheafOfModules.monoidalCategory`, the tensor comparison P♯ ⊗ Q♯ ≅ (P ⊗ Q)♯ is natural in both variables (`sheafifyTensorIso_naturality`), by monoidality of the localization. If f and g correspond under given comparison isomorphisms to sheafifications of φ and ψ, `tensorHom_comp_tensorObjIso_hom` identifies f ⊗ g with the sheafification of φ ⊗ ψ. In particular, `tensorHom_comp_tensorObjIso` states naturality of the identification `tensorObjIso` of A ⊗ B with (A.val ⊗ B.val)♯: it carries f ⊗ g to the sheafification of f.val ⊗ g.val.

In the separately defined strict monoidal structure, `Stacks.SheafOfModules.Strict.tensorHom_eq_sheafifyMap` makes this an equality: f ⊗ g is the sheafification of the objectwise tensor of the underlying maps. Since the strict f ⊗ g is the other one conjugated by `tensorObjIso`, this follows from `tensorHom_comp_tensorObjIso`. The module docstring also announces that `PresheafOfModules.tensorObj` is Mathlib's monoidal product of presheaves of modules, and the existence of a monoidal structure with these tensor products; neither is in this file.

References: [Stacks Project, Tag 0FNV](https://stacks.math.columbia.edu/tag/0FNV), [Tag 01CA](https://stacks.math.columbia.edu/tag/01CA), [Tag 05NA](https://stacks.math.columbia.edu/tag/05NA).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/LeftDualSheaf.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 6 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.Strict.exists_monoidalCategory_tensorSheaf`, `Stacks.tensorObj_eq_monoidalTensorObj`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
