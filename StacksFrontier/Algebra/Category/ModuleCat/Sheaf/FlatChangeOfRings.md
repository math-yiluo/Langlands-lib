# Extension of scalars preserves flatness for module sheaves

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.FlatChangeOfRings`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : O₁ ⟶ O₂` be a morphism of sheaves of commutative rings on a site. In `Stacks.FlatChangeOfRings`, `presheafExtendScalars` forms the tensor product O₂(U) ⊗ G(U) over O₁(U) sectionwise, and `extendScalars` sheafifies the result. The adjunction `extendScalarsAdjunction` composes the sectionwise extension–restriction adjunction with sheafification and restricts to sheaves.

For a flat `O₁`-module sheaf `G`, `Stacks.FlatChangeOfRings.isFlat_extendScalars` proves that the extended sheaf is flat; flatness is the library's `Stacks.SheafOfModules.IsFlat`, exactness of − ⊗ G. On presheaves `baseChangeNatIso`, built from the sectionwise `tensorBaseChange` (Mathlib's `TensorProduct.AlgebraTensorModule.cancelBaseChange`), implements the tensor identity H ⊗ (O₂ ⊗ G) ≅ H ⊗ G, the tensor products on the left taken over O₂ and O₁ and the one on the right over O₁, using restriction of scalars on `H`. The isomorphism `tensorBaseChangeSheafIso` compares their underlying abelian sheaves. By `tensorRightExtendScalarsIso`, replacing the sectionwise extension by its sheafification does not change the sheafified tensor product. Thus finite-limit preservation follows from restriction of scalars and flatness of `G`, by reflection along the forgetful functor to abelian sheaves; tensoring already preserves finite colimits.

The site hypotheses are that forgetting commutativity gives sheaves of rings, and that abelian-group weak sheafification exists with locally bijective weak equivalences. The module and ring sections use the same universe. The ring map is not assumed flat.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05V4](https://stacks.math.columbia.edu/tag/05V4) | `isFlat_extendScalars` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/FlatChangeOfRings.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
