# The dual of a locally finite free summand is a left dual

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.LeftDualLocalDualBasis`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let 𝒪 be a presheaf of commutative rings on (C,J) whose underlying ring presheaf is a sheaf. Assume weak sheafification of abelian groups and that its inverted maps are precisely the locally bijective maps. The ring and module universe is `max u v`, with u the object universe and v the morphism universe of C. The tensor is that of `Strict.monoidalCategory`.

`Stacks.SheafOfModules.tensorPt` sends a pure tensor of presheaf sections to the tensor product sheaf. Its section formulas describe whiskering, scalar multiplication, finite sums, associators and unitors. On such tensors `evaluation_tensorPt` evaluates a functional on a vector. Where a finite dual basis (eᵢ, λᵢ) is given, `coevaluation_app_eq_sum` sends r to the sum of the tensors (r • eᵢ) ⊗ λᵢ.

The two snake identities follow on pure tensors from the two dual-basis expansions. `hom_ext_of_coversTop_tensorPt` promotes these computations to equalities of morphisms: the sheafification adjunction reduces to the presheaf tensor, and the target sheaf condition extends agreement from objects mapping to the covering family. The resulting identities are `coevaluation_evaluation_dualSheaf` and `evaluation_coevaluation_dualSheaf`.

`exactPairingDualSheaf` packages the pairing of F with F^∨ = SheafHom(F,𝒪), using the coevaluation built from finite dual bases over the members of a family covering the final object (`J.CoversTop`). `exactPairingDualSheafOfRetract` obtains the bases from retracts of finite free sheaves on the slices over the covering objects. This formulation also requires decidable equality on the finite index types and the corresponding sheafification assumptions on each slice. The module docstring also lists a `HasRightDual` form of the result; it is not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0FNV](https://stacks.math.columbia.edu/tag/0FNV) | `exactPairingDualSheafOfRetract` | the LEFT-DUAL assertion itself: the canonical coevaluation `𝒪 ⟶ ℱ ⊗ ℱ^∨` and evaluation `ℱ^∨ ⊗ ℱ ⟶ 𝒪` satisfy the two snake identities, so `ℱ^∨` is a left dual of `ℱ` in the monoidal category of Tag 01CA, for `ℱ` locally a retract of a finite free sheaf of modules. This is the clause none of `dual_sheaf`, `evaluation`, `coevaluation` or the rank-one isomorphism `ℱ ⊗ ℱ^∨ ≅ 𝓗om(ℱ,ℱ)` asserts: those construct the four objects and compute them on sections, this one is the duality |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/LeftDualLocalDualBasis.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 29 declarations of the source file 26 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.hasRightDualOfLocalDualBasis`, `Stacks.SheafOfModules.hom_ext_toSheafify`, `Stacks.SheafOfModules.toTensorSheafSection_tmul`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
