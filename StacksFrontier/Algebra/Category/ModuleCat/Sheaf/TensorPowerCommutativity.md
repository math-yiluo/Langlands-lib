# Commutativity of integer tensor powers

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.TensorPowerCommutativity`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

When right tensoring by L is an equivalence, `mulSwap` exchanges Lⁿ ⊗ Lᵐ with Lᵐ ⊗ Lⁿ by identifying both with the power of degree n + m. In a braided category with symmetric braiding and trivial self-braiding in degree one, `braiding_eq_mulSwap` identifies this map with the braiding for all integers n and m. The hexagon for `mulSwap_hexagon` follows from associativity; comparing hexagons propagates equality from degrees zero and one by addition, and cancellation using the tensor equivalence handles negative degrees. Thus `mul_comm` identifies multiplication after swapping factors with the original multiplication.

The structure `PowCoherence` packages, for the powers `powOf F n` of an autoequivalence F, multiplication isomorphisms satisfying both unit laws, the degree-(n, 1) normalization through a given identification τ of right tensoring by the first power with F, associativity and commutativity. `nonempty_powCoherence` shows that it is inhabited when F equals right tensoring by L and τ agrees with `powOneIso`, under the same two braiding hypotheses; the multiplication is the canonical one.

For sheaves of modules over a commutative ring sheaf, with weak sheafification of abelian groups and locally bijective weak equivalences, `braiding_symmetry` shows that the braiding of the tensor product sheaf is a symmetry, and `braiding_pow_one_self_eq_id` shows that the self-braiding of the first power of an invertible L is the identity, by the imported `Stacks.SheafOfModules.tensorSheafBraiding_self_eq_refl`. The structure `TensorPowerCoherence` bundles invertibility of every power `tensorPower O hO L n` with multiplication isomorphisms satisfying the unit, degree-(n, 1), successor-naturality, associativity and commutativity laws for the constraints of the tensor product sheaf. For invertible L whose native right tensor functor is an equivalence, `tensorPowerCoherence_exists` shows that such a structure exists, by applying `nonempty_powCoherence` and rewriting with `tensorSheafMapIso_refl_left`, `tensorSheafMapIso_refl_right`, `tensorPowerOneIso_eq_powOneIso` and `powReindexOf_eq_tensorPowerReindex`.

The module docstring also announces a separate commutativity lemma for the tensor product sheaf; the file has it only as the field `mul_comm` of `TensorPowerCoherence`.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01CU](https://stacks.math.columbia.edu/tag/01CU) | `tensorPowerCoherence_exists` | canonical multiplication and coherence |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 5.4.4 | `tensorPowerCoherence_exists` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/TensorPowerCommutativity.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 50 declarations of the source file 49 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.TensorPower.mulIso_comm`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
