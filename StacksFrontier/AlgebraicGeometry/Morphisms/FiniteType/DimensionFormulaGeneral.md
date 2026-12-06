# An affine criterion for a local dimension bound

Module `StacksFrontier.AlgebraicGeometry.Morphisms.FiniteType.DimensionFormulaGeneral`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : X ⟶ S` be locally of finite type, `S` locally Noetherian, `x` a point of `X`, and `E : ℕ∞` a bound for `trdeg_{κ(f ξ)} κ(ξ)` (through `Cardinal.toENat`) at every generic point `ξ` of `X` that specializes to `x`. `ringKrullDim_stalk_add_trdeg_le_of_forall_genericPoints` proves

dim 𝒪_{X,x} + trdeg_{κ(f x)} κ(x) ≤ dim 𝒪_{S,f x} + E.

The proof reads both sides on affine charts `x ∈ V ≤ f ⁻¹ U` and applies the commutative-algebra inequality `height_add_trdeg_residue_le_of_forall_minimalPrimes`. `underResidueTrdeg_le_of_mem_minimalPrimes` bounds each minimal-prime term of the chart ring below the prime of `x` by `E`, since such a prime gives a generic point specializing to `x` (`mem_genericPoints_fromSpec_of_mem_minimalPrimes`, `specializes_fromSpec_of_le_primeIdealOf`). `toNat_trdeg_residueField_eq_affine` identifies the residue-field transcendence degree of `f` at a point with that of the corresponding primes of the chart rings; `trdeg_residueField_lt_aleph0` shows it is finite, the residue-field extension being essentially of finite type. The bound `E` is an input, not necessarily a chosen maximum.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 5.5.8 | `ringKrullDim_stalk_add_trdeg_le_of_forall_genericPoints` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/FiniteType/DimensionFormulaGeneral.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
