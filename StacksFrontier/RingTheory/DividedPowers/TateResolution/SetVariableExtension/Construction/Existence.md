# Adjoining variables of prescribed positive degrees

Module `StacksFrontier.RingTheory.DividedPowers.TateResolution.SetVariableExtension.Construction.Existence`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a strictly graded-commutative ℕ-graded `R`-algebra with divided powers `γ` on its positive even part, `J` any type and `deg : J → ℕ` with `deg j > 0` for all `j`.

`exists_setVariableDividedPowerExtension` gives a strictly graded-commutative graded `R`-algebra `C` in universe `max u v w` with divided powers `δ`, an injective `R`-algebra map `ι : A →ₐ[R] C` preserving degrees and divided powers, and elements `T j` of degree `deg j`, such that:

- every element of `C` lies in some `finiteVariableStage δ ι T S` with `S` finite;
- for `j ∉ S`, the stage for `S` carries an `R`-algebra structure whose structure map is that of `C`, a strictly graded-commutative grading and divided powers agreeing with `δ`, and a ring equivalence from the odd square-zero extension (if `deg j` is odd) or the even divided power extension (if `deg j` is even) of that stage onto the stage for `insert j S`; it fixes the smaller stage, sends the new variable to `T j`, matches degrees with those of `C` and respects divided powers;
- for any strictly graded-commutative graded `R`-algebra `D` with divided powers `ε`, in any universe, an `R`-algebra map `f : A → D` preserving degrees and divided powers and elements `t j ∈ D` of degree `deg j` extend to a unique `R`-algebra map `g : C → D` with `g ∘ ι = f`, `g (T j) = t j`, preserving degrees and divided powers.

So odd variables are exterior and even ones have divided powers. The proof takes the direct limit `setVariableAlgebra` of the finite-variable algebras, moves it to the required universe through a `ULift` ring equivalence along which the grading and divided powers are transported, and identifies each successor stage with the one-variable extension of its predecessor by maps built from the one-variable and finite-stage mapping properties that are mutually inverse. A constant `deg` gives the fixed-degree form of Stacks Project Tag 0F4I.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0F4I](https://stacks.math.columbia.edu/tag/0F4I) | `exists_setVariableDividedPowerExtension` | set-indexed construction |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/DividedPowers/TateResolution/SetVariableExtension/Construction/Existence.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
