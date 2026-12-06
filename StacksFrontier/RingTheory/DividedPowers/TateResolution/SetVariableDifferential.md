# Extending a differential to a family of variables

Module `StacksFrontier.RingTheory.DividedPowers.TateResolution.SetVariableDifferential`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `C` be presented over `A` by `hC : IsSetVariableExtension Aᵢ γ Cᵢ δ ι T d hd`, with variables `T j` of one positive degree `d`, and let `dA` make `A` a differential graded algebra compatible with `γ`.

- `existsUnique_differential_setVariableExtension`: given cycles `ev j` of degree `d - 1` in `A` (`dA (ev j) = 0`), there is a unique `R`-linear `D` on `C` making it a differential graded algebra compatible with `δ`, with `D (ι a) = ι (dA a)` and `D (T j) = ι (ev j)`.
- `IsSetVariableExtension.differential_sq_eq_zero`: under these hypotheses, every graded derivation of `C` compatible with `δ` and with these values satisfies `D (D x) = 0`.
- `comp_self_mul_of_mem_grade`: for a graded derivation `D` and homogeneous `x`, `y`, `D (D (x * y)) = D (D x) * y + x * D (D y)`; the signed cross terms cancel.

The derivation and its uniqueness come from `existsUnique_gradedDerivation_setVariableExtension`; what remains is `D ∘ D = 0`. The elements all of whose homogeneous components are killed by `D ∘ D` form a subring, by the unsigned Leibniz rule above, and the generators of each finite stage lie in it: on coefficients because `dA ∘ dA = 0`, on variables by the cycle condition, and on a divided power `γₙ(T j)` because `D (γₙ T) = D T · γₙ₋₁ T` leaves only a term with the square of the odd homogeneous element `ι (ev j)`, which vanishes. The grading is homological and nonnegative.

The module docstring also describes a route for variables of arbitrary prescribed degrees through the universal property, with odd-shift maps and sign lemmas; none of it is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [09PM](https://stacks.math.columbia.edu/tag/09PM) | `existsUnique_differential_setVariableExtension` | set of variables |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/DividedPowers/TateResolution/SetVariableDifferential.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 39 declarations of the source file 4 are kept. The 35 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 5 commands that are not declarations are left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
