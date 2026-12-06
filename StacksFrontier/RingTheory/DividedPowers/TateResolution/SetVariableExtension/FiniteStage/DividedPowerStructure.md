# Extending divided powers from finite stages

Module `StacksFrontier.RingTheory.DividedPowers.TateResolution.SetVariableExtension.FiniteStage.DividedPowerStructure`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

## Main results

- `existsUnique_dividedPowerStructure_of_finiteStages`: let strictly graded-commutative graded `R`-algebras `B S` with divided powers `γ S`, indexed by a nonempty directed order `I`, have transition maps preserving degrees and divided powers, and maps `ι S` to a strictly graded-commutative graded algebra `C`, compatible with the transitions and preserving degrees. Suppose that every homogeneous element of `C` is the image of a homogeneous element of the same degree of some stage (`hgrade_lift`), and that two stage elements with the same image agree at a common later stage (`heq`). Then `C` has exactly one divided power structure for which every `ι S` preserves divided powers. It is defined by lifting a positive even element to a stage (`exists_lift_positiveEvenPart`) and applying `γ S` there; independence of the choice and the axioms are checked in a common later stage.
- `finiteVariableStage_dpow_mem`: if `ι` preserves degrees, each `T j` is homogeneous of its own degree `deg j`, and divided powers of positive even elements of the image of `ι` stay in that image (`hcoeff`), then each finite-variable stage contains the divided powers of its positive even elements. The proof decomposes elements of the stage into homogeneous components, which stay in the stage, and uses the sum and product rules for divided powers, by induction in the generated subring.
- `positiveEven_homogeneous_eq_zero_or_grade`: a homogeneous element of degree `d` in the positive even part is zero or `d = 2(k + 1)`.
- `algHom_mem_positiveEvenPart`: a degree-preserving algebra map sends the positive even part into the positive even part; `exists_lift_positiveEvenPart`: under the lifting hypothesis above, every positive even element of `C` is the image of a positive even element of a stage.

## Watch for

The module docstring also lists uniqueness of divided powers given their values on the coefficients and the variables; it is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0F4I](https://stacks.math.columbia.edu/tag/0F4I) | `existsUnique_dividedPowerStructure_of_finiteStages` | finite-stage extension |
| [0F4I](https://stacks.math.columbia.edu/tag/0F4I) | `finiteVariableStage_dpow_mem` | finite stages preserve divided powers |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/DividedPowers/TateResolution/SetVariableExtension/FiniteStage/DividedPowerStructure.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 28 declarations of the source file 23 are kept. The 5 left out are not needed by the results for which the extract is made: `DividedPowers.TateResolution.dividedPowerStructure_unique_of_generators`, `DividedPowers.TateResolution.dividedPower_eq_finite_positive_sum`, `DividedPowers.TateResolution.dividedPower_eq_homogeneous_mul`, `DividedPowers.TateResolution.dividedPower_eq_on_finiteVariableStage`, `DividedPowers.TateResolution.dividedPower_eq_zero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
