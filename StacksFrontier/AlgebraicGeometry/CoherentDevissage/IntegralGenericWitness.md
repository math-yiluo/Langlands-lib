# Dévissage on an integral Noetherian scheme

Module `StacksFrontier.AlgebraicGeometry.CoherentDevissage.IntegralGenericWitness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`property_of_isCoherent_of_isIntegral`: let X be an integral Noetherian scheme and P a property of `𝒪_X`-modules such that

- in every short exact sequence of coherent modules, if two of the three terms have P then so does the third;
- P holds for every module (coherent or not) supported in a proper closed subset of X;
- P holds for `𝒪_X`.

Then P holds for every coherent `𝒪_X`-module.

Proof: apply the generic-stalk criterion (Tag 01YI) by giving one test module for each closed immersion `i : Z ⟶ X` with Z integral. Private lemmas:

- `maximalIdeal_stalk_eq_bot`: at the generic point of an integral scheme the local ring is a field, so its maximal ideal is zero; `isSimpleModule_self_of_maximalIdeal_eq_bot`: such a local ring is a simple module over itself.
- If i is onto X, the test module is `𝒪_X`: its support is all of X (`supp_unit_eq_univ`), and its generic stalk is killed by the maximal ideal (`stalkKilledByMaximalIdeal_unit`) and has length one (`length_stalk_unit_eq_one`).
- Otherwise the test module is `i_* 𝒪_Z`, supported on the range of i. At the image of the generic point of Z, the stalk map is surjective onto a field, so its kernel is the maximal ideal (`ker_stalkMap_eq_maximalIdeal`); hence the stalk is killed by the maximal ideal (`stalkKilledByMaximalIdeal_pushforward_unit`) and has length one (`length_stalk_pushforward_unit_eq_one`). P holds for it by the proper-support hypothesis.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 8.2.1 | `maximalIdeal_stalk_eq_bot` | partial |
| EGA | IV 3.2.1 | `length_stalk_unit_eq_one` | a) ⇒ c) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CoherentDevissage/IntegralGenericWitness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
