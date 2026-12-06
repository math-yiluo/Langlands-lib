# Ratios of sections commute with pullback

Module `StacksFrontier.AlgebraicGeometry.SectionDivision.Pullback`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `φ : X ⟶ Y` be a morphism of schemes, `L` an invertible sheaf of modules on `Y` and `s`, `t` global sections of `L`. The pullback `φ^*L` is invertible and the preimage of the nonvanishing locus `Y_s` is the nonvanishing locus of `φ^*s` (both imported), so the ratio `(φ^*t)/(φ^*s)` is defined there.

- `divBySection_modulePullbackSection_preimage`: on `φ⁻¹(Y_s)`, `(φ^*t)/(φ^*s) = φ^♯(t/s)`, with `φ^♯` written as `φ.app`.
- `divBySection_modulePullbackSection`: the same over any open `V ≤ φ⁻¹(Y_s)`, with the right side written as `φ.appLE`.
- `modulePullbackSection_eval_preimage`: for a morphism of locally ringed spaces `f`, the pullback of a global section, evaluated over `f⁻¹U`, is the image of its restriction to `U` under the unit of `f^* ⊣ f_*`.

The first is proved by uniqueness of division: applying the unit, which is semilinear over `φ^♯`, to `(t/s) · s = t` and rewriting with `modulePullbackSection_eval_preimage` shows that `φ^♯(t/s)` has the defining property of the ratio. The second follows from the first and compatibility of division with restriction.

The module docstring also announces a bridge lemma between two spellings of the structure map and a third form of the ratio statement, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionDivision/Pullback.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.RingedSpace.sharp_eq_app`, `Stacks.SheafOfModules.divBySection_modulePullbackSection_map`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
