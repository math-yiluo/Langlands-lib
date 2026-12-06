# Pullback of sections on a chart of Proj

Module `StacksFrontier.AlgebraicGeometry.ProjGlobalSectionsAppTop.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be a ring with an ℕ-grading 𝒜, X a scheme, and `f : A →+* Γ(X, ⊤)` a ring map. For t ∈ 𝒜 d with d > 0, the source chart is the nonvanishing locus `X_{f t}` of f t, and the target is D₊(t). `resLift` extends restriction to the nonvanishing locus `X_r` of a global section r across localization at r, which is a unit there. `projAwayHom` maps the degree-zero localization `(A_t)₀` to `Γ(X, X_{f t})`. By `projAwayHom_apply_mk`, it sends p / tᵏ, with p ∈ 𝒜 (k • d), to `(f p)|_{X_{f t}} · ((f t)|_{X_{f t}})⁻ᵏ`; `projAwayHom_apply_mk_of_mul_eq_one` accepts any inverse of `(f t)|_{X_{f t}}`. `away_ringHom_ext` tests equality of ring maps out of `(A_t)₀` on these fractions.

`toBasicOpenOfGlobalSections_appTop` computes the pullback of sections of the chart morphism by this ring map, using the canonical map from the source open to the spectrum of its sections and the identification of the target chart with the spectrum of the degree-zero localization; sections of open subschemes are read through `Scheme.Opens.topIso`. Since the target chart is affine (`ext_of_appTop_basicOpen`), `eq_toBasicOpenOfGlobalSections` then characterizes the morphism by this pullback. If the image of the irrelevant ideal generates the unit ideal, `ι_comp_fromOfGlobalSections` identifies the chart map with the restriction of the glued morphism. The module docstring also lists additivity and multiplication identities for these fractions, which are not in the file.

## References

Stacks Project, Tag 01NE.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ProjGlobalSectionsAppTop/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 29 declarations of the source file 24 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.ProjGlobalSectionsAppTop.away_mk_add`, `Stacks.ProjGlobalSectionsAppTop.away_mk_mul`, `Stacks.ProjGlobalSectionsAppTop.away_mk_neg`, `Stacks.ProjGlobalSectionsAppTop.away_mk_zero`, `Stacks.ProjGlobalSectionsAppTop.away_mk_zero_eq_mk_one`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
