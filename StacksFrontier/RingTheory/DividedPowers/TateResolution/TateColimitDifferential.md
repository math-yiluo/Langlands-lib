# The differential on the Tate colimit

Module `StacksFrontier.RingTheory.DividedPowers.TateResolution.TateColimitDifferential`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

## Main results

- `exists_chainColimitDifferential`: for an ℕ-indexed chain of graded divided power algebras `B n` with injective steps, and `R`-linear maps `d n` making each `B n` a differential graded algebra compatible with its divided powers and commuting with the steps, there is an `R`-linear `D` on `chainColimit B step` restricting to each `d n`, making the colimit a differential graded algebra compatible with its divided powers.
- `chainColimit_exists_stage_pair_mem_grade`: two homogeneous elements of the colimit come from homogeneous elements of the same degrees of a common stage.
- For Tate's tower with initial datum `A₀`: `exists_tateColimitDifferential` applies the above, `tateColimitDifferential` is the chosen differential, `tateColimitDifferential_inclusion` its restriction to each stage, and `tateColimitDga` and `tateColimitCompatible` its axioms.
- `tateColimitDifferential_variable`: the differential of a variable of degree `n + 1` is the image of the cycle of degree `n` it was adjoined for.
- `exists_tateColimitDifferential_boundary_of_cycle`: every homogeneous cycle of degree `n + 1` is the differential of a homogeneous element of degree `n + 2`; `exists_tateColimitDifferential_boundary_of_base`: each cycle prescribed at the base is the differential of an element of degree 1.

The operator is glued as an additive map by the colimit property of additive maps and made linear by `gradedDerivationToLinearMap`. Each axiom is checked on stage representatives, with two homogeneous elements moved to a common stage for the Leibniz rule; injectivity of the steps is used only for the divided power rule, to see that a representative of a positive even element is positive even. The two boundary statements apply the acyclicity results of `TateTower` to this differential. References: Tags 09PN and 09PK.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/DividedPowers/TateResolution/TateColimitDifferential.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
