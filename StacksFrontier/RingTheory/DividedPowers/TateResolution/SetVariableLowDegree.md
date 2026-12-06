# Stabilization in degrees below the new variables

Module `StacksFrontier.RingTheory.DividedPowers.TateResolution.SetVariableLowDegree`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

- `IsSetVariableExtension.exists_coefficient_of_mem_grade_lt`: if `C` is a set-variable extension of `A` by variables of degree `d`, every element of `C` homogeneous of degree `m < d` is `ι a` for some `a` of degree `m` in `A`.
- For an ℕ-indexed chain of graded divided power algebras `B n` whose step `n` is such an extension by variables of degree `n + 1`: `exists_step_eq_of_mem_grade` gives the case of one step and `m ≤ n`; `exists_chainMap_eq_of_mem_grade`: every degree-`m` element of a stage `k ≥ m` comes from degree `m` of stage `m`; `exists_chainColimitInclusion_eq_of_mem_grade`: every degree-`m` element of the colimit `chainColimit B step` comes from degree `m` of stage `m`.

For the first statement, the elements all of whose homogeneous components below degree `d` lie in the image of `ι` form a subring, and the generators of each finite stage lie in it by a degree count: a variable has degree `d`, and its `n`-th divided power, for `n ≥ 1`, is zero or of degree at least `d`. Injectivity of `ι` and preservation of degrees give the degree of the preimage. The chain statements follow by induction along the steps, and for the colimit a homogeneous representative is first moved to a stage beyond `m`. References: Tags 0F4I and 09PN.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/DividedPowers/TateResolution/SetVariableLowDegree.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
