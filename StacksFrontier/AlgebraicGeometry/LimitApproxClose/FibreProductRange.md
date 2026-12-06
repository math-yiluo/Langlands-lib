# Principal-open images through a ring fibre product

Module `StacksFrontier.AlgebraicGeometry.LimitApproxClose.FibreProductRange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Consider a pullback square of commutative rings in one universe, with B′ in the corner, projections p : B′ → B and r : B′ → R′, and maps s : B → R and t : R′ → R. `apply_comm_of_isPullback` says s (p b) = t (r b). For b ∈ B′, `bijective_awayMap_of_isPullback` transfers bijectivity of the localized map B[1/p(b)] → R[1/s(p(b))] to that of B′[1/b] → R′[1/r(b)], since localizing the square at these elements gives again a pullback square.

If this bijectivity holds at p(q l) for each member of a finite family q : Fin n → B′, the union of the standard opens D(r(q l)) of Spec R′ maps by an open immersion to Spec B′ (a result of an imported file). `opensRange_iSup_basicOpen_comp_SpecMap_of_isPullback` identifies its image with the union of the D(q l) in Spec B′. The inverse images of standard opens give one inclusion; the isomorphism on each localized chart gives the other. `opensRange_iSup_basicOpen_comp_SpecMap_snd` specializes to the fibre product ring of s and t, with q l the pair (g l, f l) for s (g l) = t (f l); it takes the open-immersion property as an explicit hypothesis.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitApproxClose/FibreProductRange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
