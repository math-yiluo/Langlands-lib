# Descending principal charts and computing their images

Module `StacksFrontier.AlgebraicGeometry.LimitApproxClose.StepInputs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let D be a cofiltered diagram of quasi-compact quasi-separated schemes with affine transitions and c a limiting cone over it. For an open immersion from the vertex into an affine scheme Y and a finite family g l ∈ Γ(Y, ⊤) whose standard opens lie in its image and cover it, `exists_stage_affine_basicOpen_cover_of_opensRange` gives one stage j and sections f l of D j whose pullbacks to the vertex are the pullbacks of the g l, and whose standard opens are affine and cover D j. The proof pulls the g l back to the vertex, which is quasi-affine, and descends that affine standard cover to a stage.

`opensRange_comp_congr` says that two open immersions with the same image keep equal images after composition with a further morphism b, assuming only that the two composites are open immersions. `opensRange_toSpecΓ_comp_SpecMap_snd` treats a quasi-affine stage D j of a diagram with a cocone of sections τ to a ring R, a ring map s : B → R, and sections f l of D j with τ(f l) = s(g l) whose standard opens are affine and cover D j. If each localized map B[1/g l] → R[1/s(g l)] is bijective, the image of D j → Spec Γ(D j) → Spec(B ×_R Γ(D j)) is the union of the standard opens of the pairs (g l, f l). It identifies the image of the first map with the union of the D(f l) and applies the fibre-product image formula.

`locallyOfFiniteType_terminal_from_spec_of_finiteType` gives local finite type over the terminal scheme for the spectrum of a finite-type ℤ-algebra, by factoring through the spectrum of a universe lift of ℤ. Index categories and schemes share one universe.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitApproxClose/StepInputs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
