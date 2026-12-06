# Transport of Proj charts along module isomorphisms

Module `StacksFrontier.AlgebraicGeometry.Constructions.RelativeProjMorphismIsoTransport`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

An isomorphism `L ≅ L′` of invertible modules transports graded sections without changing their ratios on an open where the denominator and its image are nonvanishing (`homogeneousRatios_congrModule`). For a homogeneous denominator of positive degree the local Proj maps therefore agree (`chartToProj_congrModule`), and `homOfLE_glued_congrModule` gives equality after identifying the covering opens. Its proof uses `homOfLE_glued_of_le`: the glued map restricts to the chart of `f` on any open inside `U(ψ)` on which `ψ(f)` does not vanish. The same result for charts of relative Proj is `homOfLE_relativeChart_congrModule`.

For affine base opens `Z ⊆ V`, a map `j : T′ → T` and a specified `M ≃ j^*L`, `resLE_relativeChart_of_iso` compares the relative chart over Z with the restriction of the chart over V. It assumes that in each degree, after transporting along the isomorphism, the sections over Z indexed by restrictions of elements over V equal the pulled-back sections. The comparison holds on the covering open from those restricted elements, by transporting to the case of literal pullback. Under the same kind of hypothesis for a graded ring map `φ`, `coveringOpen_comap_le_preimage_of_iso` gives `U(χ ∘ φ) ≤ j⁻¹U(ψ)`, since the transport does not move `U(χ ∘ φ)` (`coveringOpen_comap_congrModule`).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Constructions/RelativeProjMorphismIsoTransport.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
