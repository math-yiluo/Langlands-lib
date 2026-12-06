# Twisting sheaves of a relative projective spectrum

Module `StacksFrontier.Topology.Sheaves.Modules.ModuleGlueing.RelativeProjTwistTransition`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let s be a relative Proj situation, with charts Proj(A_W) → `relativeProj s` over the affine opens W of the base, A_W the graded section ring over W. The file constructs the transition data for the twisting sheaves O(n) of the charts and so defines O_{Proj(s)}(n) with no hypothesis.

## Main definitions and results

- `twistPushforwardMap s n h`: for an inclusion h : W ≤ W', a morphism of sheaves of modules on `relativeProj s` from the pushforward of O(n) on the chart over W' to the pushforward of O(n) on the chart over W. It is the pushforward along the chart over W' of the adjoint transpose of the comparison θ : r^* O(n) → O(n) across the morphism of charts r : Proj(A_W) → Proj(A_W'), followed by identifications of pushforwards; `preimage_relativeProjChart_eq` (the part of the chart over W above V is the preimage under r of the part of the chart over W' above V) and `twistPushforwardMap_apply` describe it on sections.
- `bijective_twistPushforwardMap_app`: it is bijective on sections over every open V inside the chart over W.
- `twistPushforwardMap_comp_apply` and `twistPushforwardMap_naturality`: the map for W ≤ W'' is the composite of those for W' ≤ W'' and W ≤ W', and the maps commute with restriction. Functoriality is checked on module fibres, with `Stacks.ProjTwistComparison.fibreMap_comp_of_eq`: if a graded ring homomorphism χ equals ψ ∘ φ, its fibre comparison is the composite of those of φ and ψ.
- `twistTransEquiv`: the O(V)-linear inverse of that map on sections over V inside the chart over W.
- `directedTwistTransition s n`: these inverses as a `DirectedTwistTransition`; `twistTransition s n`: the pairwise `TwistTransition` obtained from it by descent along the locally directed cover by charts.
- `twistSheaf s n`: O_{Proj(s)}(n), the twisting sheaves of the charts glued along `twistTransition s n`, and `twistSheafChartIso`: its restriction along the chart over W is isomorphic to O(n) on Proj(A_W).
- `twistPushforwardMap_twistSectionsIso`: for W ≤ W' and V inside the chart over W, reading a section of O_{Proj(s)}(n) over V on the chart over W' and applying `twistPushforwardMap` gives its reading on the chart over W.

## Watch for

The bijectivity on sections, and the comparison θ itself, come from imported files on twisting sheaves of projective spectra. The definitions carry no Stacks tag attribute; the module docstring cites Tags 01NO, 01NR, 01MN and 00AM. Everything lies in one universe u.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Modules/ModuleGlueing/RelativeProjTwistTransition.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 19 declarations of the source file 17 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.RelativeProj.Situation.twistPushforwardMap_val`, `Stacks.RelativeProj.Situation.twistTransEquiv_symm_apply`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
