# Twisting sheaves of a relative projective spectrum, given transition data

Module `StacksFrontier.Topology.Sheaves.Modules.ModuleGlueing.RelativeProjTwist`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let s be a relative Proj situation (`Stacks.RelativeProj.Situation`). Its relative projective spectrum `relativeProj s` is glued from the projective spectra Proj(A_W) of the graded section rings A_W = `s.sectionRingGrading W` over the affine opens W of the base, the chart over W being the open immersion `relativeProjChart s W`. The file glues the twisting sheaves O(n) of the charts into a sheaf of modules O_{Proj(s)}(n), taking the transition isomorphisms as data.

- `twistChart s n W`: the twisting sheaf O(n) on Proj(A_W) (`ProjectiveSpectrum.Proj.twistingSheaf`, Tag 01MN).
- `TwistTransition s n`: for any two affine opens W, W' of the base and every open V of `relativeProj s` lying in the images of both charts, an O(V)-linear isomorphism between the sections over V of the pushforwards of the two chart twists, commuting with restriction and satisfying the cocycle condition.
- `twistGlueData t`: the chart twists with such data t, as a `ModulesGlueData` on `relativeProj s`, and `twist t`, the glued sheaf of modules.
- `twistChartIso t W`: the restriction of `twist t` along the chart over W is isomorphic to `twistChart s n W`. `twistSectionsIso` gives the same O(V)-linearly on sections over an open V inside the image of that chart, and `twistSectionsIso_restrict` shows that it commutes with restriction.

All of these come from the gluing of sheaves of modules along open immersions in the library's `ModulesGlueData`.

## Watch for

The transition data is a hypothesis: the file does not construct a `TwistTransition`, so `twist t` depends on the data supplied and the file does not prove Tag 01NR, as its docstring says. The module docstring describes the missing input as the comparison of twisting sheaves across morphisms of projective spectra of Tag 01NO, clauses (3) and (4). The scheme and the rings lie in one universe u.

The file cites Tags 01NR, 01NO, 01MN and 00AM.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Modules/ModuleGlueing/RelativeProjTwist.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
