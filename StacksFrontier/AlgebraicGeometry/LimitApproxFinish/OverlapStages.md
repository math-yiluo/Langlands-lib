# Transitions between compatible opens

Module `StacksFrontier.AlgebraicGeometry.LimitApproxFinish.OverlapStages`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a diagram of schemes D, indexed by a category in the universe of the schemes, let V j be opens satisfying D(f)⁻¹(V k) = V j for each transition f : j → k. The instance `AlgebraicGeometry.isAffineHom_compatibleOpensDiagram_map` proves that affine transitions restrict to affine transitions on the opens: each restricted map is the base change along the open inclusion. `compactSpace_compatibleOpensDiagram_obj` gives quasi-compact stages if each V j is quasi-compact, and `quasiSeparatedSpace_compatibleOpensDiagram_obj` gives quasi-separated stages if the ambient schemes are quasi-separated. These assertions do not require the diagram to be cofiltered or any cone to be limiting.

The colimit description of the sections of the limit open and the quasi-affineness of late stages, announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/LimitApproxFinish/OverlapStages.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.exists_forall_isQuasiAffine_compatibleOpens`, `AlgebraicGeometry.nonempty_isColimit_Γ_mapCocone_compatibleOpens`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
