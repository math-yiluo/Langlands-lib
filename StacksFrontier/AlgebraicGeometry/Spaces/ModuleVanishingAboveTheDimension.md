# Grothendieck vanishing for sheaves of modules

Module `StacksFrontier.AlgebraicGeometry.Spaces.ModuleVanishingAboveTheDimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Grothendieck vanishing (Tag 02UZ) read for sheaves of modules, in the namespace `Stacks.CohomologyVanishing`. Throughout, d < p and the dimension bound is `topologicalKrullDim ≤ d` on the underlying space; no quasi-coherence is assumed.

- `isZero_hgroup_top_of_noetherianSpace_of_dim_le`: for a sheaf of rings R on a Noetherian topological space X of dimension at most d and any sheaf of R-modules F, `Hgroup R ⊤ p F` (the pth derived sections over X, taken in `Mod(R)`) is zero. The statement carries instance hypotheses: sheafification and local bijectivity for abelian sheaves on X, enough injectives in `SheafOfModules R`, and `HasExt` and injective resolutions for abelian sheaves. The proof is abelian-sheaf vanishing transported by the comparison of Tag 03FD with the cohomology of the underlying abelian sheaf.
- `isZero_rightDerived_moduleGlobalSections_of_noetherianSpace_of_dim_le`: on a scheme X with Noetherian underlying space of dimension at most d, the pth right derived functor of `moduleGlobalSections X` vanishes on every `F : X.Modules`; this is the previous result at R = 𝒪_X, through the comparison of Tag 01F1.
- `isZero_rightDerived_pushforward_of_noetherianSpace_of_dim_le`: for a closed immersion i : Z → X with Z of Noetherian underlying space of dimension at most d, Hᵖ(X, i_*G) = 0 for every G on Z. The closed-immersion comparison identifies this cohomology with that of G on Z, up to restriction of scalars along the map on global sections. Neither Noetherianness nor a dimension bound for X is required.

The module docstring also lists versions in the ℤ-indexed derived functors, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Spaces/ModuleVanishingAboveTheDimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 3 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.CohomologyVanishing.isZero_rightDerivedPlus_moduleGlobalSections_of_forall`, `Stacks.CohomologyVanishing.isZero_rightDerivedPlus_moduleGlobalSections_of_noetherianSpace_of_dim_le`, `Stacks.CohomologyVanishing.isZero_rightDerivedPlus_pushforward_of_noetherianSpace_of_dim_le`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
