# Flatness through a short exact sequence of strict transforms

Module `StacksFrontier.AlgebraicGeometry.Flatness.Flattening.StrictTransformFlatnessShortExact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The stalk map of a morphism of modules is `schemeStalkMap`, and `baseStalkLinearMap` reads it as linear over the local ring of the base, through the stalk map of f : X → S. A short exact sequence of modules remains short exact on stalks (`shortExact_schemeStalkMaps`, Stacks Tag 01AG). The theorem `isFlatOverAt_middle_of_shortExact` applies closure of flat modules under extensions over the base local ring to show relative flatness of the middle term if the outer terms are relatively flat.

For a short complex of quasi-coherent modules remaining short exact after every base change of the base, `isFlatOver_strictTransformSheaf_middle_of_shortExact` transfers flatness to the middle strict transform. The first term must already be flat over the original base, and the last strict transform must be flat over the blowup. The proof uses exactness of strict transforms under this universal hypothesis and preservation of flatness for the first term.

Separately, for g : X → Y affine, f : Y → S and F quasi-coherent on X, `isFlatOver_strictTransformSheaf_iff_pushforward` shows that the strict transform of F for g ≫ f is flat over the blowup exactly when the strict transform of g_* F for f is, using compatibility of strict transform with that pushforward (Stacks Tag 080G) and the invariance of flatness under affine pushforward (Stacks Tag 0FLM).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Flattening/StrictTransformFlatnessShortExact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
