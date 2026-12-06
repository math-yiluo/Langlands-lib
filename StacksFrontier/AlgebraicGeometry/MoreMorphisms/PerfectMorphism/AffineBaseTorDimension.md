# The affine Tor bound for derived direct image

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.PerfectMorphism.AffineBaseTorDimension`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an affine morphism f and a cochain complex K of quasi-coherent modules term by term, `schemeDerivedPushforwardObjQIso` identifies the derived pushforward of its derived-category image with the ordinary termwise pushforward (Tag 0G9N for an affine morphism, at one object). For a ring map R → S, `affinePushforwardTildeDerivedObjIso` identifies the derived direct image of the sheafification of a complex of S-modules with the sheafification over R of its restriction of scalars (Tag 0A9F at one complex). Its primed form writes restriction of scalars on the derived category. The proof uses affine acyclicity and the underived pushforward of an associated quasi-coherent sheaf (Tag 01I9), applied degreewise.

If S in degree zero has Tor amplitude [c,d] over R and the complex has amplitude [a,b] over S, `hasTorAmplitude_schemeDerivedPushforward_tilde` gives amplitude [a+c,b+d] on Spec R. It reads the amplitude on the module side by Tag 08E9 and adds the bounds by Tag 0B66. `hasTorAmplitudeCanonical_of_hasTorAmplitude_tildeComplex` is the converse direction of Tag 08E9 for a degreewise sheafified complex.

`hasFiniteTorDimension_schemeDerivedPushforward_specMap` is the affine step of the Tor-dimension part of Tag 08EV: the input object on Spec S must have finite Tor dimension and be isomorphic to the sheafification of some cochain complex of S-modules, and S must have finite Tor dimension over R. There is no requirement that the chosen complex compute derived global sections.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/PerfectMorphism/AffineBaseTorDimension.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
