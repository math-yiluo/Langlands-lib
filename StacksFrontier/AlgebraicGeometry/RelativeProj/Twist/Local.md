# Local criteria and cancellation for comparisons on twists

Module `StacksFrontier.AlgebraicGeometry.RelativeProj.Twist.Local`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a graded map `φ : 𝒜 →+*ᵍ ℬ` with `ℬ₊ ≤ 𝒜₊.map φ`, inducing `Proj ℬ → Proj 𝒜`, and an open `U` of `Proj 𝒜`, `injective_sectionsMap_of_pointwise` gives injectivity of the comparison `sectionsMap φ hφ n U` on sections of the `n`-th twist if every point of `U` is the image of a point of `Proj ℬ` and the fibre comparison `fibreMap φ hφ y` is injective at every `y`: two sections are compared at a point above each given point. `bijective_sectionsMap_of_cover` assumes these conditions and surjectivity of the comparison over each member of a cover of `U` by opens `V i ≤ U`. The local preimages of the restrictions (`restrictTwistSections`) agree on overlaps by fibre injectivity and glue to a section, since the local-fraction condition is checked near each point.

For composable graded comparisons, `bijective_fibreMap_of_comp` deduces fiber bijectivity for the first map at the intermediate point from bijectivity of the composite and injectivity of the second. `surjective_sectionsMap_of_comp` analogously cancels an injective second section map to obtain surjectivity of the first from surjectivity of the composite. The variants ending in `_of_eq_comp` accept a graded map presented by an equality with that composite.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/RelativeProj/Twist/Local.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
