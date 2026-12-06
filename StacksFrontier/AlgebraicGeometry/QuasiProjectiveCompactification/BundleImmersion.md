# Building a projective bundle immersion from local generating sections

Module `StacksFrontier.AlgebraicGeometry.QuasiProjectiveCompactification.BundleImmersion`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `Q` be a graded power map for `f : X ⟶ S`, and let `Vⱼ` be an affine open cover of `S`. Assume that over each `Vⱼ` the degree-one values of given sections, under an isomorphism to an invertible module on `f⁻¹(Vⱼ)`, form a stalk-generating family. Assume the corresponding projective-space morphisms pinned by the chart ratios are immersions. Then `chartsAreImmersions_of_cover` verifies that the degree-one nonvanishing charts cover `X` and are immersions. Generation yields a nonvanishing member at each point, and the local coordinate-ratio comparison transfers immersion from the projective-space morphism. Neither finiteness of the affine cover nor quasi-compactness of the base is needed in this step.

For `exists_isImmersion_projectiveBundle_of_cover`, assume a quasi-compact quasi-separated base and a finite affine cover with these generating families. Instead of supplying degree-one sections realizing the families, assume the degree-one evaluation from the original graded algebra onto the sections of each specified invertible module is surjective after restriction and the given isomorphism. Choose lifts of the finitely many generators through a single finite type quasi-coherent module `E`. The map into degree one extends to `Sym(E)`, and precomposition gives a graded power map with the required charts. The chart result then gives an immersion of all of `X` into the projective bundle of `E` over `S`. This is an immersion, not necessarily a closed immersion.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/QuasiProjectiveCompactification/BundleImmersion.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
