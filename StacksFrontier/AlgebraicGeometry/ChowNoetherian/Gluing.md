# Gluing proper charts for Chow modifications

Module `StacksFrontier.AlgebraicGeometry.ChowNoetherian.Gluing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`exists_chart_of_image` constructs a local chart from compatible immersions of opens `U ⊆ V` into a proper scheme and into a projective space over the same base. The immersion of `U` into the proper scheme must project to the restriction of the immersion of `V`. Passing to the scheme-theoretic images factors the projection through the image of `V`; pulling back along the immersion into that image produces a chart open in the image of `U`, proper over `V`, and containing the prescribed copy of `U`.

`exists_modification_of_dense_charts` glues such proper charts over a cover `Vᵢ` of `X`. Its hypotheses specify separated morphisms `f : X ⟶ S` and `q : Z ⟶ S`, an open `U ⊆ X` mapping by a quasi-compact, scheme-theoretically dominant open immersion into `Z`, and a nonempty family `Wᵢ` open in `Z` and proper over `Vᵢ`. Each chart contains a compatible map from `U` and the maps to `S` agree. The output is an open subscheme of `Z` proper over `X`, compatible over `S`, and isomorphic over `U`.

The scheme is the union of the chart images. On overlaps, the maps to `X` agree on the scheme-theoretically dominant copy of `U`, hence everywhere by separatedness. Properness is checked over the cover of `X` after identifying the restrictions with the given charts by the proper dominant-open pullback criterion. Applying that criterion to `U` gives the isomorphism there.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ChowNoetherian/Gluing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
