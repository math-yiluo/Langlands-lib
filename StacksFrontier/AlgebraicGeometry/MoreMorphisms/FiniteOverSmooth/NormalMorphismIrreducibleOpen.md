# Spreading an integral fibre open for a normal morphism

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.NormalMorphismIrreducibleOpen`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a normal morphism of finite presentation and a geometrically irreducible open in a fibre, `exists_elementaryEtaleNeighborhood_open_geometricallyIntegral_of_statement055W` produces an affine elementary étale neighbourhood of the base point and a quasi-compact open of the base change with geometrically integral fibres, realizing the original open on the distinguished fibre.

A normal morphism is flat with geometrically reduced fibres, and a geometrically irreducible open is geometrically connected, so the input `Statement055W` spreads the open with geometrically connected fibres. Each base change of the new open along a field-valued point is normal, because the fibres of the normal morphism are geometrically normal, and a connected Noetherian normal scheme is irreducible and reduced; this gives the integral conclusion. This is Tag 057J conditional on Tag 055W.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/FiniteOverSmooth/NormalMorphismIrreducibleOpen.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
