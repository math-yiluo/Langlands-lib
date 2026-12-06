# A geometrically irreducible open in a smooth fibre

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.SmoothFibreIrreducibleOpen`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Suppose the residue field of the base point is algebraically closed inside the residue field of a source point. Any connected open of the corresponding fibre containing that point is then geometrically connected over the base residue field, by the residue-field criterion for geometric connectedness (`AlgebraicGeometry.geometricallyConnected_fibre_open_of_isAlgClosedIn`, which needs no hypothesis on the morphism).

For a smooth quasi-compact morphism, `AlgebraicGeometry.exists_geometricallyIrreducible_open_fibre_of_isAlgClosedIn` takes the connected component of the point in that fibre as an open neighborhood. The fibre is locally of finite type over a field and quasi-compact, hence Noetherian, so it has finitely many connected components and the component is open; being smooth, quasi-compact and geometrically connected over the field, it is geometrically irreducible. The conclusion is an open of the fibre, not necessarily the whole fibre.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/FiniteOverSmooth/SmoothFibreIrreducibleOpen.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
