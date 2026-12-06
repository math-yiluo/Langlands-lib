# Clopen loci of selected fibre components after shrinking

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.ConnectedComponentSection.Clopen`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Assume the geometric-connectedness spreading property `AlgebraicGeometry.GeometricallyConnectedAfterShrinking` (the conclusion of Tag 055G, a proposition taken as a hypothesis): for a quasi-compact locally finite-type morphism over an irreducible base a geometrically connected generic fibre spreads after shrinking. For a quasi-compact morphism locally of finite type with section over a reduced base, with generic point η, the closure of the selected generic component then has connected fibres near the generic point (`exists_open_connectedSpace_fiber_genericComponentClosure`). Shrink further so that its closure and that of its complement cover and separate the fibres. The trace of the selected closure is clopen and connected and contains the section point, so it is exactly the selected component (`fiberι_preimage_closure_eq_fiberComponent`); hence the locus is clopen over a neighbourhood of η (`exists_open_isClopen_locus_of_isGenericPoint`).

Applying this argument over the reduced closure of an arbitrary base point gives the corresponding clopen assertion on a nonempty open of that closure: `ConnectedAlongSection.exists_open_isClopen_locus_of_geometricallyConnected`, Tag 055N granted that hypothesis. The spreading property is an explicit input.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/ConnectedComponentSection/Clopen.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
