# Geometric connectedness in fibres selected by a section

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.ConnectedComponentSection.FibreConnectedness`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The lemma `geometricallyReduced_of_fibers` promotes geometric reducedness of all fibres to geometric reducedness of the morphism. The fibre comparison across a Cartesian square identifies the new fibre with the base change of the old fibre along the residue field extension, so `geometricallyConnected_fiber_iff_of_isPullback` transfers geometric connectedness both ways; `pullback_fiber_geometricallyConnected` and `geometricallyConnected_of_pullback_fiber` are its two directions.

The trace in a fibre of the locus selected by a section is connected because it is the connected component containing the section point (`sectioned_locus_fiber_connected`). If an open has exactly that trace and contains the section in that fibre, `sectioned_open_fiber_geometricallyConnected` uses the induced rational point to promote connectedness to geometric connectedness. This is fibrewise, not a claim that the whole sectioned locus is open.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/ConnectedComponentSection/FibreConnectedness.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
