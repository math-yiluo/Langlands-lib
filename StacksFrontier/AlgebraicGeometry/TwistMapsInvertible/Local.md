# Invertibility from local trivializations on a scheme

Module `StacksFrontier.AlgebraicGeometry.TwistMapsInvertible.Local`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A module on a scheme is invertible if every point is covered by an open along which the module is isomorphic to the structure sheaf. This file expresses that criterion with trivializations on open subschemes or along open immersions.

- `Stacks.AlgebraicGeometry.TwistMapsInvertible.restrictIsoUnitOfOverIsoUnit` and `overIsoUnitOfRestrictIsoUnit` convert a trivialization on the slice over an open U into one of the restriction along U ⟶ X, and conversely.
- `restrictIsoRestrictOfIso` identifies a module with the result of restricting along a scheme isomorphism and then its inverse. `restrictOpensRangeIsoUnit` turns triviality along an open immersion k : Z ⟶ X into triviality on the open image of k.
- `isInvertibleModule_of_forall_exists_restrict_isoUnit` gives invertibility from a trivializing open neighbourhood of each point. `isInvertibleModule_of_forall_exists_isoUnit_openImmersion` allows the neighbourhood to be presented by an open immersion from an abstract scheme whose image contains the point.

The equivalence of module categories on the slice and the open subscheme identifies the units and the two forms of restriction. An open immersion factors as an isomorphism onto its image followed by inclusion, reducing the abstract-scheme version to the pointwise criterion on slices.

Both theorems give the sufficient direction in the library’s `Stacks.Ample.IsInvertibleModule` class. They use the local criterion from Tag 0B8M and the invertibility notion of Tag 01CS.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/TwistMapsInvertible/Local.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
