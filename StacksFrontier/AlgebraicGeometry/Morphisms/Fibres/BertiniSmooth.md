# Smoothness of general members from the universal family's smooth locus

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Fibres.BertiniSmooth`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If `g : A → B` is locally of finite presentation and `g⁻¹(W)` lies in its smooth locus for an open `W ⊆ B`, `smooth_restrict_of_subset_smoothLocus` gives smoothness on the restriction. `smooth_of_isPullback_of_subset_smoothLocus` factors a base change with image in W through that restriction and uses stability under base change. `Scheme.IdealSheafData.stacks_isPullback_comap` gives the cartesian square for pulling back a closed subscheme.

For a Bertini family, `universalFamilyMap` is the map from the universal divisor to the affine parameter space. It is locally of finite presentation for a smooth ambient scheme over the field, by local finite type and local Noetherianity of the parameter space. `specializedToUniversal` maps the divisor of a coordinate tuple over a field extension to the universal divisor. `isPullback_universalFamilyMap` exhibits the square over the corresponding parameter point as cartesian by pasting pullbacks.

`smooth_specializedDivisor_forGeneral` assumes smoothness of X over k, local finite presentation of the family map, and a nonempty parameter open whose preimage lies in the smooth locus. For vectors with coordinate points in that open, the specialized divisor is smooth over the extension field. `coord_injective` ensures that the basis coordinates used to form the fibre are unique. Existence of the nonempty smoothness open is a hypothesis of this result.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/BertiniSmooth.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.Scheme.IdealSheafData.isPullback_comap` is `AlgebraicGeometry.Scheme.IdealSheafData.stacks_isPullback_comap` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
