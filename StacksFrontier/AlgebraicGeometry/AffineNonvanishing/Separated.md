# The generic-point morphism of the spectrum of a domain

Module `StacksFrontier.AlgebraicGeometry.AffineNonvanishing.Separated`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a domain A with fraction field K, `AlgebraicGeometry.Scheme.Modules.fraction_appTop_injective` says that `Spec K → Spec A` induces an injective map of global functions. Naturality of the global-functions identification for affine spectra reduces this to injectivity of `A → K`.

`AlgebraicGeometry.Scheme.Modules.specMap_fraction_isDominant` says the same morphism is dominant: the kernel of the map of rings is zero and hence lies in the nilradical, which is the criterion for dense image on spectra. The module docstring announces Tag 01PY, separatedness of a scheme covered by affine nonvanishing opens of sections of powers of an invertible sheaf, and two lemmas on ratios of sections; none of these is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/AffineNonvanishing/Separated.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 2 are kept. The 9 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Modules.appLE_congr_hom`, `AlgebraicGeometry.Scheme.Modules.image_nonvanishing_of_generic_eq`, `AlgebraicGeometry.Scheme.Modules.isSeparated_of_affine_nonvanishingOpen_cover`, `AlgebraicGeometry.Scheme.Modules.quasiSeparatedSpace_of_affine_nonvanishingOpen_cover`, `AlgebraicGeometry.Scheme.Modules.specHom_eq_of_fraction_eq_of_affineOpen`, `AlgebraicGeometry.Scheme.Modules.specMap_image_subset_of_closedPoint_mem`, `AlgebraicGeometry.Scheme.Modules.spec_eq_of_affine_nonvanishing`, `Stacks.SheafOfModules.basicOpen_le_nonvanishingOpen_of_smul_eq`, `Stacks.SheafOfModules.exists_section_ratio`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
