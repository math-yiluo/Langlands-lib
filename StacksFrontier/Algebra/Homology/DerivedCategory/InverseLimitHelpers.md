# Comparing bounded-below and classical right derived objects

Module `StacksFrontier.Algebra.Homology.DerivedCategory.InverseLimitHelpers`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

With enough injectives in the source category, `rightDerivedPlusObjIso` compares the degree-p bounded-below right derived value at M with the classical natural-number-indexed value at M. Both are computed by the same injective resolution, extending its complex from natural to integer degrees for the bounded-below construction. The comparison follows from the homology and extension identifications for that resolution.

For a left exact additive functor, `rightAcyclic_iff_isZero_rightDerived` then characterizes right acyclicity by vanishing of all positive classical right derived values. Separately, `productResolutionMap` maps the degree-zero complex of a countable product into the product of the injective resolution complexes, using the projections followed by the augmentations. It is a map, not a proof that the product is an injective resolution. The tower short complex, the product-preservation results and the cancellation lemmas announced in the module docstring are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/InverseLimitHelpers.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 3 are kept. The 17 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
