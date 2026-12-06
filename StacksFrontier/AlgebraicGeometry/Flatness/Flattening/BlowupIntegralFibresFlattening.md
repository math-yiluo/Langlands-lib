# Generic points of geometrically integral fibres

Module `StacksFrontier.AlgebraicGeometry.Flatness.Flattening.BlowupIntegralFibresFlattening`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For g : B → T with geometrically integral fibres and t ∈ T, `AlgebraicGeometry.exists_fibre_dense_preimage` gives a point b above t whose closure contains the whole fibre. The embedding of the scheme-theoretic fibre identifies this property with being its generic point, as made explicit in `asFiber_eq_genericPoint_of_fibre_subset_closure`. Existence and uniqueness there follow from integrality and sobriety. At such b, `flat_fibre_stalk_of_fibre_subset_closure` says the stalk of any module pulled back to the fibre is flat over the fibre local ring; this local ring is the function field. This is fibre-wise flatness, not relative flatness over T. The open of B surjecting onto T on which a module is locally free, and the generic-fibre flattening input with its consequences, announced in the module docstring, are not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/Flattening/BlowupIntegralFibresFlattening.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 8 declarations of the source file 4 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.GenericFibreFlatteningBlowup`, `AlgebraicGeometry.exists_isAdmissibleBlowup_opens_free_surjective`, `AlgebraicGeometry.exists_opens_forall_free_surjective_of_isFlatOverAt_fibre_dense`, `AlgebraicGeometry.genericFibreFlatteningBlowup_of_strictTransform`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
