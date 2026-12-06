# The fibre of an open restriction

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.FibreOfOpenRestriction`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a scheme morphism f : X → Y and y ∈ Y, `isPullback_fiberι_fiberToSpecResidueField` gives the defining square of X_y = X ×_Y Spec κ(y). For an open U ⊆ X, `isPullback_fiberToSpecResidueField_comp_opens` pastes this with the square for the inverse image of U. The resulting `fiberOpensIso` identifies that inverse image with the fibre of U → Y; `fiberOpensIso_hom_fiberToSpecResidueField` gives compatibility over Spec κ(y).

By invariance under isomorphism, the two schemes are geometrically irreducible over κ(y) simultaneously (`geometricallyIrreducible_opens_fiber_iff`). If U meets X_y in a dense open and the fibre of U → Y is geometrically irreducible, then so is X_y (`geometricallyIrreducible_fiberToSpecResidueField_of_dense_opens_comp`), by the dense-open criterion. Density is required on the fibre, not merely on X.

Reference: [Stacks Project, Tag 0559](https://stacks.math.columbia.edu/tag/0559).

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | III 4.7.1 | `isPullback_fiberι_fiberToSpecResidueField` | X_y = X ×_Y Spec(κ(y)) |
| EGA | IV 11.2.8 | `isPullback_fiberι_fiberToSpecResidueField` | partial |
| EGA | IV 9.4.1 | `isPullback_fiberι_fiberToSpecResidueField` | X_s = X ×_S Spec κ(s) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/FibreOfOpenRestriction.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 7 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.fiberOpensIso_hom_fiberι`, `AlgebraicGeometry.fiberOpensIso_hom_fiberι_assoc`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
