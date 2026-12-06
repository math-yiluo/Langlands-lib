# The symmetric algebra of a scheme module

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SymmetricAlgebraConstruction.Scheme`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a module sheaf F on X, `AlgebraicGeometry.Scheme.Modules.symmetricAlgebra` is the degreewise sheafification of its sectionwise symmetric algebra on the site of opens of X, with identity map of the base ring sheaf. `sheafificationIso` identifies the sheafification of F with F via the counit. The degree-one generator `symmetricAlgebraGen` is the sheafified sectionwise generator precomposed with the inverse of that isomorphism.

`isSymmetricAlgebra_symmetricAlgebra` proves the universal property for graded algebra sheaves with a pairwise commuting degree-one generator. The site-level universal property transports across the counit by `SheafOfModules.GradedAlgebra.isSymmetricAlgebra_of_iso_source`: if `A` with `ι : M ⟶ A.piece 1` is the symmetric algebra of `M` and `e : M ≅ N`, then `A` with `e.inv ≫ ι` is the symmetric algebra of `N`; the extension of a generator `κ` of `N` is the extension of `e.hom ≫ κ`. The lemmas `isLocallyInjective_id_ringCatSheaf` and `isLocallySurjective_id_ringCatSheaf` supply the instance arguments for the identity ring map. The construction does not assume F quasi-coherent.

The module docstring also announces that homogeneous multiplication is commutative and that the pieces of negative degree are zero; neither is in this file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 1.7.4 | `symmetricAlgebra` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SymmetricAlgebraConstruction/Scheme.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 7 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.Modules.isZero_symmetricAlgebra_piece`, `AlgebraicGeometry.Scheme.Modules.symmetricAlgebra_mul_comm`, `AlgebraicGeometry.Scheme.Modules.symmetricAlgebra_piece_eq_zero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
