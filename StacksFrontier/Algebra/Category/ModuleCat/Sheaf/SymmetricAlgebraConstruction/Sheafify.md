# Sheafifying the symmetric algebra and its generator

Module `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SymmetricAlgebraConstruction.Sheafify`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let O be a presheaf of commutative rings on a site, R a ring sheaf and `α : O → R` locally injective and locally surjective on the underlying ring presheaves. Assume weak sheafification of abelian groups in the module universe `max w a`, with its local-bijection characterization, where w is the ring universe.

For an O-module presheaf F, `PresheafOfModules.symmetricAlgebraSheafify` is the graded R-algebra sheaf obtained by sheafifying the sectionwise symmetric algebra degreewise along `α`. `PresheafOfModules.symmetricAlgebraSheafifyGen` sheafifies the degree-one generator, giving a map from the sheafification of F to the degree-one piece. No universal property is proved in this file. The module docstring also announces that the generator's local sections commute, that the pieces of negative degree vanish, that homogeneous multiplication is commutative, and a degree-zero identification of presheaves; none of these is in this file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 1.7.4 | `symmetricAlgebraSheafify` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SymmetricAlgebraConstruction/Sheafify.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 2 are kept. The 10 left out are not needed by the results for which the extract is made: `PresheafOfModules.isZero_symmetricAlgebraSheafify_piece`, `PresheafOfModules.pairwiseCommutes_symmetricAlgebraSheafifyGen`, `PresheafOfModules.subsingleton_symmetricAlgebraSheafify_piece`, `PresheafOfModules.symPowIntZeroHom`, `PresheafOfModules.symPowIntZeroInv`, `PresheafOfModules.symPowIntZeroIso`, `PresheafOfModules.symPowIntZeroIso_hom_one`, `PresheafOfModules.symmetricAlgebraSheafify_mul_comm`, `PresheafOfModules.symmetricAlgebraSheafify_piece`, `PresheafOfModules.symmetricAlgebraSheafify_piece_eq_zero`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
