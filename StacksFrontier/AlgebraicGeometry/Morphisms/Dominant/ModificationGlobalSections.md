# Global functions on a modification of a normal affine scheme

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.ModificationGlobalSections`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isIso_fiberToSpecResidueField_genericPoint_of_isBirational`: for a birational morphism f : X ⟶ Y with X irreducible and Y integral, the fibre over the generic point of Y maps isomorphically to the spectrum of the residue field there. The base change of f to the spectrum of the local ring at the generic point is an isomorphism (`isIso_pullback_snd_fromSpecStalk_of_isBirational`), and that local ring is the residue field.

`IsModification.isIso_c`: for a modification f : X ⟶ Spec A of the spectrum of a normal domain A, the map from the structure sheaf of Spec A to the direct image of the structure sheaf of X is an isomorphism. Properness, the fact that generic points of X lie over the generic point, and the generic-fibre result feed the Stein-factorization criterion over a normal base (`Stacks.SteinFactorization.isIso_c_of_isNormal`). `IsModification.isIso_appTop` deduces that A → Γ(X, 𝒪_X) is an isomorphism. Neither says that f is an isomorphism.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 6.15.4 | `isIso_fiberToSpecResidueField_genericPoint_of_isBirational` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Dominant/ModificationGlobalSections.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
