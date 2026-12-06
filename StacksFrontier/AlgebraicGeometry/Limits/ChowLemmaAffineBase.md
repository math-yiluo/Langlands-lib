# Chow modifications over an affine Noetherian base

Module `StacksFrontier.AlgebraicGeometry.Limits.ChowLemmaAffineBase`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an affine base, `affineImmersionIntoProjectiveSpace_of_isAffine` shows that an affine scheme locally of finite type over the base admits an immersion into a projective space over it; no Noetherian hypothesis is needed. The proof cites the corresponding immersion lemma: the finite-type affine algebra is a quotient of a polynomial algebra, and the resulting closed immersion into affine space is followed by the open chart of projective space.

The theorem `hasChowModificationIsoOnDenseOpen_of_isAffine` applies this input to the Noetherian construction. For a quasi-compact separated morphism locally of finite type to an affine Noetherian scheme, it gives a proper surjective modification admitting an immersion in projective space over the base, and an isomorphism over a dense open of the source. This is the affine-base case, not a result over an arbitrary Noetherian base. The form without the dense open, announced in the module docstring, is not in this file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | II 5.6.1 | `hasChowModificationIsoOnDenseOpen_of_isAffine` | (i), special case, (ii) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Limits/ChowLemmaAffineBase.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 2 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.hasChowModification_of_isAffine`, `AlgebraicGeometry.hasChowModification_of_isAffine_of_isProper`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
