# A birational morphism is an isomorphism over a dense open under finiteness hypotheses

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Birational.IsoOverDenseOpen`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Assume the source and target each have finitely many irreducible components and the birational morphism is quasi-compact or separated. Assume also that it is locally of finite presentation, or that it is locally of finite type with reduced target. Then `exists_dense_open_isIso_morphismRestrict_of_isBirational` gives a dense open V of the target with f ∣_ V an isomorphism. First shrink the target to a dense open over which the morphism is finite (`exists_dense_open_isFinite`); the restricted morphism is finite and birational, and `exists_dense_open_isIso_morphismRestrict_of_isIntegralHom` gives the isomorphism after further shrinking. Open subschemes keep finitely many irreducible components (`finite_irreducibleComponents_opens`). The conclusion concerns restricting the given morphism, not only finding birationally equivalent opens independently.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BAJ](https://stacks.math.columbia.edu/tag/0BAJ) | `exists_dense_open_isIso_morphismRestrict_of_isBirational` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Birational/IsoOverDenseOpen.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
