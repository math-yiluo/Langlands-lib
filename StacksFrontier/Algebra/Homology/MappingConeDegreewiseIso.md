# Degrees where a mapping cone has only one summand

Module `StacksFrontier.Algebra.Homology.MappingConeDegreewiseIso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let φ : F → G be a map of ℤ-indexed cochain complexes in a preadditive category, with a homotopy cofiber (the mapping cone Cone(φ), whose term in degree p is Fᵖ⁺¹ ⊕ Gᵖ). If Fᵖ⁺¹ is zero, `isIso_inr_f` identifies Gᵖ with Cone(φ)ᵖ via the second inclusion, whose inverse is the second projection. If the term of G in degree q is zero and q = p − 1, `isIso_inl_v` identifies Fᵖ with the term of Cone(φ) in degree q via the component `(inl φ).v p q` of the first inclusion, with inverse the first projection. The identities follow by checking both cone coordinates and using vanishing of the other summand. These are isomorphisms of individual terms.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 XVII 1.1.1 | `isIso_inr_f` | Clause |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/MappingConeDegreewiseIso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
