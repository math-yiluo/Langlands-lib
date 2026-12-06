# Annihilating sections on quasi-compact opens

Module `StacksFrontier.AlgebraicGeometry.SectionExtensionNoAmple.Annihilator`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A section of a quasi-coherent module that vanishes after restriction to a basic open can be killed by a power of the defining function, even when the ambient open is only quasi-compact.

`Stacks.SectionExtensionNoAmple.exists_finite_affine_cover` covers a quasi-compact open W by finitely many affine opens inside it. For f a function on W and c a section over W of a quasi-coherent module, `exists_pow_smul_eq_zero_of_isCompact` gives fᵉ • c = 0 for some natural e if c restricts to zero on the basic open of f. `exists_pow_smul_eq_of_res_eq_of_isCompact` applies the same result to the difference of two sections agreeing on that basic open.

The proof applies the affine annihilator `Stacks.ModuleSectionExtension.exists_pow_smul_eq_zero` to each member of the cover, takes a common exponent, and uses the sheaf condition to check equality locally. This suffices for overlap comparisons in the gluing argument of Tag 01PW.

References: Stacks Project, Tag 01PW, Tag 01PV and Tag 01I9.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | I 1.4.1 | `exists_pow_smul_eq_zero_of_isCompact` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/SectionExtensionNoAmple/Annihilator.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
