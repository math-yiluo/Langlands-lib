# The determinant homomorphism to the Picard group

Module `StacksFrontier.KTheory.Grothendieck.Determinant`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Over a commutative ring R, determinant lines of finite projective modules define a homomorphism from the projective Grothendieck group to the Picard group.

`K0.exists_determinant_hom` gives a homomorphism from `K0 R` to `Additive (CommRing.Pic R)`. For a bundled finite projective M whose rank at every prime is n, the theorem exhibits its nth exterior power as invertible and identifies its Picard class with the image of `K0.mk M`.

The proof assigns to every generator the class of its determinant line, formed using rank idempotents. The tensor product formula for determinants of split exact sequences proves additivity under direct sum, and invariance under linear equivalence gives the other quotient relation. At constant rank, the idempotent decomposition reduces to a single exterior power.

The public result is an existence statement, with the exterior-power formula stated for constant stalk rank. The codomain writes the multiplicative Picard group additively, so addition there is tensor product of invertible modules.

Tag 0AFX gives the determinant map; places in SGA are in the table below.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0AFX](https://stacks.math.columbia.edu/tag/0AFX) | `K0.exists_determinant_hom` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 X 6.2.7 | `detModuleEquivDirectSum` | special case |
| SGA | 6 X 6.2.7 | `detClass_directSum` | partial |
| SGA | 6 X 5.1 | `K0.exists_determinant_hom` | affine case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/KTheory/Grothendieck/Determinant.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
