# Separability and smoothness at the generic point

Module `StacksFrontier.RingTheory.Smooth.Field`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file relates formal smoothness of the fraction-field localization of a domain to separability and characterizes finitely generated separable field extensions by smooth algebras.

- `Algebra.isSmoothAt_bot_iff_isSeparableExtension` takes a finite type map R → S of domains, fraction fields K and L, and a K-algebra structure on L compatible with both towers from R. This compatibility forces R → S to be injective. The theorem equates formal smoothness over R of the localization of S at the zero prime with separability of L over K.
- `Algebra.StacksIsSeparableExtension.tfae_exists_smooth` applies to a field extension K/k with `Algebra.EssFiniteType k K`. It equates separability, existence of a smooth k-subalgebra of K with fraction field K, and existence of a smooth k-algebra of which K is a localization.

The first proof identifies the localization of S at zero with L and uses the formally étale map R → K to change the base for formal smoothness. Given separability, a finitely generated subalgebra with fraction field K is smooth after inverting a suitable nonzero element, using formal smoothness at the generic point and finite presentation over k. Conversely, localization preserves formal smoothness, which implies separability for field extensions.

The generic point result uses Mathlib’s `Algebra.IsSmoothAt`, which asks for formal smoothness of the local ring. The neighbourhood formulation, which the docstrings cite as `Algebra.smoothAt_bot_iff_isSeparableExtension` and which is not in this file, asks for a smooth principal open neighbourhood. The first theorem retains the finite type hypothesis and `IsDomain R`, which its proof does not use. `Algebra.StacksIsSeparableExtension` includes transcendental extensions, requiring every finitely generated subextension to be separably generated. The smooth algebra in the localization alternative lives in the universe of K.

## References

Tag 07ND is treated in its formal-smoothness form. Tag 037X is the localization criterion, with SGA 1 II 5.7 as a partial reference. Tag 0321 gives the field criterion, Tag 00T4 the localization step, Tag 030O the separability convention, and Tag 00TB and Tag 00TA the smoothness conditions at a prime and on a neighbourhood.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [037X](https://stacks.math.columbia.edu/tag/037X) | `Algebra.StacksIsSeparableExtension.tfae_exists_smooth` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 1 II 5.7 | `Algebra.StacksIsSeparableExtension.tfae_exists_smooth` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Smooth/Field.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `Algebra.IsSeparableExtension.tfae_exists_smooth` is `Algebra.StacksIsSeparableExtension.tfae_exists_smooth` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
