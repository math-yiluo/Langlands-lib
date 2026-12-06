# Inverse limits of Mittag–Leffler exact towers

Module `StacksFrontier.Algebra.Homology.ShortComplex.InverseLimit`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `S` be a short complex of towers of modules over a ring `R`, that is of functors `ℕᵒᵖ ⥤ ModuleCat R`, short exact at every index. `shortExact_map_lim_of_isMittagLeffler` makes the sequence of inverse limits short exact when the tower of underlying sets of `S.X₁` is Mittag–Leffler; the ring need not be commutative. Injectivity and exactness in the middle are formal. To lift a compatible element of the right tower, form the tower of its nonempty fibres under the surjections. Each image in a fixed fibre is a coset of an image from the left tower, so stabilization of the latter gives stabilization of the nested nonempty fibre images. A Mittag–Leffler tower of nonempty sets over `ℕᵒᵖ` has a compatible family (a lemma from another module), and such a family in the fibres gives surjectivity of the limit map. The abelian-group version `Ab.shortExact_lim_of_isMittagLeffler`, for `S` short exact in the functor category, passes through modules over `ℤ`.

`IsMittagLeffler_of_surjective_natTrans` shows that a termwise surjective map of towers of sets over `ℕᵒᵖ` transfers the Mittag–Leffler property to its target. `Ab.isMittagLeffler_X₃_of_shortExact` applies this to transfer the property from the middle tower to the quotient. This is distinct from the left-tower hypothesis in the inverse-limit statement.

The module docstring also announces left exactness of limits for towers of abelian groups, the module versions of the quotient statement and of Tag 070B, the general statement on compatible families of modules, and Tag 070D on essentially constant systems; none of these is in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [03CA](https://stacks.math.columbia.edu/tag/03CA) | `shortExact_map_lim_of_isMittagLeffler` |  |
| [02N1](https://stacks.math.columbia.edu/tag/02N1) | `Ab.isMittagLeffler_X₃_of_shortExact` | ML_quotient |
| [02N1](https://stacks.math.columbia.edu/tag/02N1) | `Ab.shortExact_lim_of_isMittagLeffler` | ML_short_exact |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 13.2.2 | `shortExact_map_lim_of_isMittagLeffler` | ℕ-indexed systems |
| EGA | III 4.1.7.21 | `shortExact_map_lim_of_isMittagLeffler` | more general |
| EGA | 0 13.2.1 | `Ab.isMittagLeffler_X₃_of_shortExact` | (i), systems over ℕ |
| SGA | 5 V 2.1.2 | `Ab.isMittagLeffler_X₃_of_shortExact` | (i) |
| EGA | 0 13.2.2 | `Ab.shortExact_lim_of_isMittagLeffler` | systems over ℕ |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/ShortComplex/InverseLimit.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 32 declarations of the source file 14 are kept. The 18 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 5 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 4 others belong to declarations left out.
