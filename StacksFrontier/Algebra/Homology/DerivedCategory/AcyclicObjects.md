# Acyclic objects for an additive functor

Module `StacksFrontier.Algebra.Homology.DerivedCategory.AcyclicObjects`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For an additive functor F : C ⥤ D between abelian categories, an object A of C is right acyclic, `CategoryTheory.Functor.stacksRightAcyclic F` (Tag 0157, part (3)), if the canonical comparison from F(A[0]) to the bounded-below right derived image of the complex A[0], the unit of the right derived functor of K⁺(C) → D⁺(D) relative to the quasi-isomorphisms of C, is an isomorphism. The definition assumes that this right derived functor exists (`HasRightDerivedFunctor`). The instance `rightAcyclic_isClosedUnderIsomorphisms` shows that the property is invariant under isomorphism.

The criterion (Tag 05T8) assumes a class I into whose objects all objects embed, and that a short exact sequence with first and middle objects in I has quotient in I and stays short exact after applying the functor. By `isRightDerivabilityStructure_and_derives_of_adapted`, the bounded-below complexes with terms in I (`RightAcyclicCriterion.termwise`) form a right derivability structure on the bounded-below homotopy category, and it derives F. The proof shows that F sends quasi-isomorphisms between such complexes to quasi-isomorphisms (`RightAcyclicCriterion.map_quasiIso`), using acyclic complexes and the cone of an identity, so that I need not be closed under direct sums; a zero object lies in I by the hypotheses (`RightAcyclicCriterion.zero_mem`). It also proves that a fully faithful localizer morphism with enough right resolutions, whose source class is the inverse image of its target class and where both classes admit a left calculus of fractions, induces an equivalence after localization (`localizedEquivalence_of_rightResolutions`). The theorem `hasPointwiseRightDerivedFunctor_and_le_rightAcyclic` gives pointwise right derivability and acyclicity of every object in I; `le_rightAcyclic` states the latter when the right derived functor is already given.

The module docstring also describes the dual criterion for left derived functors (Tag 05T9); it is not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0157](https://stacks.math.columbia.edu/tag/0157) | `stacksRightAcyclic` | (3), with `RF` Mathlib's `Functor.totalRightDerived` on `K⁺(C)`; the source's   formulation, for a partially defined `RF`, is `Functor.IsRightAcyclic` |
| [05T8](https://stacks.math.columbia.edu/tag/05T8) | `hasPointwiseRightDerivedFunctor_and_le_rightAcyclic` | The right derived functor `RF` is defined everywhere on `K⁺(C)`, and every   object of `I` is acyclic for it. |
| [05T8](https://stacks.math.columbia.edu/tag/05T8) | `le_rightAcyclic` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 XVII 1.2.3 | `stacksRightAcyclic` | (ii) |
| SGA | 4 XVII 1.2.3 | `stacksRightAcyclic` | (ii) |
| SGA | 4 V 0.4 | `stacksRightAcyclic` |  |
| SGA | 4½ Etat_0 4.2.3 | `localizedEquivalence_of_rightResolutions` | more general |
| SGA | 4 V 0.4 | `hasPointwiseRightDerivedFunctor_and_le_rightAcyclic` | M acyclic for u |
| SGA | 4½ Etat_0 4.2.3.2 | `hasPointwiseRightDerivedFunctor_and_le_rightAcyclic` | SES-stable σ, + case |
| SGA | 4 V 0.4 | `le_rightAcyclic` | M acyclic for u |
| SGA | 4½ Etat_0 4.2.3.2 | `le_rightAcyclic` | σ right f-acyclic |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/DerivedCategory/AcyclicObjects.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 23 declarations of the source file 18 are kept. The 5 left out are not needed by the results for which the extract is made: `CategoryTheory.Functor.hasPointwiseRightDerivedFunctor_op_and_le_rightAcyclic_op`, `CategoryTheory.Functor.le_rightAcyclic_op`, `CategoryTheory.exists_mono_op`, `CategoryTheory.mapOp_op`, `CategoryTheory.shortExact_map_op`.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `CategoryTheory.Functor.rightAcyclic` is `CategoryTheory.Functor.stacksRightAcyclic` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 8 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 4 others belong to declarations left out.
