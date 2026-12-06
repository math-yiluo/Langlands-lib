# Equivalent conditions for finite projectivity

Module `StacksFrontier.RingTheory.Module.LocallyFree.FiniteProjective`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a module `M` over a commutative ring `R`, `Module.finite_projective_tfae` (Stacks 00NX), a restatement of `Stacks.LocallyFree.FiniteProjective.solution`, gives eight equivalent conditions: (1) finite presentation with flatness; (2) finite generation with projectivity; (3) being a retract of a finite free module `Rⁿ`; (4) finite presentation and freeness at every prime (`freeLocus R M = univ`); (5) finite presentation and freeness at every maximal ideal; (6) finite generation with freeness of `M_f` for all `f` in a set generating the unit ideal; (7) finite freeness of `M_f` over `R_f` for all `f` in such a set; (8) finite generation, freeness at every prime and local constancy of `rankAtStalk M` on `Spec R`.

The proof spreads stalk bases to standard opens, using finite presentation or, in the rank criterion, local constancy to force a finite spanning family to be a basis after localization. The maximal-ideal test gives a principal-open cover through `Stacks.LocallyFree.FiniteProjective.exists_span_eq_top_of_forall_maximal`: a property holding at some element outside each maximal ideal holds on a set generating the unit ideal. Finite presentation and flatness descend from a standard-open cover, and finite projectivity is equivalent to splitting a surjection from a finite free module. The file also has `Stacks.LocallyFree.FiniteProjective.nontrivial_of_isMaximal`: a ring with a maximal ideal is nontrivial.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [00NX](https://stacks.math.columbia.edu/tag/00NX) | `Module.finite_projective_tfae` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 VIIB 0.3.7 | `exists_free_away_of_isLocallyConstant_rankAtStalk` | special case |
| SGA | 6 I 5.8.3 | `exists_free_away_of_flat_of_finitePresentation` | (ii) ⇒ (i) |
| SGA | 6 III 5.2 | `exists_free_away_of_flat_of_finitePresentation` | (iii), special case |
| EGA | III 7.3.4 | `Module.finite_projective_tfae` | (1) => (8) |
| EGA | IV 2.1.12 | `Module.finite_projective_tfae` | affine, flat everywhere |
| SGA | 6 I 1.3.1 | `Module.finite_projective_tfae` | affine case; (i)⇔(iii) |
| SGA | 6 I 2.15.1 | `Module.finite_projective_tfae` | affine case, (3)⇒(7) |
| SGA | 6 I 5.8.3 | `Module.finite_projective_tfae` | commutative ring case |
| EGA | III 7.9.1 | `Module.finite_projective_tfae` |  |
| SGA | 6 I 6.0 | `Module.finite_projective_tfae` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Module/LocallyFree/FiniteProjective.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 10 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
