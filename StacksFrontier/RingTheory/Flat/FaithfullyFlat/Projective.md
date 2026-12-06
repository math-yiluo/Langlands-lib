# Faithfully flat descent of projectivity

Module `StacksFrontier.RingTheory.Flat.FaithfullyFlat.Projective`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If `S` is a faithfully flat commutative `R`-algebra and `S ⊗[R] M` is projective as an `S`-module, `Module.Projective.of_projective_tensorProduct` proves that `M` is projective over `R`, with no bound on the number of generators of `M`.

`Stacks.Projective.FaithfullyFlatDescent.solution` uses Kaplansky's decomposition of `S ⊗[R] M` into countably generated projectives (Tag 058Y). Call a submodule of `M` good if its base change is a subsum of this decomposition. Zorn's lemma gives a maximal independent family of countably generated projective submodules with good sum. If the sum were proper, a countably generated good submodule containing an element outside it would enlarge it; the quotient of the enlarged sum by the old sum is countably generated, and flat base change identifies its extension with a projective summand of `S ⊗[R] M`. The countably generated descent result makes that quotient projective over `R`, so it splits off and contradicts maximality. Thus `M` is an internal direct sum of projectives. See [Stacks 05A9](https://stacks.math.columbia.edu/tag/05A9), [058Y](https://stacks.math.columbia.edu/tag/058Y), [05A8](https://stacks.math.columbia.edu/tag/05A8) and [05A6](https://stacks.math.columbia.edu/tag/05A6).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05A9](https://stacks.math.columbia.edu/tag/05A9) | `Projective.of_projective_tensorProduct` | The source's `M ⊗_R S` is written `S ⊗[R] M`, Mathlib's order for a base change and the one used by `Module.Flat.of_flat_tensorProduct`. The finite case is 058S and the countably generated case is 05A6; neither hypothesis appears here. |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 VIB 11.8.1 | `solution` | (ii) |
| SGA | 3 VIB 11.8.2 | `solution` |  |
| SGA | 3 VIB 11.9.1 | `solution` | (iii) ⇒ (ii), final step |
| SGA | 3 VIB 11.8.2 | `Projective.of_projective_tensorProduct` |  |
| SGA | 3 VIB 11.8.1 | `Projective.of_projective_tensorProduct` | (ii) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Flat/FaithfullyFlat/Projective.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 5 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
