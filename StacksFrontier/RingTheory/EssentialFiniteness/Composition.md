# Ring maps essentially of finite presentation

Module `StacksFrontier.RingTheory.EssentialFiniteness.Composition`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The file defines essential finite presentation for commutative ring maps and proves descent from a localization, stability under composition, and transport under universe lifting.

- `RingHom.EssentiallyOfFinitePresentation` means that the target of a ring map is the localization of a finitely presented algebra over its source. The map factors through that algebra by a compatible scalar tower, and the localization can invert any submonoid.
- `essFP_reuniverse` replaces a finitely presented localization witness by one in the maximum of the source and target universes. The proof writes the witness as a polynomial quotient, lifts that quotient to the required universe and transports the algebra and localization structures along the resulting isomorphism.

The finite-presentation definition fixes the intermediate algebra in `Type (max u v)` for a source in `Type u` and target in `Type v`, while allowing the two rings to lie in different universes. The theorem `essFP_descent` starts with a finitely presented algebra over a localization. Clearing denominators in the finitely many polynomial relations gives a model finitely presented over the original ring, of which the given algebra is a localization. To prove `essFinitePresentation_comp`, descend the second presentation from the first localization, compose the finite presentations, and combine the successive localizations into one. Re-present the witness in the universe of the new endpoints. This proves the finite-presentation part of Tag 07DS, not the separate finite-type part.

`RingHom.EssentiallyOfFinitePresentation.ulift` lifts both source and target into independently larger universes, using a lift of the intermediate model and transporting its localization and scalar tower.

## References

Tag 00QM for the definition.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [07DS](https://stacks.math.columbia.edu/tag/07DS) | `essFinitePresentation_comp` | (2) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 18.6.1 | `essFP_descent` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/EssentialFiniteness/Composition.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 7 declarations of the source file 6 are kept. The 1 left out are not needed by the results for which the extract is made: `essFiniteType_comp`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
