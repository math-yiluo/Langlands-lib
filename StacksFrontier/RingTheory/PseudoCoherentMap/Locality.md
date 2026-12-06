# Locality of pseudo-coherence for ring maps

Module `StacksFrontier.RingTheory.PseudoCoherentMap.Locality`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

## Results

- `RingHom.pseudoCoherent_isLocal` gives `RingHom.PropertyIsLocal` for `RingHom.PseudoCoherent`: preservation under localization at an element of the source (`RingHom.pseudoCoherent_localizationAwayPreserves`), descent along standard-open covers of the target and of the source (`RingHom.pseudoCoherent_ofLocalizationSpanTarget`, `RingHom.pseudoCoherent_ofLocalizationSpan`), and stability under composition with a principal localization (`RingHom.pseudoCoherent_stableUnderCompositionWithLocalizationAway`, on either side).
- In a tower `R → A → B`, `Algebra.PseudoCoherent.trans` gives pseudo-coherence of `R → B` from that of both maps; `RingHom.pseudoCoherent_stableUnderComposition` is the same for ring maps.
- `Algebra.PseudoCoherent.of_span_eq_top_target` descends pseudo-coherence of `C` over `R` from the localizations of `C` at finitely many elements generating its unit ideal. `Algebra.PseudoCoherent.of_isLocalizationAway` shows that a principal localization is pseudo-coherent, and `Algebra.PseudoCoherent.of_ringEquiv` does the same for a ring isomorphism.
- `RingHom.isRelativelyPseudoCoherentFrom_of_iso` transports relative `m`-pseudo-coherence along isomorphisms, and `RingHom.localizationAwayIsoDerivedExtensionScalars` identifies derived principal localization with derived extension of scalars along the localization map.

The proofs pass to relative pseudo-coherence of the target in degree zero and apply the composition, descent and localization theorems for it (Stacks 067D, 067E, 0679). A principal localization and a ring isomorphism are flat and finitely presented, hence pseudo-coherent by Stacks 067J.

## Watch for

Composition, descent and preservation under localization are stated for rings in one universe; `Algebra.PseudoCoherent.of_isLocalizationAway` and `Algebra.PseudoCoherent.of_ringEquiv` allow two. The module docstring also lists `Algebra.PseudoCoherent.of_restrictScalars` (Stacks 0683), which this file does not contain.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 III 1.14 | `_root_.Algebra.PseudoCoherent.trans` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/PseudoCoherentMap/Locality.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 17 declarations of the source file 16 are kept. The 1 left out are not needed by the results for which the extract is made: `Algebra.PseudoCoherent.of_restrictScalars`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
