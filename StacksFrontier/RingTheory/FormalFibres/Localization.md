# Formal fibres under ring isomorphisms, and maximal ideals of adic completions

Module `StacksFrontier.RingTheory.FormalFibres.Localization`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The declarations are in the namespace `Stacks.FormalFibres`. `P` is a `RingMapProperty` (it respects isomorphisms).

## Transport along isomorphisms

- `holds_of_equiv`: if `P` holds of `f : A →+* B` and ring isomorphisms `A ≃+* C`, `B ≃+* D` carry `f` to `g : C →+* D`, then `P` holds of `g`; the rings may lie in different universes, which the proof bridges with `ULift`.
- `formalFibersHaveAt_iff`: for a local ring `A`, `FormalFibersHaveAt P A` holds exactly when `P` holds of `κ(q) → q.Fiber Â` for every prime `q`, where `Â` is the completion at the maximal ideal (the fibre written with the tensor factors swapped).
- `completionRingEquiv e`: the isomorphism of completions at the maximal ideals induced by an isomorphism `e` of local rings; `completionRingEquiv_algebraMap` says it is compatible with `e`.
- `formalFibersHaveAt_of_ringEquiv`: having `P` formal fibres transports along an isomorphism of local rings.

## Maximal ideals of an adic completion

Let `A` be Noetherian, `I` an ideal and `q` a maximal ideal of the `I`-adic completion `Â`.

- `completion_maximal_bridge`: `p = q.under A` is maximal, contains `I`, and `p Â = q`. The proof uses that `IÂ` lies in the Jacobson radical of the complete ring `Â` and that `Â → A/I` is surjective with kernel `IÂ`.
- `localized_completion_bridge`: `A_p → Â_q` is flat, carries the maximal ideal of `A_p` onto that of `Â_q`, and induces a bijection of residue fields.

The module docstring announces local-to-global criteria for `P`-rings and fibres of maps to adic completions; these results are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 7.3.19 | `localized_completion_bridge` | partial |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/FormalFibres/Localization.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 21 declarations of the source file 9 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's 3 others belong to declarations left out.
