# Zariski locality of flatness and local finite presentation

Module `StacksFrontier.AlgebraicGeometry.FiniteLocallyFree.FpqcDescent`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

The lemmas `flat_isZariskiLocalAtTarget` and `locallyOfFinitePresentation_isZariskiLocalAtTarget` state that flatness and local finite presentation, as morphism properties of `Scheme.{u}`, are Zariski local on the target, so each can be checked on an open cover of the target. Both are obtained from Mathlib's instance `HasRingHomProperty.instIsZariskiLocalAtTarget`, applied with the ring-hom properties `RingHom.Flat` and `RingHom.FinitePresentation` respectively.

The fpqc descent results announced in the module docstring, for ring homomorphisms and for morphisms of schemes, are not in this file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 4 IV 8.5.5 | `flat_isZariskiLocalAtTarget` | special case |
| SGA | 4 IV 8.5.5 | `locallyOfFinitePresentation_isZariskiLocalAtTarget` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/FiniteLocallyFree/FpqcDescent.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 6 declarations of the source file 2 are kept. The 4 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.flat_descendsAlong_surjective_inf_flat_inf_quasiCompact`, `RingHom.Flat.codescendsAlong_faithfullyFlat`, `Stacks.Descent.flat_isLocalAtTarget_fpqc`, `Stacks.Descent.locallyOfFinitePresentation_isLocalAtTarget_fpqc`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 4 others belong to declarations left out.
