# Étale maps between base changes

Module `StacksFrontier.AlgebraicGeometry.Flatness.PureModules.EtaleBaseChange`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a commutative square with vertical maps f′ : X′ → S′ and f : X → S and étale horizontal maps g′ : X′ → X and g : S′ → S, a map l : T → S′ induces `AlgebraicGeometry.etaleBaseChangeMap` from X′ ×_{S′} T to X ×_S T. `AlgebraicGeometry.etale_etaleBaseChangeMap` proves it étale. The map X′ → X ×_S S′ is étale by cancellation against the étale projection to X and the étaleness of g′; base change along l and associativity of pullbacks give the result. `etale_stalkBaseChangeMap` (Stacks Tag 05H2) specializes this to `stalkBaseChangeMap`, the case T = Spec 𝒪_{S′,s′} with its canonical map to S′. The initial square need not be cartesian.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05H2](https://stacks.math.columbia.edu/tag/05H2) | `etale_stalkBaseChangeMap` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Flatness/PureModules/EtaleBaseChange.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
