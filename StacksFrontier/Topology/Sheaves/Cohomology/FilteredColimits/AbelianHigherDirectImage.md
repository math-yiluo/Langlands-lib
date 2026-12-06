# Higher direct images of abelian sheaves and colimits

Module `StacksFrontier.Topology.Sheaves.Cohomology.FilteredColimits.AbelianHigherDirectImage`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X, Y be topological spaces (`TopCat.{u}`), with sheaves of abelian groups in `AddCommGrpCat.{v}`, sheafification on both spaces and `EnoughInjectives (X.Sheaf AddCommGrpCat.{v})`. The file defines

- `sectionsOver U`, the functor F ↦ F(U) for an open U of X;
- `cohomologyOver U p`, its p-th right derived functor Hᵖ(U, −);
- `higherDirectImage f p`, the p-th right derived functor Rᵖf_* of the pushforward along a continuous map f : X ⟶ Y.

The theorem `preservesColimit_higherDirectImage_of_isBasis` (Tag 0H7A) takes a diagram F : I ⥤ Sh(X, Ab) over a small category I in `Type v` and p : ℕ. If the opens V of Y for which Hᵖ(f⁻¹V, −) preserves the colimit of F form a basis of Y, then Rᵖf_* preserves the colimit of F. Only degree p enters the hypothesis. Both hypothesis and conclusion are `PreservesColimit`: every colimit cocone is sent to a colimit cocone, and no colimit is assumed to exist. The proof applies the local criterion `Stacks.Cohomology.HigherDirectImage.preservesColimit_rightDerived_sheafPushforwardContinuous` (Tag 0H7B) to `Opens.map f`, covering each open of Y by basis opens.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0H7A](https://stacks.math.columbia.edu/tag/0H7A) | `preservesColimit_higherDirectImage_of_isBasis` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/FilteredColimits/AbelianHigherDirectImage.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
