# Naturality of the stalk comparison for a pushforward of abelian presheaves

Module `StacksFrontier.Topology.Sheaves.ClosedImmersion.AbelianPushforwardExact`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a continuous map i : Z ⟶ X in `TopCat.{u}`, a point z of Z and a presheaf F of abelian groups on Z, Mathlib's `TopCat.Presheaf.stalkPushforward` is the comparison map (i_*F)_{i(z)} ⟶ F_z. `TopCat.Presheaf.stalkPushforward_naturality` proves that it is natural in F: for a morphism φ : F ⟶ G of presheaves, the square formed by the comparison maps of F and G and the maps induced by φ and i_*φ on stalks commutes.

The proof checks the equality on germs, using `stalkPushforward_germ` and `stalkFunctor_map_germ`. No hypothesis on i is needed, and the statement is for presheaves, not only sheaves. The module docstring cites Tag 01AX.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 3.4.4 | `stalkPushforward_naturality` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/ClosedImmersion/AbelianPushforwardExact.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
