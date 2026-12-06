# Relative finite presentation of a module sheaf

Module `StacksFrontier.AlgebraicGeometry.Morphisms.WeaklyEtale.RelativeFinitePresentation.Defs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`IsFinitelyPresentedRelative f M` defines finite presentation of a module sheaf M on X relative to a morphism f : X → S (Tag 05H1). It asks for an affine open cover of S and an affine open cover of the preimage of each member V. Each source chart U over V must have section module Γ(M,U) satisfying `Module.FinitePresentationRel` for the induced ring map Γ(S,V) → Γ(X,U). This is the cover-based definition, without a quasi-coherence or finite-type premise on its own. The module docstring also announces a structure packaging a short exact sequence of quasi-coherent modules; the file does not hold it.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [05H1](https://stacks.math.columbia.edu/tag/05H1) | `IsFinitelyPresentedRelative` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/WeaklyEtale/RelativeFinitePresentation/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 1 are kept. The 12 left out are not needed by the results for which the extract is made; `licenses/Stacks/STX-MANIFEST.tsv.md` lists them.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
