# Irreducible components of quasi-compact opens of locally Noetherian schemes

Module `StacksFrontier.AlgebraicGeometry.Properties.Noetherian`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Given a locally Noetherian scheme X, `AlgebraicGeometry.isLocallyNoetherianSpace_of_isLocallyNoetherian` proves that each point has an open neighbourhood with Noetherian induced topology. Choose an affine chart containing the point; its section ring is Noetherian, hence its spectrum has Noetherian topology.

`AlgebraicGeometry.finite_irreducibleComponents_of_isCompact` shows that any quasi-compact open U of X has finitely many irreducible components. As an open subscheme, U is locally Noetherian, and quasi-compactness makes it Noetherian, so the finiteness theorem for Noetherian spaces applies. The first result is the local half of Tag 01OZ; its global counterpart is a separate Mathlib result.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01OZ](https://stacks.math.columbia.edu/tag/01OZ) | `isLocallyNoetherianSpace_of_isLocallyNoetherian` | the (locally) half: a locally Noetherian scheme has a locally Noetherian space |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 2.2.5 | `finite_irreducibleComponents_of_isCompact` | special case |
| EGA | I 7.3.3 | `finite_irreducibleComponents_of_isCompact` | special case |
| EGA | IV 2.3.6 | `finite_irreducibleComponents_of_isCompact` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Properties/Noetherian.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
