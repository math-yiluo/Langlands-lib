# Finitely many components on quasi-compact opens of Nagata schemes

Module `StacksFrontier.AlgebraicGeometry.NormalizationMono.GenericPoints`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isLocallyNoetherianSpace_of_isNagataScheme` gives topological local Noetherianity from a Nagata affine neighbourhood of each point, since its coordinate ring is Noetherian. `finite_irreducibleComponents_of_isNagataScheme` then proves that a quasi-compact open has finitely many irreducible components: a quasi-compact open in this locally Noetherian space is Noetherian, so its components are finite in number. This does not require the whole scheme to be quasi-compact. The module docstring describes the construction of the normalization of a scheme from the generic-point residue spectrum; that construction is not in the file, which holds only these two lemmas.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 2.2.5 | `finite_irreducibleComponents_of_isNagataScheme` | special case |
| EGA | I 7.1.6 | `finite_irreducibleComponents_of_isNagataScheme` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/NormalizationMono/GenericPoints.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 2 are kept. The 10 left out are not needed by the results for which the extract is made: `Stacks.AlgebraicGeometry.Normalization.finite_genericPoints_mem`, `Stacks.AlgebraicGeometry.Normalization.fromGenericPointResidueFields`, `Stacks.AlgebraicGeometry.Normalization.genericPointResidueSpectrum`, `Stacks.AlgebraicGeometry.Normalization.isDominant_fromGenericPointResidueFields`, `Stacks.AlgebraicGeometry.Normalization.normalization`, `Stacks.AlgebraicGeometry.Normalization.normalizationScheme`, `Stacks.AlgebraicGeometry.Normalization.quasiCompact_fromGenericPointResidueFields`, `Stacks.AlgebraicGeometry.Normalization.quasiSeparated_fromGenericPointResidueFields`, `Stacks.AlgebraicGeometry.Normalization.ι_fromGenericPointResidueFields`, `Stacks.AlgebraicGeometry.Normalization.ι_fromGenericPointResidueFields_assoc`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
