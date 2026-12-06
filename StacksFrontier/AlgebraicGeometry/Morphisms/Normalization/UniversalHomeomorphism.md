# Surjectivity of normalization

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.UniversalHomeomorphism`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

If every quasi-compact open of a scheme X has finitely many irreducible components (hypothesis `hX`), the normalization morphism `stacksNormalization X hX` is surjective (`surjective_normalization`, an instance). The normalization is taken relative to the map from the spectra of the residue fields at the generic points, which is quasi-compact and quasi-separated under `hX`. That map factors through the normalization morphism and is dominant, so the normalization morphism is dominant; being integral, it is closed, hence surjective.

The module docstring announces that the normalization of an irreducible, geometrically unibranch scheme is a universal homeomorphism; the file does not prove this.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Normalization/UniversalHomeomorphism.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 1 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.Scheme.finite_irreducibleComponents_of_irreducibleSpace`, `AlgebraicGeometry.Scheme.universalHomeomorphism_normalization`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- The 3 references to EGA and SGA that the source writes as attributes of that library belong to declarations left out.
