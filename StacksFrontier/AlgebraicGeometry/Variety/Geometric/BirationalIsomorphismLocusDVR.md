# Residue fields at generic points of a birational map

Module `StacksFrontier.AlgebraicGeometry.Variety.Geometric.BirationalIsomorphismLocusDVR`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a birational morphism f : Y → X and a generic point η of an irreducible component of Y, `AlgebraicGeometry.residueField_isAlgebraic_of_isBirational` says that the residue field of Y at η is algebraic over the residue field of X at f(η). The stalk map at η is an isomorphism by birationality, so the residue-field map is an isomorphism, hence surjective and integral.

The module docstring describes the isomorphism locus of a proper birational morphism at a point whose local ring is a discrete valuation ring (Tag 0BFP, item (2)); none of those results is in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Geometric/BirationalIsomorphismLocusDVR.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 4 declarations of the source file 1 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_isIso_restrict_of_isDiscreteValuationRing`, `AlgebraicGeometry.finite_preimage_singleton_of_isBirational_of_ringKrullDim_stalk_le_one`, `AlgebraicGeometry.mem_maximal_isomorphism_open_of_isDiscreteValuationRing`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
