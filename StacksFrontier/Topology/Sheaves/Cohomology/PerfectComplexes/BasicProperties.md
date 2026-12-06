# Perfect complexes on a ringed space are pseudo-coherent

Module `StacksFrontier.Topology.Sheaves.Cohomology.PerfectComplexes.BasicProperties`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed space whose space, rings and module sections share one universe u. In the namespace `AlgebraicGeometry.RingedSpace`, `IsPerfectComplex E` says that a ℤ-indexed cochain complex E of 𝒪_X-modules has an open covering (Uᵢ), indexed by a type in u, such that on each Uᵢ some strictly perfect complex has a quasi-isomorphism to the restriction `restrictComplex E (U i)`. `IsPerfect K`, for an object K of the derived category, asks for a perfect complex E with Q(E) ≅ K.

`IsPerfectComplex.isPseudoCoherentComplex` proves that a perfect complex is m-pseudo-coherent for every m: at a point, take a member of the covering containing it and the quasi-isomorphism there. `IsPerfect.isPseudoCoherent` deduces that a perfect object of the derived category is pseudo-coherent, with the same representative.

The definitions repeat those of `Stacks.Cohomology.PerfectComplexes` for these universes, and the pseudo-coherence predicates are those of the same namespace `AlgebraicGeometry.RingedSpace` from an imported file. The module docstring also lists unfolding lemmas, the perfectness of strictly perfect and of zero complexes, and invariance under isomorphism; these are not in the file. It cites Tag 08CM.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/PerfectComplexes/BasicProperties.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 4 are kept. The 9 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSpace.IsPerfect.of_iso`, `AlgebraicGeometry.RingedSpace.IsPerfectComplex.isPerfect`, `AlgebraicGeometry.RingedSpace.IsPerfectComplex.of_iso`, `AlgebraicGeometry.RingedSpace.isPerfectComplex_iff`, `AlgebraicGeometry.RingedSpace.isPerfectComplex_of_forall_isZero`, `AlgebraicGeometry.RingedSpace.isPerfectComplex_of_isStrictlyPerfect`, `AlgebraicGeometry.RingedSpace.isPerfect_Q_obj_of_isStrictlyPerfect`, `AlgebraicGeometry.RingedSpace.isPerfect_iff`, `AlgebraicGeometry.RingedSpace.isPerfect_of_isZero`.
- 1 command that is not a declaration is left out or changed with the declarations left out (`notes/reuse/stacks-extract/extract-commands.tsv.md`).
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
