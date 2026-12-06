# An isomorphism neighbourhood for a proper birational morphism

Module `StacksFrontier.AlgebraicGeometry.Variety.Geometric.BirationalIsomorphismLocus`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `f : Y ⟶ X` be proper and birational, with X Noetherian and Y reduced. If the set-theoretic fibre over x is finite and the local ring at x is an integrally closed domain, `exists_isIso_restrict_of_finite_fiber_of_normal` finds an open neighbourhood of x over which f is an isomorphism. This is the finite-fibre, normal-local-ring clause of Tag 0BFP.

First choose an affine integral neighbourhood on which f is finite. The restriction remains birational (`birational_morphismRestrict`), and its source is integral by `integral_of_reduced_birational_to_integral`. On sections, this gives a finite algebra B over a Noetherian domain A, embedded in the fraction field of A by the isomorphism of generic stalks. At the prime p of x, integral closedness forces the localization of B to equal Aₚ. Finiteness lets the equality spread to one principal open with defining element outside p. On that open the induced section-ring map is an isomorphism, and hence so is the restricted scheme morphism.

The module docstring also announces that x lies in the maximal open over which f is an isomorphism as soon as f is quasi-finite at a point above x; that result is not in the file. Separately, `isIso_of_isIso_comp_left_and_right` shows that a morphism is an isomorphism if it becomes one after precomposition and after postcomposition: these composites yield its left and right inverses.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0BFP](https://stacks.math.columbia.edu/tag/0BFP) | `exists_isIso_restrict_of_finite_fiber_of_normal` | finite_fibre_normal |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 8.12.12 | `exists_localizedModuleMap_bijective_of_finite_of_normal_atPrime` | special case |
| EGA | III 4.4.9 | `exists_isIso_restrict_of_finite_fiber_of_normal` | proper case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Variety/Geometric/BirationalIsomorphismLocus.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 18 declarations of the source file 12 are kept. The 6 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.exists_integral_affineOpen_of_isNormal_stalk`, `AlgebraicGeometry.isIso_localHom_of_normal_essFiniteType`, `AlgebraicGeometry.mem_maximal_isomorphism_open_of_exists_isIso_restrict`, `AlgebraicGeometry.mem_maximal_isomorphism_open_of_quasiFiniteAt_of_isNormal`, `AlgebraicGeometry.quasiFinite_local_closedFiber_dimension_zero`, `AlgebraicGeometry.quasiFinite_local_residueField_finite`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above; the source's 3 others belong to declarations left out.
