# Pseudo-coherence of any complex representing a pseudo-coherent object

Module `StacksFrontier.AlgebraicGeometry.PseudoCoherent.PseudoCoherentIso`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`isPseudoCoherentComplexFrom_of_iso` (Stacks 08CC, part (2)) proves that if `E ∈ D(𝒪_X)` is `m`-pseudo-coherent, every complex `K` with `Q(K) ≅ E` is `m`-pseudo-coherent as a complex. A roof for the isomorphism connects a representative with a known local strictly perfect approximation to `K` by two maps inducing cohomology isomorphisms.

The exact restriction functors for nested opens, `restrictModulesOfLE`, preserve cohomology maps, finite free summands, and strict perfectness. `exists_local_lift_homotopy_of_le` lifts a map from a strictly perfect complex supported in degrees `≥ a`, up to homotopy on a smaller neighborhood, along a map inducing isomorphisms above `a` and an epimorphism at `a`; it is the lift of the slice form carried to an open `W ≤ U` of `X` by `restrictOverHom`, `restrictOverComplexHom` and `restrictOverHomotopy`, which reindex morphisms, morphisms of complexes and homotopies. `exists_local_strictlyPerfect_approximation` uses this to pull back the approximation along the local quasi-isomorphism to the common target of the roof. Exact restriction and homotopy invariance preserve the required isomorphisms above `m` and epimorphism in degree `m`. The lift and approximation are local; no global lifting or strict perfectness of `K` is asserted.

In general abelian categories, `CategoryTheory.isIso_homologyMap_mapHomologicalComplex` and `CategoryTheory.epi_homologyMap_mapHomologicalComplex` say that an exact functor applied degreewise preserves isomorphisms, resp. epimorphisms, on cohomology; companion lemmas pass these properties along composites, homotopies and left fractions in the derived category.

The module docstring also states part (1) of 08CC and announces, as a main result, that an object locally receiving a strictly perfect approximation in the derived categories of open subspaces is `m`-pseudo-coherent; that result is not in the file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08CC](https://stacks.math.columbia.edu/tag/08CC) | `isPseudoCoherentComplexFrom_of_iso` | part (2) |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 I 2.2 | `isPseudoCoherentComplexFrom_of_iso` | a) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/PseudoCoherent/PseudoCoherentIso.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 42 declarations of the source file 40 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_of_local_derived_approximation`, `AlgebraicGeometry.RingedSpace.restrictOverHom_add`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's other one belongs to a declaration left out.
