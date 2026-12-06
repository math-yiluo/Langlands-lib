# Normality of regular local rings and affine vanishing

Module `StacksFrontier.AlgebraicGeometry.ResolutionOfSurfaces.Boundedness.RegularLocalRing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A regular local ring is a normal domain, by `isNormalDomain_of_isRegularLocalRing`. The predicate `FirstStructureSheafCohomologyVanishes` says that the degree-one sheaf cohomology of the underlying additive structure sheaf is trivial. It is written as `Subsingleton` of Mathlib's `Sheaf.H`, the spelling of `AlgebraicGeometry.DefinesRationalSingularity`. The theorem `firstStructureSheafCohomologyVanishes_of_isAffine` proves it on an affine scheme: Serre vanishing on the affine open `⊤` (`Stacks.Cohomology.FiniteCover.isZero_H'_of_isAffineOpen`) is transported to global cohomology because `⊤` is terminal in the site. The module docstring also announces the propagation of this vanishing along a sequence of blowups at closed points and an assembled rational-singularity theorem; neither is in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | 0 17.1.3 | `isNormalDomain_of_isRegularLocalRing` |  |
| SGA | 1 XI 6.9 | `firstStructureSheafCohomologyVanishes_of_isAffine` | partial |
| SGA | 3 XXII 5.9.6 | `firstStructureSheafCohomologyVanishes_of_isAffine` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Boundedness/RegularLocalRing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 5 declarations of the source file 3 are kept. The 2 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.definesRationalSingularity_of_isRegularLocalRing`, `AlgebraicGeometry.firstStructureSheafCohomologyVanishes_of_pointBlowupChain`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 3 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
