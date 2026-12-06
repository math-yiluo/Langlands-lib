# Local null-homotopy by eliminating the top component

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.StrictlyPerfect.LocalNullHomotopy`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `X` be a ringed site (universes of objects, morphisms and sections independent) and U an object whose slice topology admits sheafification of abelian groups with `WEqualsLocallyBijective`. `exists_coveringSieve_homotopy_zero_of_isZero_homology_general` (an alias of the private theorem `local_nullhomotopy`), Stacks 08FP (2), concerns a map α : E→F of complexes of O|_U-modules. If E is strictly perfect and zero below a, and F has zero cohomology in every degree at least a, some covering sieve of U makes α null-homotopic after restriction along each of its arrows.

The proof works down from the upper bound on E. Once all higher components vanish, the top remaining component lands in cycles. Vanishing cohomology gives a locally surjective map from the preceding term onto those cycles. A map from a finite free summand lifts along such a map on a cover, by lifting finitely many sections and then using the retraction. Subtracting the associated null-homotopic map kills the top component, and refining the sieves finishes the finite induction (`exists_coveringSieve_homotopy_zero_bounded`), which is run for an arbitrary sheaf of rings on an arbitrary site because each step passes to a slice; the finite-free condition is carried in a form, `IsFiniteFreeRetract`, that needs no sheafification and restricts to slices.

The module docstring also announces part (1) of Stacks 08FP (an acyclic target) and instances at diagonal universes; those statements are not in the file.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 I 4.1 | `exists_coveringSieve_homotopy_zero_bounded` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/LocalNullHomotopy.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 20 declarations of the source file 15 are kept. The 5 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSite.evaluation_preservesZeroMorphisms`, `AlgebraicGeometry.RingedSite.exists_coveringSieve_homotopy_zero_of_acyclic`, `AlgebraicGeometry.RingedSite.exists_coveringSieve_homotopy_zero_of_acyclic_general`, `AlgebraicGeometry.RingedSite.exists_coveringSieve_homotopy_zero_of_isZero_homology`, `AlgebraicGeometry.RingedSite.exists_integer_lower_bound_of_finite_support`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above; the source's 3 others belong to declarations left out.
