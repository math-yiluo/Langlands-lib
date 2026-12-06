# Cohomology commutes with direct sums in a Grothendieck abelian category

Module `StacksFrontier.AlgebraicGeometry.Duality.CompactGeneration.HomologyDirectSums`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let A be an abelian category with J-indexed direct sums such that the direct-sum functor colim : (Discrete J ⥤ A) ⥤ A preserves homology (axiom AB4 for J). Then `Stacks.Duality.preservesColimitsOfShape_shortComplexHomologyFunctor` and `preservesColimitsOfShape_homologicalComplexHomologyFunctor` show that the homology of short complexes and each cohomology functor Hⁿ of cochain complexes preserve J-indexed direct sums: the canonical map ⨁ⱼ Hⁿ(Kⱼ) → Hⁿ(⨁ⱼ Kⱼ) is an isomorphism. The proof treats first a diagram coming from a short complex of diagrams, whose direct sum is computed componentwise, and reduces the general case to it.

For A Grothendieck abelian and J in its universe, `preservesColimitsOfShape_derivedHomologyFunctor` passes this to the cohomology functors of D(A), in any model, by representing the summands by complexes and using that localization to the derived category preserves their coproduct. Through `isZero_homologyFunctor_sigmaObj`, the lemmas `isLE_sigmaObj` and `isGE_sigmaObj` then show that a common upper or lower cohomological bound on every summand also bounds the entire direct sum.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Duality/CompactGeneration/HomologyDirectSums.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
