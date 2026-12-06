# Producing a K-injective resolution from a functorial enlargement

Module `StacksFrontier.Homology.Injectives.Spaltenstein.FunctorialResolution`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

In a Grothendieck abelian category, `FunctorialInjectiveResolution` consists of an endofunctor of unbounded cochain complexes and a natural termwise monomorphic quasi-isomorphism into it, factoring in each degree through an injective subobject. `exists_functorial_quasiIso_isKInjective_of_functorialInjectiveResolution` constructs `FunctorialKInjectiveResolution` from that supplied input: an endofunctor with natural termwise monomorphic quasi-isomorphisms into complexes that are both termwise injective and K-injective.

The construction iterates a composite of two operations: attaching identity cones to kill maps from a set of small bounded-above acyclic test complexes, then applying the given injective enlargement. The regular length exceeds the size bounds and the cardinal of the test set, so each test map into the colimit factors at an earlier stage and is killed at a successor. The eventual terms are injective by the presentability argument applied to the injective factorizations; exact colimits propagate the quasi-isomorphisms. The bounded test criterion then gives K-injectivity.

Reference: Stacks Tag [079P](https://stacks.math.columbia.edu/tag/079P).

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/Injectives/Spaltenstein/FunctorialResolution.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
