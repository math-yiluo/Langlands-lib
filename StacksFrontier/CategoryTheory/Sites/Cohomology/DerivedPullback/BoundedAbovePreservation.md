# Derived pullback preserves upper cohomological bounds

Module `StacksFrontier.CategoryTheory.Sites.Cohomology.DerivedPullback.BoundedAbovePreservation`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For `f : RingedToposSiteHom X Y` (all universes equal) whose functor `f.u` is a morphism of sites, and assuming the left derived functor of degreewise pullback on the homotopy category exists, `isLE_derivedPullback_obj_of_isMorphismOfSites` shows: if a derived object has zero cohomology above `n`, so does its derived pullback. The proof chooses a representative with flat terms and with terms strictly zero above `n` (`exists_flatRepresentative_of_isLE`, on a ringed site, with no Tor-amplitude hypothesis). Such a bounded-above flat complex is K-flat, so the comparison `Lf^* ⟶ f^*` of Stacks 06YY is invertible on it and it is computed by degreewise pullback (`derivedPullbackObjIsoOfFlat`, via `derivedPullbackObjIsoOfIsIsoComparison`, which gives `Lf^* Q(K) ≅ Q(f^* K)` whenever that comparison is invertible at `K`). Degreewise pullback preserves zero terms, so the resulting complex still has the asserted upper bound. No exactness of ordinary pullback on all modules is needed for this argument.

The module docstring also announces the transport of approximations along a bound-preserving functor and an isomorphism of derived pullbacks induced by one of underived pullbacks; these are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedPullback/BoundedAbovePreservation.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 4 are kept. The 5 left out are not needed by the results for which the extract is made: `Stacks.Cohomology.DerivedPullbackOnRingedTopoi.approximation_Q_map`, `Stacks.Cohomology.DerivedPullbackOnRingedTopoi.approximation_comp_iso`, `Stacks.Cohomology.DerivedPullbackOnRingedTopoi.derivedPullbackIsoOfPullbackIso`, `Stacks.Cohomology.DerivedPullbackOnRingedTopoi.iso_comp_approximation`, `Stacks.Cohomology.DerivedPullbackOnRingedTopoi.map_approximation_of_isLE`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
