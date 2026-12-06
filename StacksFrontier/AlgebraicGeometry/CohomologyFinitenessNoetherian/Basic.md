# Descending induction for cohomological finiteness over a Noetherian ring

Module `StacksFrontier.AlgebraicGeometry.CohomologyFinitenessNoetherian.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Two algebra facts come first. `Module.finite_of_exact_of_isNoetherianRing`: over a Noetherian ring `A`, if `M → N → P` is exact (`Function.Exact`) and `M` and `P` are finite, then `N` is finite. `Module.finite_of_isZero`: a zero object of `ModuleCat A` is a finite module.

For `f : X ⟶ Spec A`, the cohomology `Hⁿ(X, F)` is `(moduleGlobalSections X).rightDerived n` applied to `F`, made an `A`-module by restricting scalars along `(Scheme.ΓSpecIso A).inv ≫ f.appTop`, the map `A → Γ(X, 𝒪_X)`. A private δ-functor `moduleGlobalSectionsDeltaFunctor`, built from the library's `rightDerivedDeltaFunctorOfEnoughInjectives`, supplies the long exact sequence. For a short exact sequence `0 ⟶ F₁ ⟶ F₂ ⟶ F₃ ⟶ 0` and Noetherian `A`, `moduleFinite_cohomology_ringBase_three_of_shortExact` shows that `Hⁿ(X, F₃)` is finite when `Hⁿ(X, F₂)` and `Hⁿ⁺¹(X, F₁)` are. Restriction of scalars keeps the sequence exact, and the first algebra fact applies. Neither properness nor coherence is assumed.

For proper `f`, `exists_isZero_rightDerived_moduleGlobalSections_of_isProper` gives one `N` with `Hⁿ(X, F) = 0` for every quasi-coherent `F` and every `n ≥ N`. `X` is quasi-compact and separated, hence has a finite affine open cover with affine diagonal, and the number of opens bounds the nonzero degrees (Tag 01XI). `exists_forall_moduleFinite_cohomology_ringBase_of_le_of_isProper` restates this as finiteness in those degrees; it needs no Noetherian hypothesis.

`forall_moduleFinite_cohomology_ringBase_of_exists_epi_of_le` is the descending induction for Noetherian `A`. It takes a degree `N` above which the cohomology of every coherent module is finite, and the hypothesis `hgen`: every coherent `G` is the target of an epimorphism `φ : E ⟶ G` from a coherent `E` whose cohomology is finite in every degree. It concludes that `Hⁿ(X, G)` is finite for every coherent `G` and every `n`. The kernel of `φ` is coherent (`SheafOfModules.kernel_isCoherent`) and its degree `n + 1` cohomology feeds the short-exact-sequence step. Nothing is assumed of `f`. `forall_moduleFinite_cohomology_ringBase_of_exists_epi` supplies `N` for proper `f`, since coherent modules are quasi-coherent; `hgen` stays a hypothesis. This is the conclusion of Tag 02O6 over a Noetherian ring under that hypothesis, and the file attaches no Stacks tag.

The module docstring also announces the conclusion of Tag 02O5 over an affine Noetherian base under the same hypothesis; that theorem is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/CohomologyFinitenessNoetherian/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 9 declarations of the source file 8 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.forall_isCoherent_rightDerived_of_exists_epi`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
