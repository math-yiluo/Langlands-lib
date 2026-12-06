# Gluing cohomological conditions for dualizing complexes

Module `StacksFrontier.RingTheory.Dualizing.Gluing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let `A` be a commutative ring in `Type u`, `f : ι → A` a family generating the unit ideal (indexed by any type), and `K` an object of the derived category of `ModuleCat.{u} A`. Derived localization at `f i` is `StacksDraft.PseudoCoherence.localizationAwayFunctorAux (f i)`.

- `Dualizing.exists_finite_index_set_span_eq_top`: some subfamily indexed by a finite set still generates the unit ideal.
- `Dualizing.isZero_homology_of_localizations`: if the degree-`n` cohomology of every localization of `K` vanishes, so does that of `K`.
- `Dualizing.isZero_homology_of_hasInjectiveAmplitude`: an object of injective amplitude in `[a, b]` has no cohomology outside `[a, b]`.

For a Noetherian `A`:

- `Dualizing.isPseudoCoherent_of_isDualizingComplex`: a dualizing complex is pseudo-coherent, being bounded above with finite cohomology.
- `Dualizing.isPseudoCoherent_of_localizations`: if every localization of `K` at `f i` is a dualizing complex, `K` is pseudo-coherent, since pseudo-coherence descends along a finite standard open cover.
- `Dualizing.finite_homology_of_localizations`: under the same hypothesis every cohomology module of `K` is finite, condition (2) of Tag 0A7B, since over a Noetherian ring pseudo-coherence means bounded above with finite cohomology.
- `Dualizing.isGE_and_isLE_of_localizations`: under the same hypothesis `K` is bounded: the injective amplitudes of the localizations at a finite subfamily have a common window, and vanishing of cohomology is detected locally.

That `K` is then a dualizing complex (Tag 0A7H), as the module docstring states, is not proved in the file: finite injective dimension and the homothety condition are not glued.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/RingTheory/Dualizing/Gluing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
