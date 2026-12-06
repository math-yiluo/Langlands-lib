# Finite local freeness on affine schemes

Module `StacksFrontier.AlgebraicGeometry.Morphisms.FiniteLocallyFree.Basic`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a map of spectra, finite local freeness of the morphism is finite local freeness of the associated module over the base ring. For general finite locally free morphisms the file records finiteness, flatness, local finite presentation, and openness.

`Stacks.Morphisms.specMapPushforwardIso` identifies the direct image of the structure sheaf along Spec S → Spec R with the sheaf associated to S as an R-module. `specMap_finiteLocallyFree_iff_module` uses this to characterize finite local freeness of the spectral map by `Module.IsFiniteLocallyFree R S`. `specMap_finiteLocallyFree_iff` gives the equivalent conjunction of a finite, flat, locally finitely presented morphism.

For arbitrary schemes, the lemmas `IsFiniteLocallyFree.isFinite`, `IsFiniteLocallyFree.flat`, and `IsFiniteLocallyFree.locallyOfFinitePresentation` extract the respective consequences of the imported general equivalence. Flatness and local finite presentation then give `IsFiniteLocallyFree.universallyOpen` and `IsFiniteLocallyFree.isOpenMap`.

On spectra the proof translates finite local freeness into finite presentation and flatness of a module, using the equivalence of algebra and module finite presentation for a finite algebra.

## References

Stacks Project, Tag 02KB and Tag 05JM.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 V 4.1.1 | `IsFiniteLocallyFree.universallyOpen` | more general |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/FiniteLocallyFree/Basic.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 8 are kept. The 3 left out are not needed by the results for which the extract is made: `Stacks.Morphisms.affineTarget_finiteLocallyFree_iff`, `Stacks.Morphisms.affine_finiteLocallyFree_iff`, `Stacks.Morphisms.isFiniteHasAffineProperty`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
