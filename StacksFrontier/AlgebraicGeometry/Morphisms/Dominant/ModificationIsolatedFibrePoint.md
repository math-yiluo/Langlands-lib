# An isolated fibre point of a modification

Module `StacksFrontier.AlgebraicGeometry.Morphisms.Dominant.ModificationIsolatedFibrePoint`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a morphism f : X ⟶ Y locally of finite type, `Scheme.Hom.quasiFiniteAt_fiberι` shows that a point open as a singleton in the scheme-theoretic fibre X_y maps to a quasi-finite point of f. The fibre embedding identifies that singleton with the intersection of an ambient open and the fibre.

`IsModification.isIso_of_isOpen_singleton_fiber` applies to a modification f : X ⟶ Spec A, where A is a normal local domain. An isolated point of the fibre over the closed point implies that f is an isomorphism. The relative normalization is the base because the map on global sections is an isomorphism. Zariski's main theorem then embeds the quasi-finite locus as an open of the base; containing the closed point, this open is all of the base. Separatedness makes the locus closed in X, so irreducibility makes it all of X. Proper quasi-finiteness gives finiteness, and finite birationality over the normal base gives the assertion.

The module docstring also announces the consequence that this fibre is a single point; the file does not state it.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 3 V 7.3 | `Scheme.Hom.quasiFiniteAt_fiberι` | partial |
| SGA | 3 V 7.4 | `Scheme.Hom.quasiFiniteAt_fiberι` | partial |
| EGA | III 4.4.9 | `isIso_of_isOpen_singleton_fiber` | special case |
| EGA | IV 8.12.12 | `isIso_of_isOpen_singleton_fiber` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/Morphisms/Dominant/ModificationIsolatedFibrePoint.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 3 declarations of the source file 2 are kept. The 1 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.IsModification.subsingleton_fiber_of_isOpen_singleton_fiber`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 4 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
