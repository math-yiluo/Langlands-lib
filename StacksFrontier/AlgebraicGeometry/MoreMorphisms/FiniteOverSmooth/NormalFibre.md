# Normal schemes and fibres of normal morphisms

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.FiniteOverSmooth.NormalFibre`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`AlgebraicGeometry.isNormal_of_isOpenImmersion` transfers normality from the target of an open immersion to the source using the induced isomorphisms of stalks, which preserve the property of being an integrally closed domain. `AlgebraicGeometry.isNormal_spec_of_isIntegrallyClosed` gives normality of the spectrum of an integrally closed domain.

For a scheme over a field, `Scheme.Hom.geometricallyReduced_of_isGeometricallyNormal` deduces geometric reducedness from geometric normality by checking each local ring after field extension. A normal morphism (`Scheme.Hom.IsNormal`, Tag 0390) is one that, at every point x, is flat and has its fibre geometrically normal at the point given by x. For such `f : X ⟶ S`, `Scheme.Hom.IsNormal.isGeometricallyNormal_fiber` gives geometric normality of each fibre over the residue field of its base point: injectivity of the fibre inclusion identifies an arbitrary fibre point with the canonical point attached to its image in `X`. On the stalks, normality also gives flatness (`Scheme.Hom.IsNormal.flat`); applying the reducedness criterion to the fibres gives `Scheme.Hom.IsNormal.geometricallyReduced`.

Stacks Project, Tags 033J, 0390 and the flatness implication of 0391.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| EGA | IV 6.8.4 | `IsNormal.isGeometricallyNormal_fiber` | 6.8.4(ii) |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/FiniteOverSmooth/NormalFibre.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
