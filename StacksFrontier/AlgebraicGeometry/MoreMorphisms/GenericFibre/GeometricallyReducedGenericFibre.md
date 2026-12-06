# Making the generic fibre geometrically reduced

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.GeometricallyReducedGenericFibre`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A finite type morphism over an irreducible base acquires a geometrically reduced generic fibre after shrinking the base, making a finite universally homeomorphic base change, and reducing the resulting total space.

`exists_finiteUniversalHomeomorphism_geometricallyReduced_genericFiber` takes a morphism f from X to Y that is locally of finite type and quasi-compact, with Y irreducible. It produces a nonempty open V in Y and a finite universal homeomorphism g from an integral affine scheme Y′ to V. Set X′ equal to the reduction of Y′ ×ᵧ X. The induced map X′ → V ×ᵧ X is also a finite universal homeomorphism. The projection X′ → Y′ is flat and of finite presentation, and its fibre at each generic point of Y′ is geometrically reduced.

The proof chooses an affine open on the reduction of Y and obtains a finite purely inseparable extension of its fraction field over which the reduced base change of the generic fibre is geometrically reduced. In positive characteristic, clearing denominators gives generators with suitable p-power relations for a finite subalgebra whose spectrum is universally homeomorphic to the affine base. In characteristic zero the field extension is trivial.

The remaining arguments identify the generic fibre using the fraction field and commute reduction with the relevant generic-fibre and open pullbacks. Generic flatness then supplies a further affine open where flatness and finite presentation both hold. The universal homeomorphism transfers that open to Y.

The base Y may be nonreduced. The geometric reducedness assertion is for the generic fibre of the projection from the reduced pullback.

The main theorem is Tag 0550. The field extension comes from Tag 04KT and the universal homeomorphism criterion from Tag 0BRA.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0550](https://stacks.math.columbia.edu/tag/0550) | `exists_finiteUniversalHomeomorphism_geometricallyReduced_genericFiber` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/GeometricallyReducedGenericFibre.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
