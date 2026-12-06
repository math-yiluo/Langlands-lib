# Residue-field extensions over an affine base

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.FunctionFieldMap`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A scheme morphism gives an extension of residue fields at each point. When a point of the target is named by an equality with the image, the residue-field map can be read over that point.

`AlgebraicGeometry.Scheme.Hom.residueFieldMapOfEq` takes f from X to Y and an equality f(x) = y. It transports the source of the usual residue-field map to κ(y), and `residueFieldAlgebraOfEq` equips κ(x) with the resulting κ(y)-algebra structure.

For a target Spec R and f(x) = s, `algebraMap_comp_residueFieldMapOfEq` identifies the composite R → κ(s) → κ(x) with the map through global sections of X and evaluation at x. Substituting the point equality reduces the proof to naturality of evaluation. `isScalarTower_specResidueField` packages the agreement as a scalar tower.

This is the compatibility used in Step B of Tag 0559. The residue-field map cites SGA 1 I 5.4.

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 1 I 5.4 | `Scheme.Hom.residueFieldMapOfEq` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/FunctionFieldMap.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- One reference to EGA or SGA, written in the source as an attribute of that library, is taken out of the Lean text and listed above.
