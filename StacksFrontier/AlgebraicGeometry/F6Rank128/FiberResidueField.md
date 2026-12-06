# Residue fields at points of a scheme-theoretic fibre

Module `StacksFrontier.AlgebraicGeometry.F6Rank128.FiberResidueField`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

A point x of X and the corresponding point `f.asFiber x` of the scheme-theoretic fibre X ×_Y Spec κ(f x) of f : X ⟶ Y have isomorphic residue fields, as κ(f x)-algebras; hence they have the same transcendence degree over κ(f x). The general fact behind this is that a morphism surjective on stalks induces bijections of residue fields.

## Main results

- `Scheme.Hom.stacks_bijective_residueFieldMap`: for i : Y ⟶ X surjective on stalks, the induced map κ(i y) ⟶ κ(y) is bijective: it is surjective because the stalk map is, and injective as a homomorphism of fields.
- `SpecMap_algebraMap_residueField`: for g : Z ⟶ Spec A and z ∈ Z, with the A-algebra structure on κ(z) coming from g on global sections followed by evaluation, `Spec` of the algebra map is `Z.fromSpecResidueField z ≫ g`.
- `Scheme.Hom.fiberResidueFieldHom f x`: the comparison map from κ(x) to the residue field of the fibre over f x at `f.asFiber x`. It is bijective (`Scheme.Hom.bijective_fiberResidueFieldHom`) and is described by `Scheme.Hom.SpecMap_fiberResidueFieldHom`.
- `Scheme.Hom.fiberResidueFieldHom_algebraMap`: the comparison map respects the κ(f x)-algebra structures.
- `Scheme.Hom.trdeg_residueField_fiber`: the two residue fields have the same transcendence degree over κ(f x).

## Proof

The projection from the fibre to X is a base change of Spec κ(f x) ⟶ Y, hence surjective on stalks, so the first result applies. Compatibility of the algebra structures is checked after applying `Spec` and composing with the monomorphism `Y.fromSpecResidueField (f x)`. The transcendence degrees agree through the κ(f x)-algebra isomorphism built from the comparison map.

## Watch for

The κ(f x)-algebra structures are not instances. On κ(x) it is the one given by `f.residueFieldMap x`; on the fibre it is the one induced by `fiberToSpecResidueField`, written through global sections and evaluation. Each statement introduces them with `letI`, and a user must supply the same structures to apply the results.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/F6Rank128/FiberResidueField.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- Renamed, the source's name being declared elsewhere as well (`licenses/Stacks/STX-RENAMES.tsv.md`): `AlgebraicGeometry.Scheme.Hom.bijective_residueFieldMap` is `AlgebraicGeometry.Scheme.Hom.stacks_bijective_residueFieldMap` here.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
