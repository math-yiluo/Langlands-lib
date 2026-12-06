# Shrinking using an affine model of the generic function field

Module `StacksFrontier.AlgebraicGeometry.MoreMorphisms.GenericFibre.ModelAssembly`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let φ : A → S be an injective map of domains and g : X → Spec A locally of finite type and quasi-compact, with X integral and its generic point over the generic point η of Spec A. Assume Spec S → Spec A is locally of finite type and geometrically irreducible, that the residue field of X at its generic point is a field of fractions of S compatibly with the maps from A, and that the fibre of g over η is geometrically irreducible. `AlgebraicGeometry.exists_open_geometricallyIrreducible_of_specModel` gives a nonempty open of Spec A over which g is geometrically irreducible. These are Steps D to F of Tag 0559 over a domain base.

The common function field gives nonempty opens of X and Spec S isomorphic over Spec A (Tag 0552). Their traces on the generic fibres are dense: the fibres are irreducible, and each open contains the generic point of its total space, which lies over η (for Spec S because φ is injective). Steps E and F then transfer geometric irreducibility after shrinking.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/MoreMorphisms/GenericFibre/ModelAssembly.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
