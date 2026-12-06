# Restricting a morphism of ringed spaces to an open subspace of the target

Module `StacksFrontier.Topology.Sheaves.RingedSpace.RestrictMorphism`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let i : Z ⟶ X be a morphism of ringed spaces in `RingedSpace.{u, u}`, U an open subset of X and V = i⁻¹U. The file constructs the restriction i|_V : Z|_V ⟶ X|_U.

## Main definitions and results

- `restrictHomBase i U` is the continuous map V ⟶ U, z ↦ i(z).
- `functor_map_restrictHomBase`: for an open W of U, the open ι_V((i|_V)⁻¹W) of Z equals i⁻¹(ι_U W); both are the points z with i(z) ∈ W. `restrictOpensIsoOfBase` packages this as an isomorphism of functors from the opens of U to the opens of Z, natural because hom types of opens are subsingletons, and `restrictOpensIso` is the same isomorphism with the base map written as the underlying map of `restrictHom i U`.
- `restrictPresheafedSpaceHom i U` is i|_V as a morphism of presheafed spaces: on sections over W it is i^♯ over ι_U W followed by restriction along `restrictOpensIsoOfBase`, defined as a composite of whiskerings so that no naturality square has to be checked. `restrictHom i U` is the corresponding morphism of ringed spaces Z|_V ⟶ X|_U.
- `restrictHom_base_coe`: the underlying map of i|_V sends z to i(z), by definition.
- `isClosedEmbedding_restrictHom`: if the underlying continuous map of i is a closed embedding, so is that of i|_V (Mathlib's `Set.restrictPreimage_isClosedEmbedding`).

## Watch for

Z|_V and X|_U are Mathlib's restrictions along the open embeddings of V and U. The commuting square i|_V ≫ ι_U = ι_V ≫ i is not stated. The module docstring also lists the formula for the map of structure sheaves of i|_V and the description of preimages of opens along it, which are not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/RingedSpace/RestrictMorphism.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 11 declarations of the source file 8 are kept. The 3 left out are not needed by the results for which the extract is made: `AlgebraicGeometry.RingedSpace.opensMap_restrictHom`, `AlgebraicGeometry.RingedSpace.restrictHom_c_app`, `AlgebraicGeometry.RingedSpace.restrictHom_hom`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
