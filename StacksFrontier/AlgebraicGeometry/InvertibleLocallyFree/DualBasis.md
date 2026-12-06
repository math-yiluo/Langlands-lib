# The dual basis of a rank-one trivialization

Module `StacksFrontier.AlgebraicGeometry.InvertibleLocallyFree.DualBasis`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let 𝒪 be a presheaf of commutative rings on a site (C, J) whose underlying presheaf of rings is a sheaf, with rings and modules in the universe `max u v` of the site. For a sheaf of modules L and a trivialization φ : `L.over U ≅` the structure sheaf restricted to U, the file builds a rank-one dual basis of L over U.

`app_inv_app_hom` and `app_hom_app_inv` say that the components of an isomorphism of sheaves of modules on the slice site are mutually inverse, and `toTerm V` is the morphism from an object V of C/U to the terminal object. `basisSection φ` is the section of L over U given by the preimage of 1 under φ, and `lamOfIso φ` is φ itself, read as a section over U of the dual sheaf `dualSheaf 𝒪 h𝒪 L`; `dualApp_lamOfIso` says that it evaluates at V as the component of φ at V. By naturality of φ⁻¹, `resSection_basisSection` shows that the basis section restricts at each V to the preimage of 1 there. By linearity, `inv_app_eq_smul` gives φ⁻¹(c) = c • φ⁻¹(1), so `span_basisSection` writes every section g as φ(g) times the restricted basis section. Together with φ(φ⁻¹(1)) = 1, these are the fields of `dualBasisOneOfIso φ : DualBasisOne 𝒪 h𝒪 L U`.

`stacksIsInvertible_iff_isInvertible` shows that `Stacks.SheafOfModules.IsInvertible` and `AlgebraicGeometry.SheafOfModules.IsInvertible` are equivalent: the two classes have the same body, so a witness of one is reassembled into a witness of the other.

Clause 1 of Tag 0B8M, that a sheaf of modules finite locally free of rank one is invertible, announced in the module docstring, is not in this file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/AlgebraicGeometry/InvertibleLocallyFree/DualBasis.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 13 declarations of the source file 12 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.InvertibleLocallyFree.isInvertible_of_isFiniteLocallyFreeOfRank_one`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
