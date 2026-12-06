# Realizations of the internal Hom complex on a ringed space

Module `StacksFrontier.Topology.Sheaves.Cohomology.InternalHom.Defs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let Rc be a sheaf of commutative rings on a space X in `TopCat.{u}`; `StructureSheafModules Rc` is the category of modules over its underlying sheaf of rings. For a complex K of such modules and an open U, `restrictComplex` restricts K to the slice site over U, and `sectionComplex` is the complex of abelian groups of its sections over U.

The file fixes the vocabulary for the internal Hom complex SheafHom•(K, I) and constructs nothing:

- `SheafHomComplex Rc K I` is a realization of it: a complex `obj` of modules with isomorphisms `sectionsIso U` from its complex of sections over U to the Hom complex Hom•(K|_U, I|_U) of the restrictions, compatible with restriction to smaller opens (`restrict_natural`) and with the action of 𝒪_X(U) (`smul_natural`). Both compatibilities are stated on elements, by evaluating cochains at smaller opens W.
- `SheafHomComplex.IsInducedMap g f H H' h` says that a morphism h of realizations, for g : K' ⟶ K and f : I' ⟶ I, sends a cochain z to g ≫ z ≫ f on sections over every open.
- `SheafHomComplexConstruction Rc` bundles a realization for every pair of complexes with maps `map g f` that are induced in this sense and satisfy `map_id` and `map_comp`.

Restriction to an open is restriction to the slice site Opens X / U (`SheafOfModules.overFunctor`), not to the open subspace; on the slice site a section of the internal Hom over U is literally a morphism of sheaves of modules. Two local instances record that restriction and sections over U preserve zero morphisms.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 22 declarations of the source file 21 are kept. The 1 left out are not needed by the results for which the extract is made: `Stacks.SheafOfModules.sectionAbelianFunctor`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
