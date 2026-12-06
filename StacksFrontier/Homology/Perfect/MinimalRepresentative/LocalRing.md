# Minimal free representatives over a local ring

Module `StacksFrontier.Homology.Perfect.MinimalRepresentative.LocalRing`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

`exists_unique_boundedAbove_free_complex_representing_of_datum` (the general form of [stacks 0BCC]): for a pseudo-coherent object K over a commutative local ring R and a supplied derived scalar extension D to the residue field κ, the cohomology of `D.functor.obj K` is finite-dimensional in each degree and vanishes above some b. K has a model vanishing above b whose term in degree i is free of rank `dim_κ Hⁱ(D.functor.obj K)`, and any two complexes with these terms representing K are isomorphic as complexes.

Over the field, the model with zero differential comes from lifting projective cohomology classes to cycles; `exists_zero_differential_representative` proves this more generally in an abelian category whose cohomology objects are projective. That complex is lifted to a bounded-above complex of finite stably free, here free, R-modules representing K. The comparison of two models uses K-projectivity to get a homotopy equivalence, whose components are isomorphisms after reduction and hence isomorphisms, since 1 + 𝔪 consists of units. Uniqueness here is up to isomorphism, not uniqueness of the isomorphism.

The module docstring also announces the statement for the canonical derived base change, which is not in the file.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Homology/Perfect/MinimalRepresentative/LocalRing.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 22 declarations of the source file 21 are kept. The 1 left out are not needed by the results for which the extract is made: `StacksDraft.Perfect.exists_unique_boundedAbove_free_complex_representing`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
