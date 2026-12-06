# Pseudo-coherence of complexes of modules on a ringed space

Module `StacksFrontier.Topology.Sheaves.Cohomology.PseudoCoherence.Defs`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a ringed space and `OXMod X` the category of sheaves of modules over its structure sheaf. Except for the restriction functor, the space, its rings and the module sections share one universe u.

## Main definitions

- `restrictModules X U` restricts sheaves of 𝒪_X-modules to the open subspace U, as the pushforward along the functor on opens of the open embedding; an instance says that it preserves zero morphisms. `restrictComplex E U` applies it to a ℤ-indexed cochain complex E.
- `IsPseudoCoherentComplexFrom E m`: every point x has an open neighbourhood U and a strictly perfect complex P on U (`IsStrictlyPerfect`: bounded, with terms direct summands of finite free modules) with a map α : P → E|_U such that Hʲ(α) is an isomorphism for j > m and Hᵐ(α) is an epimorphism. `IsPseudoCoherentComplex E` asks this for every m ∈ ℤ.
- For an object E of the derived category, `IsPseudoCoherentFrom E m` and `IsPseudoCoherent E` ask for a complex K with Q(K) ≅ E that is m-pseudo-coherent, respectively pseudo-coherent.
- `sheafOfModulesEquivRestrict X U` is the equivalence between sheaves of modules over the restriction of the structure sheaf to the slice site over U and `OXMod` of the open subspace U.

## Main results

`exists_local_lift_homotopy` (Tag 08C8): let α : E → F and f : G → F be maps of complexes of 𝒪_X-modules and a ∈ ℤ, with E strictly perfect and Eʲ = 0 for j < a, and with Hʲ(f) an isomorphism for j > a and an epimorphism for j = a. Then every point has an open neighbourhood U and a map β : E|_U → G|_U such that β ≫ f|_U is homotopic to α|_U; here restriction is the functor `overFunctor` to modules on the slice site over U. The mapping cone of f has zero cohomology in degrees ≥ a, so α followed by the inclusion into the cone is locally null-homotopic by a lemma of an imported file, and the distinguished triangle of the cone in the homotopy category gives β.

`mapHomologicalComplexHomologyIso`: an exact additive functor commutes with the homology of complexes of any shape.

## Watch for

Pseudo-coherence of an object of the derived category is the existence of one representative with the property. The module docstring also lists the local realisation of derived-category maps out of a strictly perfect complex by chain maps, which is not in the file. It cites Tags 08CB and 08CC.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [08C8](https://stacks.math.columbia.edu/tag/08C8) | `exists_local_lift_homotopy` |  |

## References to EGA and SGA

| Source | Place | Declaration | Note |
| --- | --- | --- | --- |
| SGA | 6 I 4.2 | `exists_local_lift_homotopy` | ringed space case |
| SGA | 6 I 4.1 | `exists_local_lift_homotopy` | special case |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/PseudoCoherence/Defs.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 12 declarations of the source file 10 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.PseudoCoherence.DerivedCharacterization.exists_local_chain_map`, `Stacks.PseudoCoherence.DerivedCharacterization.map_property_iff_of_iso`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
- The import of the library's own attribute modules is replaced by `Mathlib.Tactic.CrossRefAttribute`.
- 2 references to EGA and SGA, written in the source as attributes of that library, are taken out of the Lean text and listed above.
