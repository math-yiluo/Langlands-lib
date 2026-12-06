# Sections near a subset compared with sections of the restriction, at general coefficients

Module `StacksFrontier.Topology.Sheaves.Cohomology.CompactSubset.SubsetSectionsOfCoeff`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let X be a topological space in `TopCat.{v}`, Z ⊆ X any subset, and F a sheaf on X with values in a concrete category C whose morphisms and underlying types live in universe v. C has limits and colimits, and its forgetful functor preserves limits and filtered colimits and reflects isomorphisms. Write F|_Z for the inverse image `TopCat.Sheaf.pullback C (subsetInclusion X Z)` of F along the inclusion.

## Main definitions and results

- `neighborhoodSections F Z`: the diagram U ↦ F(U) on the opposite of `OpenNhdsSet Z`, the open neighbourhoods of Z. `top_le_map_openNhdsSet` records that Z lies in the preimage of each of them.
- `subsetSectionsMap F Z`: the comparison colim_{U ⊇ Z open} F(U) → Γ(Z, F|_Z), sending the class of s ∈ F(U) to the section of F|_Z that s induces, its `ambientSection` (`subsetSectionsMap_ι`).
- `exists_colimit_ι_neighborhoodSections`: every element of the colimit is the class of a section on some neighbourhood; only colimits in C and preservation of filtered colimits are used. `colimit_ι_neighborhoodSections_map`: a section and its restriction to a smaller neighbourhood have the same class.
- `injective_subsetSectionsMap`: the comparison is injective, with no hypothesis on Z or X.
- `exists_ambient_repr_of_subset`: let σ be a section of F|_Z over an open W of Z and z ∈ W. There are an open N of X containing z, with N ∩ Z ⊆ W, and a ∈ F(N) such that at every w ∈ N ∩ Z the germ of a, mapped by `ambientStalkHom` to the stalk of F|_Z at w, is the germ of σ.

## Proofs

Injectivity: if s ∈ F(U) and t ∈ F(V) induce the same section of F|_Z, then at each x ∈ Z the images of their germs under `ambientStalkHom` are germs of that one section (`germ_ambientSection`). Since `ambientStalkHom` is injective, the germs of s and t agree at every point of Z, and `exists_opens_restrict_eq_of_germ_eqOn` gives a neighbourhood of Z on which s = t.

Local representation: the germ of σ at z is the germ of the section induced by some a₀ ∈ F(N₀) (`exists_ambientSection_germ`); the induced section and σ then agree on an open W₀ ∋ z of Z, which is Z ∩ O for an open O of X, and N = N₀ ∩ O with a the restriction of a₀.

## Watch for

The module docstring also announces that the comparison is surjective, hence an isomorphism, when Z is quasi-compact and its distinct points have disjoint open neighbourhoods in X; the file proves neither.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/CompactSubset/SubsetSectionsOfCoeff.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 10 declarations of the source file 8 are kept. The 2 left out are not needed by the results for which the extract is made: `Stacks.Topology.isIso_subsetSectionsMap`, `Stacks.Topology.surjective_subsetSectionsMap`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
