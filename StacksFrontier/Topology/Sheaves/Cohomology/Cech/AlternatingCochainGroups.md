# Ordered and alternating Čech cochains

Module `StacksFrontier.Topology.Sheaves.Cohomology.Cech.AlternatingCochainGroups`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

For a family of opens U : I → Opens X of a topological space and a presheaf of abelian groups ℱ on X, sorting index tuples identifies the ordered Čech cochains with the alternating ones, compatibly with the differentials. The family need not be a covering.

## Main definitions and results

In `CechCochains`, `inter` is the intersection U_{i₀…i_p} of the opens of a tuple, and `Cochain U ℱ p` is the product of the groups ℱ(U_{i₀…i_p}) over all tuples i : Fin (p + 1) → I. `cechD` is the Čech differential, the signed sum of the restrictions of the values at the tuples with one index omitted, and `cechD_cechD` proves d ∘ d = 0. `IsAlternating` asks that a cochain vanish on tuples with a repeated index and change sign when two distinct positions are swapped, `permIso` transporting sections along U_{i∘σ} = U_i. These cochains form `alternatingSubgroup`, and `cechD_mem_alternating` shows that d maps it into itself. None of this uses an order on I.

For a linearly ordered I, `OrdCochain` is the product over strictly increasing tuples (`OrdIndex`), with differential `ordD` and `ordD_ordD` proving d ∘ d = 0. The homomorphism `c` sends an ordered cochain s to the cochain whose value at a tuple i of distinct indices is sgn(σ) times the value of s at the sorted tuple i ∘ σ, with σ = `Tuple.sort i`, and whose value at a tuple with a repeat is 0. `pi` restricts a cochain to increasing tuples. `pi_c` gives π ∘ c = id, `c_isAlternating` that c s is alternating, and `c_pi_of_isAlternating` that c(π t) = t for alternating t. `cAddEquiv` packages these as an additive equivalence `OrdCochain U ℱ p ≃+ alternatingSubgroup U ℱ p` in each degree, and `c_chainMap` proves c ∘ ordD = cechD ∘ c.

In d ∘ d the double sum cancels in pairs given by the two orders of deleting two positions. `alt_perm` shows that an alternating cochain satisfies s(i ∘ σ) = sgn(σ)·s(i), after transport, for every permutation σ, by induction on transpositions; this gives the formula for c ∘ π. The sign identity `cechD_face_perm` for a permutation composed with a face map proves that d preserves alternating cochains, after which the chain-map identity is checked on increasing tuples, where `c_on_ord` evaluates c s as s.

## Watch for

- Vanishing on repeated indices is a separate condition in `IsAlternating`; the sign rule alone does not give it when the section groups have 2-torsion.
- The docstrings of `cAddEquiv` and `c_chainMap` refer to an isomorphism of cochain complexes assembled from the two; it is not in this file.

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [01FG](https://stacks.math.columbia.edu/tag/01FG) | `alternatingSubgroup` | the group `Č_alt^p(𝒰, ℱ)` of alternating cochains |
| [01FJ](https://stacks.math.columbia.edu/tag/01FJ) | `cAddEquiv` | the degreewise isomorphism |
| [01FG](https://stacks.math.columbia.edu/tag/01FG) | `cechD_mem_alternating` | `d` maps `Č_alt^p` into `Č_alt^{p+1}`, the verification the source omits |
| [01FJ](https://stacks.math.columbia.edu/tag/01FJ) | `c_chainMap` | c is a morphism of complexes |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Cohomology/Cech/AlternatingCochainGroups.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Of the 48 declarations of the source file 47 are kept. The 1 left out are not needed by the results for which the extract is made: `CechCochains.c_injective`.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
