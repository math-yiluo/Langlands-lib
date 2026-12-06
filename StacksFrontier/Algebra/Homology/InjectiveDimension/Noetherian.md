# Testing finite injective dimension over Noetherian rings

Module `StacksFrontier.Algebra.Homology.InjectiveDimension.Noetherian`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let R be a commutative Noetherian ring, small in the module universe, and K ∈ D⁺(R) with finitely generated cohomology in every degree. For an ideal I contained in the Jacobson radical, `hasFiniteInjectiveDimension_iff_quotient_ext_vanishing` identifies finite injective dimension of K with the existence of an integer b such that Extⁱ_R(R/J, K) = 0 for every ideal J ⊇ I and every i > b. The bound is uniform over all these quotients, which are shrunk into the module universe; vanishing means that the Ext group is a subsingleton.

The reverse direction extends the vanishing to all cyclic quotients by prime filtrations and Noetherian induction on prime ideals. If a prime 𝔭 does not contain I, multiplication by an element of I ∖ 𝔭 on R/𝔭 has cokernel filtered by quotients by larger primes; the Ext sequence, finiteness of the Ext groups of K, and Nakayama's lemma then give the vanishing. The quotient Ext criterion for injective amplitude applies using the given lower cohomological bound. In a local ring one takes I to be the maximal ideal, so the only proper quotient to test is the residue field (`hasFiniteInjectiveDimension_iff_residueField_ext_vanishing`).

## Stacks Project tags

| Tag | Declaration | Note |
| --- | --- | --- |
| [0DW2](https://stacks.math.columbia.edu/tag/0DW2) | `hasFiniteInjectiveDimension_iff_quotient_ext_vanishing` |  |
| [0AVJ](https://stacks.math.columbia.edu/tag/0AVJ) | `hasFiniteInjectiveDimension_iff_residueField_ext_vanishing` |  |

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Algebra/Homology/InjectiveDimension/Noetherian.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
