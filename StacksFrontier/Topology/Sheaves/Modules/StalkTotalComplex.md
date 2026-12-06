# The stalk functor on sheaves of modules commutes with total complexes

Module `StacksFrontier.Topology.Sheaves.Modules.StalkTotalComplex`, an extract of the file of the same path of the Lean library AxiomMath/Stacks. The origin of the file and what the extract leaves out are given at the end of this page.

Let 𝒪 be a sheaf of rings on a topological space X, everything in one universe u, and x ∈ X. Write Kₓ for the complex of 𝒪ₓ-modules obtained from a complex K of sheaves of 𝒪-modules by taking stalks at x degreewise. The file shows that taking stalks carries the total complex of a bifunctor to the total complex of a comparable bifunctor on stalks.

## Main results

- `stalkFunctor_preservesAntidiagonalCoproducts 𝒪 x n`: for n ∈ ℤ, the stalk functor preserves coproducts indexed by the antidiagonal {(p, q) ∈ ℤ × ℤ : p + q = n}, the coproducts that form the degree n term of a total complex. It follows from preservation of colimits indexed in `Type 0` (Tag 01AH); it is a lemma, not an instance.
- `stalkTotalComplexIso`: let F be a bifunctor on sheaves of 𝒪-modules and F' a bifunctor on 𝒪ₓ-modules, both preserving zero morphisms in each variable, and let ε be a family of isomorphisms F(M, N)ₓ ≅ F'(Mₓ, Nₓ) satisfying the two naturality squares, in M and in N. Then for cochain complexes K and L indexed by ℤ for which the relevant total complexes exist, there is an isomorphism Tot(F(K, L))ₓ ≅ Tot(F'(Kₓ, Lₓ)). It is the general comparison `Functor.mapBifunctorTotalIso` of an imported file, applied to the stalk functor with the previous lemma as hypothesis.

## Watch for

The hypotheses ask for the total complexes Tot(F(K, L)), Tot(F'(Kₓ, Lₓ)) and that of the stalkwise bicomplex of F(K, L) to exist; they are not derived. The bifunctors F, F' and the comparison ε are left as arguments rather than fixed to tensor products: the stalk of a tensor product of sheaves of modules is naturally compared over the stalk of the structure sheaf taken in commutative rings, while the stalk functor works over the stalk taken in rings, and the docstring says that the transport between the two is done in `StacksFrontier.Topology.Sheaves.Cohomology.KFlat.StalkCriterion`. This identification is what the stalk criterion for K-flatness (Tag 06YB) rests on.

## Origin of the file

Extracted from the Lean library AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit `c496df0d9beea9deaeabcea8492605f9a0a2313b`, file `StacksFrontier/Topology/Sheaves/Modules/StalkTotalComplex.lean`. That library is distributed under the Apache License, Version 2.0; its licence text is kept with the Library's licences.

Changes made in the extract:

- Every declaration of the source file is kept.
- The import lines are those that the kept text needs.
- The library's Lean options that differ from Lean's defaults are set at the top of the file (`autoImplicit false`, `maxSynthPendingDepth 3`).
