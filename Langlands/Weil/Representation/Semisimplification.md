# Semisimplification of continuous finite-dimensional representations

The module `Langlands.Weil.Representation.Semisimplification` proves that every continuous
finite-dimensional representation has a continuous semisimple representation of the same
dimension with the same characteristic polynomials. The proof is linear algebra: the
semisimple representation is the direct sum of the Jordan–Hölder factors, built by induction
on the dimension.

## Main theorem

`Langlands.FiniteRepresentation.exists_semisimplification`. The data are:

- a monoid `G` with an arbitrary topology;
- a field `L` with an arbitrary topology;
- a representation `A : FiniteRepresentation L G`, that is, a representation of `G` on a
  finite-dimensional `L`-vector space;
- the hypothesis that `g ↦ A(g)` is continuous for the module topology (Mathlib's
  `moduleTopology`) of `L` on the endomorphisms of the carrier of `A`.

The conclusion: there is `B : FiniteRepresentation L G`, with carrier in the same universe as
that of `A`, such that

1. `g ↦ B(g)` is continuous for the module topology on the endomorphisms of the carrier of `B`;
2. `B` is semisimple in Mathlib's sense `Representation.IsSemisimpleRepresentation`: every
   subrepresentation has a complementary subrepresentation;
3. `B.rank = A.rank`, where `rank` is the dimension over `L`;
4. `B(g)` and `A(g)` have the same characteristic polynomial for every `g` in `G`;
5. `B(g) = 1` for every `g` with `A(g) = 1`.

The continuity hypothesis is written out rather than named. The three continuity predicates
`FiniteRepresentation.IsContinuous` (complex coefficients, module
`Langlands.Weil.Representation.Predicates`), `GaloisRepresentation.IsContinuous` (absolute Galois
groups, module `Langlands.Galois.CoefficientRepresentation`) and
`Henniart.LocalNumerical.IsLadicContinuous` (coefficients `ℚ̄_ℓ`, module
`Langlands.Correspondence.HenniartLadicClasses`) are each defined as this condition, so the
theorem applies to them directly.

Neither continuity of the multiplication of `G` nor any compatibility of the topology of `L`
with its ring structure is used. Dimension zero is allowed.

## Auxiliary results

- `charpoly_eq_charpoly_restrict_mul_charpoly_mapQ`: over a commutative ring `R`, let `V` be
  free of finite rank and `W` a submodule such that `W` is free of finite rank and `V ⧸ W` is
  free. If an endomorphism `e` of `V` maps `W` into itself, the characteristic polynomial of
  `e` is the product of the characteristic polynomial of the restriction of `e` to `W` and that
  of the map induced by `e` on `V ⧸ W`.
- `isSemisimpleRepresentation_of_forall`: over a field, a representation whose only
  subrepresentations are `⊥` and `⊤` is semisimple. This covers the zero representation and the
  irreducible ones.
- `isSemisimpleRepresentation_prod`: over a field, the direct sum (Mathlib's
  `Representation.prod`) of two semisimple representations is semisimple.
- `continuous_comp_comp`: for any topological space `G`, if `g ↦ ρ(g)` is continuous from `G` to
  the endomorphisms of an `L`-vector space `V` with the module topology, then for fixed linear
  maps `i : X → V` and `p : V → Y` the map `g ↦ p ∘ ρ(g) ∘ i` is continuous for the module
  topology on the linear maps `X → Y`.

## Proof

**Characteristic polynomials.** Mathlib's `Module.Basis.sumQuot` combines a basis of `W` with
lifts of a basis of `V ⧸ W` into a basis of `V`. In this basis the matrix of `e` is block upper
triangular, with the matrix of the restriction of `e` to `W` and the matrix of the induced map on
`V ⧸ W` as diagonal blocks. This matrix identity and its proof are adapted from the proof of
Mathlib's `LinearMap.det_eq_det_mul_det` (`Mathlib/LinearAlgebra/Determinant.lean`, commit
56a005855ea17e0b0958f73ec801ae140b0a1679, Apache License 2.0); the Lean file carries the
upstream copyright notice and the modification notice. `Matrix.charpoly_fromBlocks_zero₂₁` then
gives the product formula for characteristic polynomials.

**Semisimplicity.** If every subrepresentation is `⊥` or `⊤`, then `⊥` and `⊤` are complements
of each other. For the direct sum, Mathlib's
`isSemisimpleRepresentation_iff_isSemisimpleModule_asModule` turns semisimplicity of a
representation into semisimplicity of the corresponding module over the monoid algebra `L[G]`.
The two inclusions into the direct sum are `L[G]`-linear (`IntertwiningMap.inl`,
`IntertwiningMap.inr` and `IntertwiningMap.equivLinearMapAsModule`). Their ranges are semisimple
as images of semisimple modules and together span the direct sum, so the direct sum is
semisimple by `IsSemisimpleModule.sup`.

**Continuity.** The map `T ↦ p ∘ T ∘ i` is `L`-linear. Mathlib's
`IsModuleTopology.continuous_of_linearMap` makes it continuous for the module topologies, and
composing it with `ρ` gives `continuous_comp_comp`.

**Main theorem.** The proof is by strong induction on the dimension `n` of `A`.

If every subrepresentation of `A` is `⊥` or `⊤`, then `B = A`.

Otherwise choose a subrepresentation `S` different from `⊥` and from `⊤`. Let `A_S` be the
action on `S` (Mathlib's `Subrepresentation.toRepresentation`) and `A_Q` the action on the
quotient by `S` (Mathlib's `Subrepresentation.quotient`).

- *Dimensions.* Since `S ≠ ⊤`, the dimension of `S` is less than `n`. Since `S ≠ ⊥`, the
  dimension of the quotient, which is `n` minus that of `S`, is less than `n`.
- *Continuity of the pieces.* Choose a linear left inverse `p` of the inclusion `S → V` and a
  linear right inverse `s` of the quotient map `q : V → V ⧸ S`. Then `A_S(g) = p ∘ A(g) ∘ incl`
  and `A_Q(g) = q ∘ A(g) ∘ s`, so both are continuous by `continuous_comp_comp`. The maps `p`
  and `s` need not commute with the action of `G`.
- *Induction.* The induction hypothesis gives representations `B_S` and `B_Q` for `A_S` and
  `A_Q`. Then `B` is their direct sum `B_S × B_Q`.
- *Properties of `B`.*
  - `B` is continuous, because
    `B(g) = inl ∘ B_S(g) ∘ fst + inr ∘ B_Q(g) ∘ snd`. Each summand is continuous by
    `continuous_comp_comp`, and addition is continuous for the module topology.
  - `B` is semisimple by `isSemisimpleRepresentation_prod`.
  - Its dimension is the sum of those of `S` and of the quotient, which is `n`.
  - By Mathlib's `LinearMap.charpoly_prodMap`, the characteristic polynomial of `B(g)` is the
    product of those of `B_S(g)` and `B_Q(g)`. By the induction hypothesis these are those of
    `A_S(g)` and `A_Q(g)`, and their product is the characteristic polynomial of `A(g)` by
    `charpoly_eq_charpoly_restrict_mul_charpoly_mapQ`.
  - If `A(g) = 1`, then `A_S(g)` and `A_Q(g)` are identities. So `B_S(g)` and `B_Q(g)` are
    identities by the induction hypothesis, and hence so is `B(g)`.

Unwinding the induction, `B` is the direct sum of the successive quotients of a composition
series of `A`. The theorem asserts only the five properties above.
