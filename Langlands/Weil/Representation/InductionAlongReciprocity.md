# Frobenius reciprocity for induction along an injective homomorphism

Module `Langlands.Weil.Representation.InductionAlongReciprocity`, namespace
`Langlands.FiniteRepresentation`.

## Setting

`ι : H →* G` is an injective group homomorphism whose range has finite index, `K` a field.
The Library's induced representation `induceAlong ι hι A`
(`Langlands.WeilDeligne.InductionAlong`) of a finite-dimensional representation `A` of `H` is
Mathlib's coinduction on the range of `ι`: its elements are functions `f : G → A` with
`f (ι h * x) = h • f x`, and `G` acts by right translation, `(g • f) x = f (x * g)`. The
representations `V` of `G` and `A` of `H` below have the same carrier universe `max uG uV`, so that
`V`, `A`, their restrictions and the induced representation are objects of the categories
`FiniteRepresentation`, whose morphisms are linear intertwiners.

## Definitions

- `induceAlongFun ι hι f : G → A`: the function underlying an element `f` of
  `induceAlong ι hι A`.
- `induceAlongEvalLinear ι hι A`: evaluation at the identity, `f ↦ f 1`, as a linear map.
- `induceAlongEval ι hι A : (restrictFunctor ι).obj (induceAlong ι hι A) ⟶ A`: evaluation at the
  identity, as an `H`-equivariant map.
- `induceAlongLiftLinear ψ` and `induceAlongLift ψ : V ⟶ induceAlong ι hι A`, for an
  `H`-equivariant map `ψ : (restrictFunctor ι).obj V ⟶ A`: the `G`-equivariant map
  `v ↦ (x ↦ ψ (x • v))`.

## Statements

- `induceAlongFun_mul`: `f (ι h * x) = h • f x`.
- `induceAlongFun_representation`: `(g • f) x = f (x * g)`.
- `induceAlongFun_injective`: an element is determined by its function.
- `induceAlongFun_one_mul`: `f (1 * ι h) = h • f 1`, the equivariance of evaluation at the
  identity.
- `induceAlongEval_apply`, `induceAlongFun_induceAlongLift`: the two constructions on elements.
- `restrict_induceAlongLift_comp_eval`: the restriction of `induceAlongLift ψ` followed by
  `induceAlongEval` is `ψ`.
- `induceAlong_hom_ext`: two `G`-equivariant maps `χ, χ' : V ⟶ induceAlong ι hι A` whose
  restrictions followed by `induceAlongEval` agree are equal.
- `induceAlongLift_restrict_comp_eval`: every `χ : V ⟶ induceAlong ι hι A` is the lift of its
  restriction followed by `induceAlongEval`.

Together, `χ ↦ (restriction of χ) ≫ induceAlongEval` and `ψ ↦ induceAlongLift ψ` are inverse
bijections between `G`-equivariant maps `V ⟶ induceAlong ι hι A` and `H`-equivariant maps from
the restriction of `V` to `A`: Frobenius reciprocity in the form adapted to coinduction. For a
subgroup of finite index, induction and coinduction agree, and this is the reciprocity of
Serre, *Linear Representations of Finite Groups* (`serre-1977-linear-representations`), §7.1
(induced representations) and §7.2 (the reciprocity formula), written for homomorphism spaces.

## Proofs

- Evaluation at the identity is equivariant: `f (1 * ι h) = f (ι h * 1) = h • f 1` by the
  defining property of the functions.
- The lift `v ↦ (x ↦ ψ (x • v))` lands in the induced representation because
  `ψ (ι h x • v) = h • ψ (x • v)` (equivariance of `ψ`), and it is equivariant because
  `ψ (x • (g • v)) = ψ ((x * g) • v)`; it is a linear map as a corestriction of a product of
  linear maps.
- Lift followed by evaluation: `ψ (1 • v) = ψ v`.
- Uniqueness: for `χ` equivariant, `χ(v) x = (x • χ(v)) 1 = χ(x • v) 1`, so `χ` is determined by
  its restriction followed by evaluation at the identity.
