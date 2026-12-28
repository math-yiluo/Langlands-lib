# Neutral twisted centralizers and adelic endpoints

`orbitalNeutralComparison` proves
[the diagonal and translation comparisons](OrbitalNeutralComparisonStatement.md).
The proof first works over arbitrary fields of characteristic zero and then
projects the adelic identities to the finite and real completions.

## Field extension

Write $A_y=\operatorname{Int}(y)\circ a$ for the twisted adjoint automorphism
of a connected reductive group $H$ and $C_y$ for its full fixed group.
`OrbitalSign.full_represents_baseChange` uses
`FiniteOrderFixed.endomorphismFixedSubgroup_baseChange`, which applies to
any endomorphism, to show that $(C_y)_K$ represents the fixed subgroup of
$(A_y)_K$. Formation of the inner automorphism commutes with base change,
and `rationalExtend_eq_baseChangeBasePoint` identifies the two descriptions
of $y_K$. Hence $(A_y)_K=A_{y_K}$ for the extended twist.

Uniqueness of the representative gives an isomorphism $(C_y)_K\simeq C_{y_K}$.
`OrbitalSign.neutral_baseChange` composes `IdentityComponent.baseChangeIso`
with the isomorphism induced by this comparison on identity components.
The full fixed groups are smooth and affine here by `Centralizer.fullSmooth`
and `Centralizer.fullAffine`.

## Translation

For $z=x^{-1}ya(x)$, `adjointAt_conj` gives
$\operatorname{Int}(x)\circ A_z=A_y\circ\operatorname{Int}(x)$.
Transporting the representative of the fixed subgroup by the inverse of
$\operatorname{Int}(x)$ thus gives a representative for $A_z$ by
`fixed_comap_inv`. Uniqueness and `IdentityComponent.mapIso` give the
isomorphism $C_y^\circ\simeq C_z^\circ$ in `OrbitalSign.neutral_conj`.

For a right translation by $g$ of an adelic coset, take a local section $x$
over the fppf cover in `AdelicCoset.localSection`. The translated coset has
section $xg$ there. Applying the two endpoint equations after pullback gives

$$
(xg)^{-1}pθ(xg)=g^{-1}(x^{-1}pθ(x))θ(g).
$$

The covering morphism is an epimorphism. Cancelling it yields
$δ'=g^{-1}δθ(g)$ over the adeles in `OrbitalSign.endpoint_translate`.
This argument uses only the supplied endpoints and translation law.

## Projection to a completion

For any $F$-algebra map $φ$ from the adeles to a field $K$, apply
`Lie.affineMap` and the inverse of `baseChangeCoeffEquiv` to interpret a
projected point as a rational point over $K$. For the diagonal, the composite
$F\to\mathbb A_F\to K$ is the structure map, so `projected_adelicPoint`
identifies this point with `rationalExtend`. For the translation formula,
`projected_conjugate` uses multiplicativity and `baseChangeCoeffEquiv_map`
to pass $θ$ through the projection. The two field comparisons now apply.
Taking $φ$ to be `adeleProjection` at a finite or real place proves the two
assertions.

## Reductivity under a geometric hypothesis

The same fixed subgroup calculation gives a separate implication,
`neutralReductive_of_quasiSemisimpleFixed`. Assume
[the geometric fixed subgroup theorem](../../GroupScheme/QuasiSemisimpleFixedStatement.md).
The Borel pair in `IsQuasiSemisimple` is preserved by the extended twisted
adjoint over an algebraic closure. Apply the geometric theorem to the base
change of the original closed representative. Its identity component is
connected reductive. Transport this conclusion across
`IdentityComponent.baseChangeIso` and descend by
`IsConnectedReductive.of_fieldExtension` to obtain
[neutral reductivity](NeutralReductiveStatement.md). This implication is
independent of the two adelic comparisons proved above.
