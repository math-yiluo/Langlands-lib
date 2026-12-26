# The dual twist and the reflection attached to an orthogonal orbit

Continuation of `RootOrbit`, for a `Twist P` of a root datum with finitely many roots.

## The dual twist

`Twist.flip : Twist P.flip` is the same automorphism on the dual root datum, with
regular element `P.CoPolarization ν` (`copolarization_pairing`, `flip_pos_iff`). Under
it the orbit sums of roots and coroots are exchanged (`flip_N`, `flip_Nc`). Also
`S` is unchanged (`flip_S`, from `pairing_N_self : ⟨N a, a^∨⟩ = S a`). So statements
about coroot orbits follow from the root statements applied to `T.flip`.

## Negatives

For the index `P.reflectionPerm a a` of `-a` the module proves `per_neg`, `N_neg`,
`Nc_neg`, `S_neg` and, for `S a = 1`, `root_c_neg : root (c (-a)) = -root (c a)`.

## The reflection of an orthogonal orbit

For an index `c` with `S c = 2` the roots of the orbit of `c` are pairwise
orthogonal (`RootOrbit.S_two_orth'`). So the product `W c` of the reflections in
them (`wPerm`, `prodPerm`) acts on roots and coroots by
$$
 b \mapsto b - \sum_{i<\ell(c)} \langle b, (\sigma^i c)^\vee\rangle\, \sigma^i c
$$
(`root_W`, `coroot_W`). It commutes with `σ` (`W_σ`, `W_pow`), is an involution
(`W_W`), preserves the pairing (`pairing_W`), the period (`per_W`) and `S` (`S_W`). It
transforms orbit sums by
$$
 N(W b) = N b - \langle N b, c^\vee\rangle N c, \qquad
 N^\vee(W b) = N^\vee b - \langle c, N^\vee b\rangle N^\vee c
$$
(`N_W`, `Nc_W`), and `W c (c b) = c (W c b)` when `S b = 1` (`W_c`). This is the
element of the Weyl group fixed by the twist that realizes the reflection of the
restricted root system in Labesse §II.4.
