# Constructing the connected enlargement of a rational pair

`adelicEnlargementReduction` proves
[`AdelicEnlargementReductionStatement`](AdelicEnlargementReduction.md).
It assumes `StableIdentityReductiveStatement` and uses it at the given
quasi-semisimple rational point to obtain reductivity of $I^\circ$, where
$I$ is the stable centralizer. The argument works directly with the original
ambient group $G$ over the number field.

## The subgroup hypotheses

Write $Z_L$ for the twisted centre, the subgroup of $Z(G)$ fixed by $\theta$.
`Centralizer.center_inf_stable` identifies $Z(G)\cap I$ with $Z_L$.
Indeed, $Z_L$ lies in $I$ by `twistedCenter_le_stable`. Conversely every
point of $I$ is fixed by $\operatorname{Int}(p)\circ\theta$ by `stable_le_full`.
On central points this fixed-point condition is equivalent to being fixed
by $\theta$ (`mem_fixed_iff_of_mem_center`). These tests apply on every
scheme over the base.

The generation hypothesis says that every closed subgroup containing
$I^\circ$ and $Z_L$ contains $I$. By `range_identityComponent_full_le`,
$I^\circ$ contains the identity component of the full fixed-point group.
Thus `range_stableι_le` gives the required inclusion.

## The quotient and its subgroups

`AdelicPair.nonempty_of_generation` applies the construction of
[`enlargement_nonempty`](CentralEnlargement.md) to any closed subgroup with
these overlap and generation properties and with reductive identity component.
It uses `CentralTorusQuotient.nonempty` to embed $Z_L$ in a torus $Z$ and form
$H=(G\times Z)/Z_L$ with the antidiagonal embedding. The quotient provides
closed embeddings $j$ and $z$ of the factors with the prescribed overlap,
centrality of $z$, and the fppf product map.

Take $A$ to be the image of $I^\circ\times Z$ in $H$ (`subImage`).
`subImage_reductive` gives connected reductivity. The preimage of $A$ under
$j$ is closed and contains $I^\circ$ and $Z_L$, so generation gives one
inclusion. For the other, `comap_j_eq` uses that $I$ contains both
$I^\circ$ and $Z_L$. This computes the preimage as $I$ without requiring
that every point of $A$ lifts to a point of the product over its test scheme.

## The tori

For a resolution $R$, let $T_0$ denote its maximal torus of $G$.
`exists_maximalTorus_identityComponent_le` gives a maximal torus $S_0$ of
$I^\circ$ mapping into $T_0$. The images of $T_0\times Z$ and $S_0\times Z$
give the enlarged maximal torus $T$ and the torus $S$ inside it.
`torusImage_comap_j` computes the restriction of $T$, and `range_sImageι`
identifies $S$ with the preimage of $A$ in $T$.

The kernel of $R.v:T_0\to V$ is the preimage of $I$ by
`comap_toralCentralizer_eq` and the quotient field of the resolution.
In particular it contains the copy of $Z_L$ in $T_0$. Thus the map on the
first factor of $T_0\times Z$ kills the kernel of the projection to $T$
(`kernel_torusImageπ_comp`). The resulting `torusV` restricts to $R.v$.
Its flatness, local finite presentation and surjectivity follow from
`torusV_flat_lfp` and `torusV_surjective`, and `range_kernel_torusV`
identifies its kernel with $S$. This supplies the quotient by the intersection
torus with the original target $V$.
