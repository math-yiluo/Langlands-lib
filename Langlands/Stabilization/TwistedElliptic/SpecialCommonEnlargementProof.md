# Common enlargement for two inner models

`specialCommonEnlargement` proves `SpecialCommonEnlargementStatement` from
`SpecialProjectionReduction`. In the setting of that statement, fix the
twisted inner form over a number field, two enlargements at identified special
points and a chosen inner model for each. The proof constructs one enlargement over
the first resolution, an inner model of it, and projections to both inputs.
The argument uses only the common chart and inner twisting data. The conditions
on the special points and their identification enter the comparison of spaces
elsewhere.

## The common central quotient

For each input, `Enlargement.toAdelicPair` forgets the twist. The preimage
of the auxiliary torus in the chart group is the twisted centre in both cases.
`CommonEnlargement.exists_projections` therefore applies even when the stable
subgroups and resolutions differ. It uses the product of the two auxiliary
tori and the graph of the two inverse embeddings of the twisted centre.
Each projection fixes the chart group and restricts to a split projection
on auxiliary tori.

`Enlargement.common` uses `CommonEnlargement.pair` for the first resolution.
`StableModel.center_inf_range` gives the overlap required for this pair.
`StableModel.range_le_of_isClosedSubgroup` supplies generation by the identity
component and the twisted centre. Restoring the twist of the central quotient
produces the required enlargement. Choose its inner model by
`Enlargement.nonempty_inner`.

## Descent of each projection

Write \(P,Q\) for the source and target enlargements of one projection
\(\pi:H_P\to H_Q\). Write \(Y,Z\) for their inner models, with geometric
isomorphisms \(e_Y,e_Z\) from the respective inner groups to the ambient
groups over \(\overline F\). Put \(c_P(\sigma)=j_P(u_\sigma)\) and define
\(c_Q\) likewise. Since \(\pi j_P=j_Q\), the geometric morphism
\(f=\pi_{\overline F} e_Y\) satisfies

\[
f(\sigma x)=c_Q(\sigma)\,\sigma(f(x))\,c_Q(\sigma)^{-1}.
\]

`inner_lift` uses the descent law of the target to show that
\(e_Z^{-1}f\) is Galois equivariant on geometric points. Smoothness of the
source and affineness of both groups allow `descends_of_geom_equivariant`
to descend this morphism. Thus `inner_map` obtains a rational homomorphism
\(p:Y.B\to Z.B\) with \(e_Z p_{\overline F}=\pi_{\overline F}e_Y\).
The `geometric` field records this equality of morphisms.
`inner_compatible` evaluates this identity over the geometric adele algebra
and uses naturality of extension from adelic points.

## The rational kernel and geometry

`CommonEnlargement.ambient` exhibits \(\pi\) as an fppf quotient by a
central torus \(i:K\hookrightarrow H_P\). Centrality makes conjugation by
\(c_P(\sigma)\) trivial on the image of \(i\). Applying `inner_lift` to
\(i_{\overline F}\) gives an inclusion \(k:K\to Y.B\) of the same rational
torus. `inner_central` reflects closedness and centrality from the algebraic
closure. Since \(i\) factors through the auxiliary torus, its image lies in
the enlarged stable subgroup. `jointKernel` records this containment and the
identity \(e_Y k_{\overline F}=i_{\overline F}\) together with both sequences.

`inner_quotient` base changes the ambient fppf quotient and transports it
along \(e_Y\). The equality \(k_{\overline F}=e_Y^{-1}i_{\overline F}\)
identifies the transported kernel. Applying
`RelativeRoot.IsFppfQuotient.of_baseChange_iso` with target comparison
\(e_Z\) descends both the fppf cover and the equality of subgroup functors
on all test schemes.

The torus is smooth and geometrically connected. Smoothness of the represented
kernel gives smoothness of the quasi-compact quotient map.
`connected_of_torus_kernel` identifies the scheme kernel with its torus
representative and deduces geometric connectedness of the surjective map.
The same argument applies to the auxiliary projection, using its section for
surjectivity and its kernel description on test schemes. `inner_projection`
collects these properties for each of the two projections.
