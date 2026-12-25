# Components of a parameter centralizer

`parameterImage` proves `ParameterImageStatement` from the matrix and
quotient definitions in `ParameterImage`. The argument is elementary; each
conjunct of the statement is a separate lemma in the namespace
`ParameterImage`.

The fixed centre lies in the dual group and commutes with each element of
the L-group. Apply this commutation to the element of the L-group supplied
by `overWeil` and take first coordinates; this gives the inclusion of
`fixedG L.untwisted` in `centralizer`.
Every element of the centralizer commutes in particular with the image of
$(1,-I)$, which gives centrality of `distinguished` (`distinguished_central`).
The square of $(1,-I)$ is the identity. Mapping this equality first by
the parameter and then by the quotient map gives $s_\psi^2=1$ (`s_sq`).
For a generic parameter, triviality on the second factor already gives
$\psi(1,-I)=1$ in matrix coordinates, so `distinguished` is the identity
and $s_\psi=1$ (`s_eq_one`).

Fix a twisted representative $y$. For another representative $x$, the
product $(x\theta^{-1})(y\theta^{-1})^{-1}=xy^{-1}$ belongs to the dual
group and centralizes the parameter. Conversely, if $xy^{-1}$ lies in the
ordinary centralizer, then $x\theta^{-1}=(xy^{-1})(y\theta^{-1})$ lies in the
dual group and $x=(xy^{-1})y$ centralizes the parameter. This proves
`mem_twisted_iff`.

For `presentation`, let $d$ be the given surjection to a commutative group
$X$ and $Z$ the subgroup `scalars`. Compose $d$ with the projection to
$X/d(Z)$. The composite is surjective and its kernel is
$d^{-1}(d(Z))=Z\vee\ker d$, by `Subgroup.comap_map_eq`. The hypothesis
on $\ker d$ identifies this join with `componentKernel`. Transport the
quotient along that equality (`QuotientGroup.quotientMulEquivOfEq`) and
apply the first isomorphism theorem
(`QuotientGroup.quotientKerEquivOfSurjective`). Both equivalences act on
representatives by definition, so the asserted formula for the image of
`proj x` holds by `rfl`.
