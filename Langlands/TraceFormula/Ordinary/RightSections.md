# Right invariance and adjoints on induced sections

Arthur, *A stable trace formula I*, §3, pp. 48–49 uses the adelic test
$f\times u^V$ to pass to unramified vectors away from $V$. Here $f$ is a
level test, so that a norm-one lift exists. The outside unit is the
inverse central character on central translates of the outside compact
subgroup, equal to one on the subgroup and zero off its central saturation.
Right multiplication by $k$ in this subgroup fixes the component at $V$
and preserves the outside unit by bi-invariance. Thus `adelic_right` and
`project_lift_right` give right invariance of the **projection** of the
chosen lift.

For a compactly supported function $g$ on the norm-one group put
$R_k g(x)=g(xk)$. This commutes with central projection, which integrates
$g(zx)\zeta(z)$ against the specified right-invariant central measure.
On sections with central character $\zeta$, equal projections give equal
integrated operators by `InducingSections.action_eq`, using compatibility
of the group Haar, central and quotient measures. Right translation by a
member of a compact subgroup preserves the group Haar measure. Hence
changing variables in the integral gives
$$
 T(g)\rho(k)=T(R_k g)\rho(k)=T(g)
$$
whenever the projection is right $k$-invariant. This is `action_right`.

`SectionFamily.fixed_right` applies this equality to the level action
on each selected inducing label and relative twist. Pairing against an
arbitrary vector and using unitarity to move $\rho(k)$ to the other side
as $\rho(k^{-1})$ gives `fixed_adjoint`. Together with `SectionFamily.fixed`
this places the ranges of the action and its adjoint in the outside fixed
subspace.
