# Weighted norms under rational transport

For `X.Transport Y τ` the assertion identifies the adelic unipotent
image and the subgroup $U_Q(\mathbb A_F)M(F)$ on the target as the
images of the corresponding source subgroups under $\tau$.
For every continuous section $v$ left invariant by $U_P(\mathbb A_F)M(F)$
and transforming by the half modulus on the split component, it asserts
that $v\circ\tau^{-1}$ satisfies the target half-modulus law and that

$$
\|\operatorname{res}_Y(v\circ\tau^{-1})\|_{L^2(Y.\mathrm{measure})}
 = \|\operatorname{res}_X v\|_{L^2(X.\mathrm{measure})}.
$$

Both norms are extended nonnegative real numbers. Neither discrete
membership nor finiteness is required. The compact subgroup is common,
but it need not be fixed by $\tau$. The parameter charts have the
compatibility of `Y.Compatible X`, with independently normalized cutoffs.

## Origin

This comparison is derived from the Iwasawa integration underlying the
proper term of Mœglin and Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, X.5.1, pp. 1204–1205
(`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`).
The erratum to p. 93 of Labesse and Waldspurger, *La formule des traces
tordue d'après le Friday Morning Seminar*
(`labesse-waldspurger-2012-friday-morning-seminar`, `1204.2888.tex`,
chapter `Erratum`, folder SHA-256
`5ec894a8148b92d96ef54d26f3245627224c138065bd401f535c05ec7a13cd71`)
specifies the importance of using compact and Levi integration. In the
weighted model the square of the half modulus cancels the modulus
density along the split direction. The remaining cutoff has mass one.
This explains the comparison with unrelated cutoffs in the statement.
