# Central projection at one component

The conventions come from Arthur, *A stable trace formula I. General expansions*, §2, pp. 24–25 and §3, pp. 39–40, (3.5)–(3.6). This module treats one connected group with its central subgroup presented inside the adeles.

For the subgroup $Z$ of the actual `CentralDatum`, write $H=G(\mathbb A)^1$ and $Z_1=Z\cap H$. `principal` is the preimage of the principal subgroup of $H$ in $Z_1$. The character `onKernel` is the restriction of $\zeta$ to $Z_1$. `DiscreteComponent` requires triviality there on principal points, the inclusion of these points in each rational Levi, Haar measure on $H$, compatible quotient measure on $Z_1\backslash H$ and invariant probability $dq$ on the principal quotient of $Z_1$. These two quotient measures play distinct roles. For an embedded torus the identifications of the subgroups with the images of $Z(\mathbb A)^1$ and $Z(F)$ must be made in the geometric presentation.

`discreteAt` takes the level test of `CentralDatum.Level.space` and uses `Level.lift`, whose central projection is the unit extension $f\times u^V$. On a lift $g$ the formula `projected_eq` is

\[
 \int_{\Gamma\backslash Z_1} I_{\rm disc,t}(g_z)\,\zeta(z)\,dq(z),
 \qquad g_z(x)=g(zx).
\]

Here $I_{\rm disc,t}$ inside the integral is the unprojected trace `DiscreteData.trace`. Equality of level extensions gives equality directly by the common section defining `lift`.

`trivialOn` uses the rational Levi inclusions and centrality to prove triviality of principal elements on both the ambient and inducing spaces. Under the scalar translate estimates, `traceClass` and `traceable` justify the compressions and the character traces on the nonzero support. `projected_expansion` then applies `TraceFamily.projected_expansion`. Translation contributes the inverse character, so orthogonality selects precisely the required character. This proves integrability of the central average. `expansion` and `expansion_all` give the unordered sums on the nonzero support and with zero coefficients retained. `summable_norm` records absolute convergence.

`CentralFibre.project_eq_iff` transfers equality of the full projected functions to equality on $H$. By quotient integration `character_eq` gives equality of each central-character value and equivalence of its trace-class conditions for any two lifts of the extension. `projected_congr` and `discreteAt_eq` give independence of the projected distribution for lifts satisfying the estimates. This module does not establish the translate estimates themselves.
