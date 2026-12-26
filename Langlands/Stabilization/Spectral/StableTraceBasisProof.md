# Stability and cuspidal separation in an orthogonal expansion

`stableTraceBasis` proves `StableTraceBasisStatement`. The induction on
the Levi level follows Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, volume II, X.5.5, p. 1214.

Write $\phi_j(f)=L_f(Q_j)$ (the function `tests L Q j`). The zero-test
and product hypotheses imply that an index $j$ with `StableFactors` has
$\phi_j(f)=0$ on each test $f$ of `nullTests`: either $f$ is zero, or
$\phi_j(f)$ is the product of the local values over the places of $V$
and the infinite places, and the factor at a stably null place vanishes.
This proves the reverse implication by termwise vanishing of the series
`TraceBasis.trace`. Induction on the span extends it to the vanishing of
the coordinate $x_j$ for every $x$ in `nullSpan`.

Suppose now the trace is stable. Every test has a pair of displayed
compact types by `AdelicSpectrum.exists_displayedTypes` (module
`AdelicTraceBasesProof`). Consequently $(a_j\phi_j(f))_j$ has finite
support, so its sum is the value of the trace, which is zero on each
test of `nullTests`. Induction on the span extends the zero sum to
$(a_j x_j)_j$ for all $x$ in `nullSpan`, using addition and scalar
multiplication of convergent sums.

The forward implication is proved by strong induction on the level of
the Levi class. Suppose an index $i$ at the current level fails
`StableFactors` and has $a_i\ne 0$. Take the cuspidal test $t$ given by
`CuspLifts.pairing` for $x=Q_i$ at the Levi class and central character
of $i$. Put $u_j=a_j\phi_j(t)$ for the indices of this class failing
`StableFactors` and $u_j=0$ elsewhere. For each central translation
$r$, `CuspLifts.projection` gives tests $f,g$; consider the vector
$(a_j(\phi_j(f)-\phi_j(g)))_j$. At indices with `StableFactors` its
entries vanish by the coordinate result on `nullSpan`. At indices of
other Levi classes they vanish by the induction hypothesis for lower
levels and by the projection hypothesis for equal or higher levels. At
the remaining indices they equal $u_j\chi_j(r)$. Since the difference of
the character vectors of $f$ and $g$ lies in `nullSpan`, this gives
$\sum_j u_j\chi_j(r)=0$ for every $r$.

The support of $u$ is finite by the type bound for $t$. Grouping it by
central character and applying Dedekind independence of monoid
homomorphisms (`linearIndependent_monoidHom`) shows that every grouped
coefficient is zero. In the group of $\chi_i$, orthogonality of the
basis and the pairing property make every other contribution zero. This
contradicts $u_i=a_i\langle Q_i,Q_i\rangle\ne 0$ and completes the
induction.
