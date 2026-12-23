# Bounds for split traces

Arthur, *A stable trace formula I. General expansions and asymptotic
formulae*, §3, pp. 46–49, uses rapid decrease and Lemma 3.2 to justify
absolute convergence in Proposition 3.3. Here is a sufficient operator
estimate for the individual split terms and two criteria for summing
the bounds. The differentiation argument is a derivation of these
criteria, with explicit hypotheses on the operators.

Fix $M\le K\le N$, a spherical label $\sigma$, and a test $f$ for $N$.
Write $R=1+\|\eta\|$ in relative parameter coordinates. Let $I_\eta$ be
the induced action and $A_K(\eta)$ the local weight.
`DerivativeBounds` specifies tests $f_m$ whose actions are
$z(\eta)^m I_\eta(f)$ for $|z(\eta)|\ge R$. It gives a uniform trace
pairing bound $b_m$ for $I_\eta(f_m)$, the weight bound
$\|A_K(\eta)\|\le C R^d$, and strong measurability of the local trace.
`decay` takes $m=n+d$, moves the scalar through the trace-class
composition, and cancels the positive factor $R^d$ to obtain
$$
  |\operatorname{tr}(A_K(\eta)I_\eta(f))|R^n\le C b_{n+d}.
$$

For the restricted outside ratio $r(q\eta)$, `exists_moment` uses
orthogonal projection and the analytic estimate to find $n$ with
$|r(q\eta)|/R^n$ integrable. `cost` is the resulting integral times
$|a_{\mathrm{disc}}^M(\sigma)| C b_{n+d}$. The full product is
integrable and `integral_norm_le` bounds its absolute integral by
`cost`. Assuming the fibre trace comparison and normalized measures,
`integral_norm_branch_le` gives the same bound for the absolute integral
after integration in stages.

`summable_orbit` transfers summability of these bounds to the integrals
indexed by the local class and its global fibre. Alternatively, if the
induced action is nonzero somewhere for only finitely many spherical
labels, `summable_orbit_of_finite` proves summability by showing that
each other integral vanishes. This second argument uses the fibre trace
comparison, and individual integrability must be established separately.
No construction of the differentiated tests or finiteness of the active
spectrum is asserted here.
