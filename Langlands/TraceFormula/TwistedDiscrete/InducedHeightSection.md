# Sections at prescribed Iwasawa height

`heightSection fam J hK ψ b` uses the isomorphism in `standardPositiveLog` to
choose the unique positive split point $x$ with $H_P(x)=b-H_P(g)$ at each
argument $g$. Its value is $x^{-\rho_P}\psi(xg)$, with the parabolic point
mapped into the ambient group. Thus one evaluates at height $b$ using the
normalized split action.

The logarithm characterizes this construction by `heightSection_eq`. At the
height of $g$ it recovers $\psi(g)$. Right periods in the Iwasawa compact
persist since they preserve height. For $b+t v$ the logarithm has intercept
$b-H_P(g)$ and direction $v$. Consequently `heightSection_line` gives the
split height line of `RadialHeightExponents` whenever the sections belong to
the indicated submodule.

This is an internal application of `HasSquareIntegrableHeightExpansion`.
Suppose $\psi(g)=\sum_j c_j(H_P(g)) w_j(g)$ with the $w_j$ square-integrable
inducing forms. The chosen shift sets the height to $b$. Each positive split
point comes from the canonical split subgroup in the Levi, where the
transformation law of $w_j$ cancels the factor $x^{-\rho_P}$. Hence the
section equals $\sum_j c_j(b)w_j$. The proof of `heightSection_mem` uses
closure of `squareIntegrableInducedForms` under finite linear combinations.
No regularity of the scalar coefficients enters this argument.
