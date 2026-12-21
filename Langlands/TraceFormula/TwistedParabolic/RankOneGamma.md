# Translating the cutoff for a single simple-root orbit

For a permutation $\sigma$ of the simple roots with exactly one orbit
$o$, use the coordinate $w$ given by `orbitWeight`, the mean of the
fundamental weights in $o$. The strict minimal dual cone on a height $H$
is the condition $0<w(H)$. The full cutoff is identically one.

In this coordinate the function $\Gamma$ of Labesse–Waldspurger,
*La formule des traces tordue d'après le Friday Morning Seminar* (2012),
`1204.2888.tex`, lines 3235–3247 and 11414–11417 with the correction at
17403–17404, reduces to
$$
  \texttt{gamma}(x,h)=1_{0<h}-1_{x<h}.
$$
Indeed the two intermediate parabolics in the full interval give the
positive simple chamber and the negative of the shifted dual chamber.
In one dimension the simple and dual chamber tests agree. With this
sign convention the translated minimal cutoff equals the original
cutoff **minus** `gamma` at $x=w(X)$ and $h=w(H)$.

The proof expresses `gamma` as the indicator of $(0,x]$ minus that of
$(x,0]$. This gives bounded support and integrability. Its integral for
Lebesgue measure in this coordinate is $x$, including for negative $x$.
A different normalization of measure on the relative space requires its
own scale factor. `gamma_add` follows by cancelling the intermediate
cutoff in a pair of successive translations.

For $g=pk$ in a minimal Iwasawa decomposition, `shift_eq` proves
$$
 w(H_0(g)-H_0(gz))=-w(H_0(kz))
$$
by additivity of the parabolic character height and linearity of the
identification with the minimal torus space. This is the argument of the
signed interval in the conjugation formula at lines 11474–11475 and
11497–11500. `tauHat_mul` uses $H=H_0(g)-T$ and this shift to compute
the cutoff at $gz$ directly. It applies to a single orbit of any size.
