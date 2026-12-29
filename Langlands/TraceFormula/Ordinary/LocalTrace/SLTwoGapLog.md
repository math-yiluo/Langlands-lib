# The logarithm of the split eigenvalue gap

Use the first diagonal entry $t$ as coordinate on the diagonal torus of
$\mathrm{SL}_2(F)$. Fix a left invariant, locally finite measure $dt$ for which
$\|t\|=1$ has mass one. For $F$ locally compact, nontrivially normed and
ultrametric, `integrableOn_log_eigenGap` proves integrability of
$\log\|t-t^{-1}\|$ on every compact subset. As in Lean, the logarithm is
extended by zero at zero. The estimate is motivated by `gap_mul_exp_width_le`
in `SLTwoRegularSupport`, since a bound for the exponential of the width
inversely proportional to the gap gives a logarithmic bound for the width.

The internal construction `diagonalBall` uses a unit $c$ and a field element
$b$ with $0<r=\|b\|<1$. Its $n$-th set is
$B_n=\{t:\|t-c\|\le r^{n+1}\}$. Each $t$ there has norm one. For
$t\in B_{n+1}$ the translated point $(1+b^{n+1})t$ is at distance exactly
$r^{n+1}$ from $c$, by the strict ultrametric comparison. Thus
$dt(B_{n+1})\le dt(B_n\setminus B_{n+1})$ and $dt(B_n)\le 2^{-n}$.

On the closed annulus at distances from $r^{n+2}$ to $r^{n+1}$, the absolute
logarithm is at most $(n+2)(-\log r)$. The resulting integral bounds are
summable. These annuli cover $B_0$ except at $c$, where the extended logarithm
vanishes. On the compact part at distance at least $r$ the function is continuous.
This proves `integrableOn_log_diagonal`. Finally,
$(t-t^{-1})t=(t-1)(t+1)$ reduces the gap logarithm off its zeros to the sum
of two such logarithms minus the continuous height. Its norm at the zeros is
bounded by the norm of that expression as well.
