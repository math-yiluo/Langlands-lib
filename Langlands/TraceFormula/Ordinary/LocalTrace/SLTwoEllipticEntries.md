# Entry restrictions on elliptic conjugates

For a nontrivially normed, locally compact ultrametric field, write $r$ for the
Cartan radius of `SLTwoCartan`. Fix $R\ge1$ and $\varepsilon\ge0$. The internal
region `ellipticBox` consists of matrices
$\left(\begin{smallmatrix}a&b\\c&d\end{smallmatrix}\right)\in\mathrm{SL}_2(F)$
of radius at most $R$ with

$$
 \|c\|\le\varepsilon^4,\qquad
 \min(\|a-1\|,\|a+1\|)\le\varepsilon.
$$

`ellipticBox_section` proves that if $R^2\le\varepsilon^2r(y)$ there is a
single integral $k$ such that for **every** elliptic $x$ with
$r(x),r(y^{-1}xy)\le R$, the conjugate $k^{-1}xk$ belongs to this region.
This makes the entry restrictions uniform in the variable integrated over the
elliptic set. The result is a quantitative refinement of the Cartan argument
in `SLTwoEllipticSupport`.

First, any elliptic matrix with entries as above satisfies
$\|a-d\|^2\le\|b\|\|c\|$. Otherwise $z=bc/(a-d)^2$ has norm less than one.
On the compact ball of radius $\|z\|$ about zero, $f(t)=z-t^2$ maps the ball
into itself. At a minimum of $\|f(t)-t\|$, a nonzero residual would strictly
decrease after applying $f$, since $\|f(t)+t\|<1$. Thus $t+t^2=z$, and
$a+(a-d)t$ is a root of the characteristic polynomial, contradicting ellipticity.

`pivot_conjugate` uses the Cartan decomposition of $y$ with an integral rotation if necessary.
For the entries of $k^{-1}xk$ this gives $\|c\|r(y)^2\le r(y^{-1}xy)$ by direct
multiplication, for every $x$. With the latter radius bounded by $R$,
`mem_ellipticBox_of_bounds` deduces that $\|c\|\le\varepsilon^4$ and that
$\|a-d\|r(y)\le R$ by the elliptic inequality. The determinant identity
$(a-1)(a+1)=a(a-d)+bc$ now bounds the product of the two distances by
$R^2/r(y)\le\varepsilon^2$. This last step needs no separation between the
two signs in the field norm.
