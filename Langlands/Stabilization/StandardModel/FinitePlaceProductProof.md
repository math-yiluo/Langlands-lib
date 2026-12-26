# Row reduction at a finite place

The theorem `finitePlaceProduct` proves `FinitePlaceProductStatement`
from the module `Langlands.Stabilization.StandardModel.FinitePlaceProduct`.
Fix `D`, `σ`, a finite place $v$ and a proof `h` of `D.Splits σ (.inr v)`.
The auxiliary lemmas are private and live in the namespace
`FinitePlaceProduct`. The argument is elementary linear algebra on slices,
together with one compactness step.

## Slices

Write $f(x,y)$ for the value of an adelic test $f$ in `D.symmetric σ` on
the product of the insertion of $x$ at $v$ and a point $y$ of the kernel
of the projection to $v$ (`slice`). The row at $x$ is the function of $y$
and the column at $y$ the function of $x$. They are elements of
`D.awayTests σ v` and `D.localTests σ v` (`row`, `col`). An adelic point
$a$ is the product of the insertion of $a_v$ and `awayPart v a`, so $f$ is
recovered from its slices (`recover`). The product of $p$ in
`D.localTests σ v` and $q$ in `D.awayTests σ v` has slices
$p(x)q(y)$ (`prod_slice`).

## Finitely many rows

Choose a compact set $C$ supporting $f$ modulo the central subgroup
`D.X`. Suppose $f(x,y)\ne 0$ and write the corresponding adelic point as
$bz$ with $b\in C$ and $z\in$ `D.X`. For any complementary point $w$, the
product test

$$ (a,d)\longmapsto f(a,w)f(x,d) $$

belongs to the symmetric module by closure. Central equivariance of this
test at $bz$ gives

$$ f(x,w) f(x,y)=f(b_v,w) f(x,b^v)\chi(z)^{-1}. $$

Division by $f(x,y)$ makes the whole row at $x$ a scalar multiple of the
row at $b_v$, with a scalar independent of $w$ (`shift`).

Since $v$ is finite, the insertion at $v$ lands in the image of the finite
adeles, so the left level of $f$ in its Hecke bound pulls back to an open
subgroup $K$ of the points at $v$. The right translates $Kt$ cover the
compact projection of $C$ to $v$, and the row is constant on each
translate by left invariance under the level. A finite subcover gives a
finite set $T$ of points at $v$ such that every nonzero row is a scalar
multiple of the row at some $t\in T$ (`Covered`, `finite_rows`).

## Spanning

Induct on $T$ (`span_of_covered`). If the row at $t$ vanishes, every row
it covers vanishes, and $T\setminus\{t\}$ already covers $f$. If
$f(t,y)\ne 0$, subtract the product

$$ (x,w)\longmapsto f(t,y)^{-1} f(x,y) f(t,w). $$

The remainder vanishes on the row at $t$ and keeps every row
proportionality, so $T\setminus\{t\}$ covers it. By induction the
remainder lies in the span of the products, and so does $f$, the sum of
the remainder and a multiple of one product. With no representatives
every row vanishes, and $f=0$ by `recover`. Hence every symmetric test lies
in the span of the products, which is the first conjunct.

## The linear forms

For existence, apply the local functional $l$ to every column
(`evaluate`). The resulting linear map from `D.symmetric σ` to functions
of the complementary variable takes a product $pq$ to $l(p)q$
(`eval_prod`). Since the products span, it takes values in
`D.awayTests σ v`. Composing with $r$ gives the required linear form. Two
linear forms agreeing on the products agree on their span
(`LinearMap.ext_on`), giving uniqueness (`unique_product`). This is the
second conjunct.
