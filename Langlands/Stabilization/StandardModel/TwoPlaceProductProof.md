# Successive evaluation at two places

The theorem `twoPlaceProduct` proves `TwoPlaceProductStatement`. Fix
`D : HeckeData F G`, symmetries `σ`, a finite place $p$ and a place $q\ne p$,
both splitting, and the functionals $a,b,c$ of a `TwoPlaceForms`, on functions
at $p$, at $q$ and on the kernel $K$ = `awayKernel F G {.inr p, q}` of both
projections. Write $i_p,i_q$ for the local inclusions `ofPlace`, and
$f_v\otimes f^v$ for `D.prodAt σ v h f_v f^v`, the function
$u\mapsto f_v(u_v)\,f^v(\mathrm{awayPart}_v(u))$.

The private linear form `joint` on `D.symmetric σ` applies the three
functionals in the fixed order $a,b,c$:

$$
 \varphi\longmapsto c\Bigl(z\mapsto b\bigl(y\mapsto
 a(x\mapsto \varphi(i_p(x)\,i_q(y)\,z))\bigr)\Bigr),\qquad z\in K .
$$

It is composed of the substitution maps `contract` of the statement module.

- `apply_product`: at a splitting place $v$, if $u$ has trivial
  $v$-coordinate then
  $(f_v\otimes f^v)(i_v(x)\,u)=f_v(x)\,f^v(\mathrm{awayPart}_v(u))$.
  It unfolds `prodAt` and `multiplyAt`.
- `first_product`: `joint` takes the value $a(f_p)\cdot r(f^p)$ on
  $f_p\otimes f^p$, where $r$ is `awayAux`, the first complementary form of
  the statement. The point $i_q(y)z$ has trivial $p$-coordinate, by
  `atPlace_ofPlace_of_ne` and the definition of $K$. So `apply_product` turns
  the innermost function into $x\mapsto f_p(x)\,f^p(\mathrm{awayPart}_p(i_q(y)z))$,
  whose second factor is constant in $x$. Linearity of $a$ gives $a(f_p)$
  times that factor, and linearity of $b$ and then $c$ moves the scalar
  $a(f_p)$ outside.
- `second_product`: `joint` takes the value $b(f_q)\cdot s(f^q)$ on
  $f_q\otimes f^q$, where $s$ is `away`, the second complementary form. The
  insertions $i_p(x)$ and $i_q(y)$ commute (`ofPlace_commute`, since
  $p\ne q$), so the argument is $i_q(y)\,(i_p(x)z)$, and $i_p(x)z$ has
  trivial $q$-coordinate. Now `apply_product` gives the innermost function
  $x\mapsto f_q(y)\,f^q(\mathrm{awayPart}_q(i_p(x)z))$. The scalar $f_q(y)$
  comes out of $a$, then $b$ evaluates $f_q$ times the resulting constant,
  and $c$ evaluates the remaining function once the scalar $b(f_q)$ is
  removed.

In `twoPlaceProduct`, the uniqueness clause of `FinitePlaceProductStatement`
at $p$, for the local form `atAux` and the complementary form `awayAux`, and
`first_product` identify the chosen global form with `joint`.
`second_product` then gives its value on $f_q\otimes f^q$. The proof does not
use the spanning clause of `FinitePlaceProductStatement`, and it uses no
density or continuity argument at $q$.
