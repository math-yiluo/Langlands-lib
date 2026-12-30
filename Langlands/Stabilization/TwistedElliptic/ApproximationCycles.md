# Relative cycles on a free Galois set

This is the algebraic part of the proof of relative class approximation. The
cycle and boundary formulas come from the three-term total complex in
`Langlands.Stabilization.TwistedElliptic.TotalZero`. Here the action is by an
abstract group $\Gamma$ and all groups of coefficients are commutative.

## Points and parameters

For a character group $X$ and coefficient group $S$, `Pt X S` is
$\operatorname{Hom}(X,S)$, with $(sp)(x)=s(p(s^{-1}x))$. Write the diagram
on points as $A\xrightarrow{f}B\xrightarrow{g}C\xleftarrow{v}T$.
`Diagram` stores the arrows in the reverse direction on characters, with
the composite of the first two trivial and $v^*$ injective. In these
notations `Diagram.Cycle` requires

$$
 s(a(t,r))a(s,tr)=a(st,r)a(s,t),\qquad
 s(b(t))b(s)=f(a(s,t))b(st),\qquad s(c)=g(b(s))c.
$$

A parameter consists of $u\colon\Gamma\to A(S)$, $w\in B(S)$ and
$z\in T(S)^\Gamma$. Its cycle is

$$
 a(s,t)=s(u(t))u(s)/u(st),\qquad b(s)=f(u(s))s(w)/w,\qquad c=g(w)v(z).
$$

Substitution proves the cycle equations. Equivariant coefficient maps preserve
these equations and injective ones reflect them.

## Contracting cochains and lifting logarithms

Let $\Omega$ be a right $\Gamma$-set with orbit coordinates $k(i)$ satisfying
$k(is)=k(i)s$. Put $i_0=i k(i)^{-1}$. For $M^\Omega$ with the action by
precomposition, `Index.traceAt` sends a family $p$ of points to

$$
 H(p)(x)(i)=p(k(i))(k(i)x)(i_0).
$$

Then $H(r\mapsto r q)=q$ and $s H(p)=H(r\mapsto p(rs))$. Applying $H$ to
the first variable of the first cycle equation gives the parameter
$u(s)=H(r\mapsto a(r,s))$. Dividing $b(s)$ by $f(u(s))$ gives a one-cocycle.
Applying $H$ to this cocycle gives $w$, and the last equation makes $c/g(w)$
invariant. On constant families $H$ is a projection to invariants, compatible
with pullback of characters and pointwise exponentiation.

Take $U=(\mathbb C^\times)^\Omega$ and $L=\mathbb C^\Omega$ under addition.
If the character groups of $A,B,C$ are free abelian, points over $U$ lift to
points over $L$ by taking logarithms on a basis. For the invariant point
$c/g(w)$, extend its logarithm across $v^*$ one coordinate at a time using
divisibility of $\mathbb C$ and Baer's criterion. Projecting the extension
to invariants preserves the required exponential after pullback. Thus
`Diagram.parametrize` expresses any cycle over $U$ as the exponential of
a parameter cycle over $L$.

## Returning to the original coefficients

`Splitting.approximate` takes coefficient maps $K\xrightarrow{d} S
\xrightarrow{i}U$ and a subgroup $Z$ of $L$ containing every logarithm of
every element of $i(S)$. The splitting data provide equivariant homomorphisms
$D\colon Z\to K$, $P\colon Z\to U$, $N\colon U\to S$ with
$\exp(x)=i(d(Dx)N(Px))$ on $Z$.

Apply `Diagram.parametrize` to the image of the given cycle under $i$. Each
entry of the resulting logarithmic **cycle** takes values in $Z$, so it gives
a cycle over $Z$ by injectivity. The parameters themselves need only take
values in $L$. Applying $D$ gives a cycle over $K$. Applying $P$ and
parametrizing again gives a parameter over $U$ after exponentiation. Map it
by $N$ to obtain a parameter over $S$. The splitting identity now compares
every entry of the original cycle after $i$ with the product of the diagonal
cycle and this parameter cycle. This termwise comparison will give a residual
cycle trivial at infinity.
