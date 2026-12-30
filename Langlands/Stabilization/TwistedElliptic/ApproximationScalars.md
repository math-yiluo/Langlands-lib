# Splitting logarithms of archimedean idele coordinates

This module constructs the coefficient splitting used by
`Approximation.Splitting.approximate`. The construction uses weak approximation
in the number field $E$ and the periods of the complex exponential. It keeps
the splitting equivariant for $\Gamma=\operatorname{Aut}_F(E)$, so it can be
applied to cochains before taking cohomology.

For an embedding $i\colon E\to\mathbb C$ write $w(i)$ for its infinite place.
Write $is=i\circ s$ and $ws$ for the corresponding action on places. Put
$Jx(i)=\overline{x(\bar i)}$. The group `Arch.Z` consists of logarithms
$x\in\mathbb C^\Omega$ with $J\exp(x)=\exp(x)$, where $\Omega$ is the set of
embeddings. Every logarithm of the infinite coordinates of an idele has this
property. The difference $x-Jx$ has the form

$$
 (x-Jx)(i)=2\pi\mathrm i\,m_x(w(i)),\qquad m_x(w)\in\mathbb Z.
$$

Indeed the difference exponentiates to one. Replacing $i$ by $\bar i$ gives
the negative conjugate of the difference, hence the same integer. Uniqueness
gives $m_{x+y}=m_x+m_y$ and $m_{sx}(w)=m_x(ws)$.

## Equivariant choices of signs and logarithms

For each $w$, prescribe a negative real part at the embeddings above $w$ and a
positive real part at every other embedding. These open conditions on the
infinite adele ring contain the tuple with entries $-1$ at $w$ and $1$
elsewhere. Density gives $b_w\in E$ satisfying them. For finite $\Gamma$ set

$$
 a_w=\sum_{s\in\Gamma}s(b_{ws}).
$$

Each summand satisfies the same strict inequalities at each embedding. Thus
$a_w\ne0$ and reindexing gives $s(a_{ws})=a_w$. This is
`equivariant_sign_exists`. The sign condition includes the complex places
because it will also control the choice of logarithm there.

`Signs.branch` takes the principal logarithm of $i(a_w)$ away from $w$ and
$\log(-i(a_w))+\pi\mathrm i$ above $w$. In both cases the argument of the
logarithm belongs to the open right half-plane, where the principal logarithm
commutes with conjugation. Consequently these functions $B_w$ satisfy

$$
 \exp B_w(i)=i(a_w),\qquad B_{ws}(is)=B_w(i),\qquad
 (B_w-JB_w)(i)=2\pi\mathrm i\,\mathbf 1_{w(i)=w}.
$$

## The splitting identity

Put $D(x)=\prod_w a_w^{m_x(w)}$ and $C(x)=\sum_w m_x(w)B_w$.
Then $\exp C(x)(i)=i(D(x))$ and $C(x)-JC(x)=x-Jx$. The remainder $x-C(x)$
is fixed by $J$. For $P(x)=\exp((x-C(x))/2)$ this implies
$P(x)JP(x)=\exp(x-C(x))$. Both $D$ and $P$ are equivariant homomorphisms
by the period and branch formulas. With $d$ the principal idele map, $N$
the norm of `ApproximationEmbeddings` and $\iota$ evaluation at infinity,
`Signs.splitting` therefore gives

$$
 \exp(x)=\iota\bigl(d(D(x))\,N(P(x))\bigr).
$$
