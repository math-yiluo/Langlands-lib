# Ambient restriction and the central cocycle

`TorusDual.restrictClass` is the homomorphism
$$
H^1(W,[\widehat V\to\widehat R])\longrightarrow
H^1(W,[\widehat U\to\widehat R])
$$
associated to $R\xrightarrow{f}U\xrightarrow{g}V$ and a Galois
projection of $W$. On cocycles it acts by $g^*$ on the Weil coordinate
and by the identity on the vertex. Equivariance of restriction and
functoriality under composition verify the two cocycle equations.
Continuity follows by pushing each test cocharacter along $g$.
A boundary at $t$ restricts to the boundary at $g^*t$, so this map
passes to the quotient.

For $f=r:T_{\rm sc}\to T$ and $g=v:T\to V$ this gives
`ambientClass`. Suppose the projection is continuous and $M$ is a
full lift of $(a,b)$ as in `FullLift`. Its factor $c$ gives the total
cocycle $(c,1)$ by centrality, the cocycle law and coordinatewise
continuity. `central_boundary` computes
$$
(v^*a,b)(c,1)=\partial(d^{-1})
$$
using $r^*d=b^{-1}$ and the defining formula for $c$. Thus the class
of $(c,1)$ is the inverse of the ambient restriction.

For two lifts $M,N$, `ambientClass_eq_iff` proves that equality of
the ambient restrictions is equivalent to existence of a single
$t\in\ker r^*$ with
$$
c_N(w)=c_M(w)\,t\,w(t)^{-1}\qquad(w\in W).
$$
The proof reads the two coordinates of a boundary for the quotient of
the central cocycles. Its vertex forces $r^*t=1$, and its Weil
coordinate gives the displayed identity. Conversely these two equations
give the boundary. In particular `factor_change` proves independence
up to central coboundaries for all lifts of the same class.
