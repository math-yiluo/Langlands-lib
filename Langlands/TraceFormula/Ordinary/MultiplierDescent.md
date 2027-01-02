# Multiplier estimates through the invariant images

Arthur, *A stable trace formula I. General expansions*, §3, pp. 36–39,
uses induction on Levi subgroups in Proposition 3.1. Here the variable
$g$ for a multiplier belongs to the smooth invariant tests on a
finite-dimensional real inner product space $V$ with its Borel σ-algebra
and Euclidean volume. The group acts by linear isometries $\rho$. A test
of size $N$ vanishes outside the closed ball of that radius.

`stripSup` takes the supremum of $|\widehat g(z)|$ for continuous real
linear $z:V\to\mathbb C$ with $\operatorname{Re} z(v)\le r\|v\|$,
$\|\operatorname{Im} z\|\ge R$ and $z\circ\rho(w)=-\overline z$ for
some $w$. Zero is included among the values to cover an empty strip.
`stripSup_spec` bounds the transform by $e^{rN}\int |g|$ for $r\ge0$.
`stripSup_bound` applies the finite tail envelope with upper bound
`stripSup` plus a positive number and lets that number decrease to zero.
This proves summability of the absolute tail and the inequality at the
supremum itself.

`LeviInputs.Level.MultiplierDescent` specifies families $g\mapsto f(g)$
of level tests on the Levis. Each family admits norm-one lifts of its
adelic extensions with a `LabelEnvelope`. For every proper inclusion
$M<N$, the weighted image of a family on $N$ agrees, on bounded invariant
multipliers, with the ordinary transform of some family on $M$.

`estimate` assumes the norm-one cuspidal series has the geometric sum on
every Levi and that the lower invariant radius forms take equal values
on tests with equal ordinary transforms. Central selection gives the
envelope for the noninvariant term. In the proper terms the trace of the
chosen section equals the weighted image. Thus the lower invariant form
can use the family supplied by the image condition. Apply induction,
multiply by the Weyl factors, sum the finitely many envelopes and subtract.

`convergence` combines the absolute radius sum for an arbitrary ambient
test $a$ with the support statement and supremum bound for any family in
this system. The two inputs $a$ and $f$ are independent here. Application
to (3.3) for $a$ requires a family realizing its multipliers, along with
the lift estimates and lower trace factorization above.
