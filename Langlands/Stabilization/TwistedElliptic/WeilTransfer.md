# Transfer of a Weil bar at a finite splitting field

The transfer formula here is a direct computation with the extension
in `ClassFieldTheory.Global.Cocycle` and the cochain in `PairTateCocycle`.
It relates the right action used for a Weil bar in `MarkedChains` to the
left Galois action on geometric adelic classes.

Let $G$ be a finite group, $A,D$ two representations over a commutative
ring, and $a$ an inhomogeneous two-cocycle with values in $A$. Write

$$
B((u,g),x)=\sum_{t\in G}(tu+a(t,g))\otimes tx,\qquad
P(x)(s)=\sum_{t\in G}a(s,t)\otimes stx.
$$

Here $P$ is `Tate.normZeroCochain`, which is defined for arbitrary $x$.
The two terms $tu+a(t,g)$ are the first coordinate of the product
$(0,t)(u,g)$ with the factor set $a$. `barTensor` is the additive map in
$x$ defined by $B$.

The cocycle equation gives
$$
s(tu+a(t,g))+a(s,tg)=(st)u+a(st,g)+a(s,t).
$$
Tensor with $stx$ and sum. The changes of variables $t\mapsto tg$
and $t\mapsto st$ give `barTensor_action`,
$$
sB((u,g),x)+P(g^{-1}x)(s)=B((u,g),x)+P(x)(s).
$$
Using the same equation for $t,g,h$ and changing variables by right
multiplication by $g$ gives `barTensor_mul`,
$$
B((u+gv+a(g,h),gh),x)=B((u,g),x)+B((v,h),g^{-1}x).
$$

For a finite Galois splitting field $E/F$ of a torus $T$,
`AtLevel.barValue` takes $G=\operatorname{Gal}(E/F)$, $A$ the idele
class group of $E$ written additively and $D=X_*(T_E)$. It applies
`GlobalTateNakayama.evalTensor` to the transfer sum. Equivariance of
this evaluation under restriction from the absolute Galois group yields
`barValue_action`. The extension multiplication formula gives
`barValue_mul`. Both identities hold for every normalized idele-class
cocycle, hence in particular for a representative of the arithmetic
fundamental class. Neither identity requires a norm-zero cocharacter.
