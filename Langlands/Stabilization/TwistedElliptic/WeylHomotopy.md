# Homotopy of a split Weyl displacement

The calculations in this module reduce the triviality of a Weyl transport
to a decomposition of its displacement on the maximal torus. They use the
geometric lift and correction of `EndoscopicTransport` and the homotopy
convention of `TransportCalculus`. All morphisms in the formulas below
are over the algebraic closure. We write their groups additively and use
ordinary function order for composition. The abbreviation `arrow`
views a group scheme map between geometric tori as a morphism in the
additive category of commutative group schemes.

Write $r\colon T_{\rm sc}\to T$, $v\colon T\to V$ and
$f\colon A\to T_{\rm sc}$ for the maps of the resolution and the
pre-endoscopic torus. Set $g=vr$. Thus $gf=0$. The maps of a self-lift
on $T,A,T_{\rm sc},V$ are denoted by $t,a,b,c$ respectively. Assume
there are $H\colon T\to A$ and $k\colon V\to T_{\rm sc}$ such that

$$
t-1=r(fH+kv).
$$

## Three chain equations

Postcomposition with $r$ or $f$ is injective on homomorphisms out of a
torus. Indeed each of these maps is injective on cocharacters, and
cocharacters determine morphisms out of a split torus. For a good index, precomposition
with $v$ is injective by geometric surjectivity. These are `cancel_r`,
`cancel_pre` and `cancel_v`.

With $h=Hr$, `chain` proves

$$
a=1+hf,\qquad b=1+fh+kg,\qquad c=1+gk.
$$

First compose the proposed formula for $b$ with $r$, use $rb=tr$ and
cancel $r$. The formula for $a$ then follows from $fa=bf$ by cancelling
$f$. For $c$ use $cv=vt$ and cancel $v$. Both outer formulas use $gf=0$.

## Comparing corrections

Let $Z_\sigma,V_\sigma,W_{\sigma,\tau}$ be any correction of the lift.
Write ${}^\sigma H$ for Galois conjugation and set
$D_\sigma=Z_\sigma-({}^\sigma H-H)$. Applying the displacement axiom on
geometric points to the given expression for $t$ and cancelling $r$
gives `discrepancy`, the equality

$$
fD_\sigma=({}^\sigma k-k-V_\sigma)v.
$$

The image of $rj\colon U_{\rm sc}\to T$ is in the kernel of $v$.
Hence $D_\sigma rj=0$ by cancelling $f$. Suppose $H$ vanishes on the
centre in $T$. Then $D_\sigma$ also kills the fixed centre by Galois
stability of the centre and the centre condition on $Z_\sigma$.
By `fixedTorusGeneration` every geometric point of the kernel of $v$
is the product of a point in the image of $rj$ and a central point
which lies in the same kernel. This proves `kills_fixed`. The argument
uses cancellation on morphisms from a torus only, so it works even
when the fixed subgroup is disconnected.

For any $K_\sigma\colon V\to A$ with $K_\sigma v=D_\sigma$, `higher`
proves

$$
\begin{aligned}
Z_\sigma &= {}^\sigma H-H+K_\sigma v,\\
V_\sigma &= {}^\sigma k-k-fK_\sigma,\\
W_{\sigma,\tau} &= K_{\sigma\tau}-{}^\sigma K_\tau-K_\sigma.
\end{aligned}
$$

The first equality is the defining relation and the second uses
`discrepancy` and cancellation of $v$. Substitute the second formula
in $fW_{\sigma,\tau}={}^\sigma V_\tau+V_\sigma-V_{\sigma\tau}$, the
second correction equation. The terms involving $k$ cancel, and
cancelling $f$ gives the last equality.
