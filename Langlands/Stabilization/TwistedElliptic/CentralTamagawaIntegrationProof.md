# Integration along a central torus with connected Tamagawa measures

`centralTamagawaIntegration` proves `CentralTamagawaIntegrationStatement`
in [EnlargementIndependenceReduction](EnlargementIndependenceReduction.md).
Let $K\overset{k}{\longrightarrow}B\overset{\pi}{\longrightarrow}H$
be a central torus extension over a number field $F$. Write
$G_{\mathbb A}=G(\mathbb A_F)$. Give the three adelic groups their
[connected Tamagawa measures](ConnectedTamagawa.md).

Suppose $f$ on $B_{\mathbb A}$ and $g$ on $H_{\mathbb A}$ are measurable
with values in $[0,\infty]$. The hypothesis `CentralSequence.Average`
requires $g$ to vanish off $\pi(B_{\mathbb A})$ and to satisfy

$$
g(\pi(b))=\int_{K_{\mathbb A}}f(k(t)b)\,dt .
$$

Then $\int_{H_{\mathbb A}}g(h)\,dh=\int_{B_{\mathbb A}}f(b)\,db$.
This includes the case of an infinite integral and allows the adelic
image to be proper.

The proof applies the [analytic reduction](CentralTamagawaIntegrationReductionProof.md)
to the [connected order identity](CentralTamagawaIndexProof.md). Write
$x,y,z$ for the connected covolumes of $K,B,H$. For the adapted strip
test, the kernel contributes $x/L$, where $L$ is the index of the
restricted characters. Periodization counts $E$ rational lifting classes,
and the adelic image modulo rational points has index $D$. The identity
$xzE=yLD$ with $L,E,D>0$ gives exactly the required strip mass
$E(x/L)(z/D)=y$. The reduction transfers this mass equality to the
stated integration formula.

## Induced kernels and the real measures

For comparison, Mœglin and Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2 (2016), VII.4.1(3)–4.2(i), pp. 796–797,
use an induced kernel and compatible measures on the real character
spaces. Induced lifting gives $D=E=1$. The character index can still
occur. In the real dual spaces the lattice dual to $k^*X_B$ contains
the lattice dual to $X_K$ with index $L$. Thus for compatible real
measures the dual lattice covolumes satisfy $c_B=c_Kc_H/L$. Dividing
$y=xz/L$ by $c_B$ gives $y/c_B=(x/c_K)(z/c_H)$, in agreement with
the primed normalization $\tau'=\tau/c$. This comparison concerns
normalizations. The proof above applies to arbitrary torus kernels.
