# Rao coordinates in the compact descent formula

`ArthurRaoDescentStatement` expresses the perturbation sum for a Jordan
decomposition $p=u\eta$ in the twisted Levi over a characteristic-zero
nonarchimedean local field. It assumes `ArthurData.HasAdjointWeights`,
uses the specified orbit measure and allows any continuous complex character
and Schwartz–Bruhat function. The approach filter at the identity away from
the root walls is nontrivial. The radical $U$ of the middle parabolic is
closed in the neutral ambient centralizer of $\eta$.

Let $H$ be the embedded neutral Levi centralizer of $\eta$, $Z$ the embedded
neutral Levi centralizer of $p$, and $u_0$ the image of $u$. There are finite
affine coordinates $z\in F^\alpha$, an open set $O$, a polynomial $D$
nonzero somewhere on $O$ and additive Haar measure $dx$. Use the measure
$$d\nu(z)=1_O(z)|D(z)|_F^{1/2}\,dx(z).$$
The orbit chart $L$ takes values in the neutral Levi centralizer of $\eta$.
Its composite $\ell$ into the ambient group is a closed embedding on the
whole coordinate space. Each matrix representation of the neutral Levi
centralizer has polynomial entries on $L$. A measurable $B$ satisfies
$B(z)^{-1}u_0B(z)=\ell(z)$ on $O$.

For each Haar measure $dn$ on $U$, character $\omega$ and test $f$, there
are finitely many positive masses $m_k$, translates $Y_k$ and elements
$q_k,h_k\in H$ with $q_k$ centralizing $u_0$. Put
$r_k(z)=h_k^{-1}\ell(z)h_k$. If $Z\subseteq\ker\omega$, use the test
$$V_k(z,x)=1_O(z)\,\omega(q_k B(z) h_k)\,
 f\bigl(Y_k^{-1}r_k(z)x\eta\,\theta(Y_k)\bigr).$$
Otherwise take $V_k=0$. Each test is measurable, bounded and compactly
supported. Eventually along the approach filter, the perturbation sum is
$$|D^{\tilde G}(\eta)|_F^{1/2}\sum_k m_k\omega(Y_k)
 \int W(t,r_k(z),x,Y_k)V_k(z,x)\,d(\nu\otimes dn)(z,x),$$
with each product integrable. Here $W$ is `ArthurData.displacedWeight`,
including all correction coefficients. The tests, measures and translates
are independent of $t$. This assertion leaves the limiting behavior of $W$
open.

## Origin

This is a derived form of the descent for the perturbation sum in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue* I,
II.1.2, pp. 185–186, formula (2). It combines the Rao integration step
in Arthur, *The local behaviour of weighted orbital integrals*, §5,
pp. 245–246, with the radical substitution and compactness argument of
§6, pp. 251–252. More precisely, `ArthurRaoStatement` applies to the
inner quotient of `ArthurCompactDescentStatement`. Its finite stabilizer
fiber accounts for the factors $q_k$. Conjugating the radical variable
by the compact averaging factor permits finite sampling by local
constancy of the translates and weights. The support bounds in compact
descent pull back along the closed embedding of the chart.
