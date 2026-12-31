# Displacement in the corrected sum

`ArthurDisplacedDescentStatement` uses the hypotheses of
`ArthurRadicalDescentStatement`. In particular the field and schemes are in
the small universe, the data have adjoint weights, and the projected coroots
are collinear with the projected roots. Retain the same assertions on
nontriviality of the filter, the fixed-space dimension difference, projected
root coefficients, compatible measures on the Levi orbit, existence of a
measurable section, and closedness of the radical $U$ inside the ambient
neutral centralizer. For each radical Haar measure, continuous character
and test function, the translates $Y_j$ and their positive masses $m_j$
can again be chosen independently of $t$ and the section.

Let $H$ and $Z$ be the embedded neutral Levi centralizers of $s$ and $p=u s$,
respectively. Write $a_t=i(\mathrm{cen}(t))$, $u_h=h^{-1}u_0h$ with $u_0$
the embedded unipotent part, and $b_h=a_t u_h$. For all sufficiently small
$t$ off the walls, there is a jointly measurable map $g_t:H\times U\to U$
characterized by
\[
 g_t(h,x)=z\quad\Longleftrightarrow\quad z^{-1}b_hz=b_h x.
\]
The inverse Lie action at $\mathrm{cen}(t)p$ preserves the $s$-fixed space on
the radical Lie algebra. The normalized absolute determinant $D_t$ of one
minus this restriction is positive.

For every measurable section $A$ of $Z\backslash H$, put $h=A(v)$. In the
notation of `ArthurRadicalDescentStatement` for the scalar $d_t$ and the
character-weighted sum of weights $W_t$, the corrected sum is
\[
 \frac{d_t}{D_t}\, |D^{\widetilde G}(s)|^{1/2}
 \sum_j m_j \int_{Z\backslash H\times U}
 W_t(g_t(h,x),Y_j)\,V(v,x,Y_j)\,d(\nu\otimes dn)(v,x).
\]
Here $V$ vanishes if the character is nontrivial on $Z$. Otherwise it is
$\omega(h)$ times the test at the twisted conjugate by $Y_j$ of $u_h x s$
in the ambient chart. Each displayed product integrand is integrable.
Crucially $V$ is independent of $t$.

This is derived from the change of variables on p. 251 and local constancy
in §6 of Arthur, *The local behaviour of weighted orbital integrals*, applied
to the sum in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, II.1.2 (2), pp. 185–186. Conjugate the displacement of
`ArthurRadicalJacobianStatement` by $h$, then use local constancy uniformly
for the finite list of translates. The determinant ratio and the weights
are retained. No limit for these quantities or the corrected sum is asserted.
