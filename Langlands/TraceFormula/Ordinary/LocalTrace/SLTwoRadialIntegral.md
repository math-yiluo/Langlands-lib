# Integrable radial majorants for the geometric terms

For a uniformizer $\pi$ in a nonarchimedean locally compact field, let $L(x)$
be the least $n\in\mathbb N$ for which $x\in B_n$, the Cartan ball of radius
$\|\pi\|^{-n}$. `Uniformizer.cartanLevel` is this measurable function on
$G=\mathrm{SL}_2(F)$. `radialCoeff` and `radialDecay` are respectively

$$
a_r(n)=\frac{|\pi^n|_F}{(n+1)^r},\qquad b_r(x)=a_r(L(x)),
$$

where the numerator is the normalized field modulus.

`integrable_radialDecay` applies to two measurable maps $x,y$ from a measure
space $(X,\nu)$ to $G$. Suppose some finite $C$ and natural number $d$ satisfy

$$
\nu\{z:x(z)\in B_n,\ y(z)\in B_m\}
\le C(n+m+1)^d |\pi^{-n}|_F |\pi^{-m}|_F
$$

for all $n,m$. Then $b_{d+2}(x(z)) b_{d+2}(y(z))$ is integrable.
Push $\nu$ forward to the two Cartan levels and integrate by summing over
$\mathbb N^2$. The mass of a singleton is bounded by the mass of its two
balls. Multiplication by the radial coefficients cancels both field factors.
Using $n+m+1\le(n+1)(m+1)$ gives the summable bound
$C(n+1)^{-2}(m+1)^{-2}$.

For group Haar measure and diagonal Haar measure giving the units mass one,
`integrable_elliptic_radial` applies `measure_cartanPairs_bound` with $d=3$
to $x,y^{-1}xy$ on the elliptic locus times the group. The resulting order
is five. `integrable_split_radial` applies `splitMass_bound` with $d=2$ to
the two conjugates of a diagonal element, giving order four. Here `splitMass`
includes the absolute discriminant and one plus the volume weight with
positive scale parameter $\ell$. `eq_sliceMeasure` identifies the given Weil
quotient measure with the height-slice measure used in the bound.
