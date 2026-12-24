# Displacement polynomial of the geometric kernel

For a parabolic index $J$, `Data.displacementWeight` is the pullback of the
orbit Gamma volume along the linear projection $L_J$ to orbit weights. It uses
`Data.orbitVolume`, the same Lebesgue measure as `Data.conjugationWeight`.
Write $W_J$ for this function, $H$ for the minimal Iwasawa height, $k$ for a
compact coordinate and $z$ for an adelic translation.

The module proves the identity
\[
  \operatorname{conjugationWeight}(J,z,k) = W_J(-H(kz)).
\]
Indeed `gamma_eq_gammaProd` identifies each factor after projection and
`splitProjection_section` recovers the integration variable. At the top
$W_J$ is identically one because the projection has no coordinates and
the conjugation weight there is one.

`displacementWeight_mem_homPol` pulls back `gammaVolume_mem_homPol` by
precomposing each monomial's linear factors. The homogeneous degree is the
number of orbits outside $J$. This gives the scaling law for all real scalars.
Central translations leave $W_J$ unchanged by `project_zero`. For any fixed
$t$, `displacementWeight_sub_mem` places $X\mapsto W_J(X-t)$ in the polynomial
space of degree at most the number of all simple root orbits.

`integral_displacedGamma` also treats a simultaneous change $X$ of the
truncation parameter and translation by $z$. Write $a_J$ for `fixedShift`.
Replacing $z$ at a given $k$ by
$k^{-1}a_J(-L_J X)kz$ realizes the projected displacement $L_J(X-H(kz))$,
by `height_fixedShift_mul` and the right inverse for $L_J$. Hence `gamma_congr`
identifies the cutoff with an ordinary translated cutoff in the same twisted
cone system. Applying `integral_splitGamma` yields absolute integrability in
the orbit variable and integral $W_J(X-H(kz))$, independent of the base
parameter and the coordinate in the kernel of the projection. The substitution
is pointwise in $k$ and makes no change to the compact measure.
