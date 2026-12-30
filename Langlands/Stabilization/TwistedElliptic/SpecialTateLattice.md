# A common torus for two cocharacters modulo a lattice

The comparison of geometric characters in [SpecialTateTransport](SpecialTateTransport.md)
uses the Tate–Nakayama map of Labesse, *Stable twisted trace formula: elliptic terms*
(2004), §IV.3, p. 516. Its naturality applies to maps defined over the ground
field. The geometric map in a comparison of special points can change under
Galois action. `SpecialTate.common` constructs two rational maps and records the
difference between them after geometric transport. This is an internal argument
adapted from [FixedTateGeometry](FixedTateGeometry.md).

## The lattice of pairs

Write $X(U)$ for the geometric cocharacter lattice of a commutative group scheme
$U$ and use additive notation for homomorphisms. Let $U,V$ be anisotropic tori
over a number field, with a geometric map $m:U_{\bar F}\to B_{\bar F}$ and
rational maps $j:V\to B$ and $f:A\to B$. Suppose $f_*$ is injective and
$\sigma(m)=m+f\circ a_\sigma$ for given geometric maps $a_\sigma:U_{\bar F}\to A_{\bar F}$.
Consider the submodule of $X(U)\times X(V)$ defined by
$$
 m_*u=j_*v+f_*z\quad\text{for some }z\in X(A).
$$
Applying $\sigma$ to the equality shows that $\sigma z-(a_\sigma)_*(\sigma u)$
witnesses membership of $(\sigma u,\sigma v)$. Thus `FixedTate.realize_pairs`
gives an anisotropic torus $S$ and rational maps $p:S\to U$, $q:S\to V$ whose
joint image on cocharacters is this submodule. In particular, if $m_*\nu=j_*\nu'$
then taking $z=0$ gives a common lift $x\in X(S)$ of $\nu,\nu'$.

For every cocharacter of $S$ the difference $m\circ p-j\circ q$ therefore has a
lift through $f_*$ on the integral lattice. Injectivity gives uniqueness and
additivity of the lifts. Since $S$ splits over $\bar F$, they define a geometric
map $k:S_{\bar F}\to A_{\bar F}$. Applying Galois action to the factorization
and cancelling $f_*$ on cocharacters yields the second identity in
$$
 m\circ p=j\circ q+f\circ k,\qquad
 \sigma(k)=k+a_\sigma\circ p.
$$
The proof uses the surjectivity of $\sigma$ on $X(S)$ to test that identity on
all cocharacters.

## Injectivity in a torus resolution

For a `TorusResolution` $R$, `stable_injective` proves injectivity of $R.f_*$
from $X(R.\mathrm{Ssc})$ to $X(R.\mathrm{Tsc})$. Indeed, the square of the
simply connected covers identifies $R.r\circ R.f$ with the restriction of the
finite cover of the derived subgroup of the connected stabilizer followed by
closed immersions into the ambient group. The restriction is finite by
`isFinite_torusRestriction`, and remains finite after base change to the
algebraic closure. Hence `cocharacterMapInt_injective_of_isFinite` gives
injectivity for the composite and thus for $R.f_*$.
