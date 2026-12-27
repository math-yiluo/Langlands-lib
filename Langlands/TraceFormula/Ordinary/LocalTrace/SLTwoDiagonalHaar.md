# Haar measure for the split Levi in SL₂

`SLTwoGeometricExpansionStatement` normalizes Haar measure on the diagonal
subgroup $D$ of $\mathrm{SL}_2(F)$ by assigning mass one to
\[
  K_D=\{t\in D:\|t_{00}\|=1\}.
\]
This module compares that convention with the measure used by
`SLTwoDiagonalDistribution` for trivial central data. Here $F$ is a locally
compact nontrivially normed ultrametric field and $\pi$ a uniformizer.

`trivialQuotient` is the canonical map from $D$ to the quotient by the image
of the trivial subgroup of the norm-one units. A representative of the class of
$x$ differs from $x$ by the image of a trivial unit, so it equals $x$.
The quotient topology then gives continuity of the inverse.

For a left invariant Borel probability measure $\mu$ on the compact unit
quotient by the trivial subgroup, `torusHaar` transports the measure
`diagonalMeasure` back along this inverse. The latter measure uses counting
measure on orders and $\mu$ on each slice. Its transport is Haar by the
topological group isomorphism. In `norm_point_eq_one` the element with
coordinates $(n,u)$ has order $n$ by additivity of `ord`. If the first entry
has norm one its order is zero, and when $n=0$ this entry is a compact unit.
Consequently $K_D$ is the image of the unit embedding and corresponds to the
order-zero fibre. This gives `torusHaar_norm` by `measure_order_fibre`.

`torusHaar_eq` uses uniqueness of Haar measure normalized on the compact open
set $K_D$. Second countability follows from properness of the local field and
the embedding of $D\simeq F^\times$ into $F$. Thus the quotient map preserves
any Haar measure $dt$ normalized as above, with target measure
`diagonalMeasure`. For two Schwartz tests $f,g$ with common central character
on the trivial subgroup, `integrable_pair` pulls back the integrability proved
in `orbital_integral`. `distribution_regular` changes variables in
`distribution_eq` and applies `restrict_regularDiagonal` to obtain
\[
   J^D(f,g)=\int_{D_{\mathrm{reg}}} f(t)\overline{g(t)}\,dt.
\]
Regularity here refers to the ambient group $\mathrm{SL}_2(F)$.
