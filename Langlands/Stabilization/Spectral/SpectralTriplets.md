# Triplet descent for stable spectral expansions

`SpectralTripletDescentStatement` isolates the change of indices in
Mœglin–Waldspurger, *Stabilisation de la formule des traces (tordue)*,
vol. II, X.5.8 and X.5.11, pp. 1217–1219. It takes the combinatorial
result `TripletDescentStatement` of VI.6.5, pp. 708–710, as a hypothesis.

`SpectralTriplets` supplies the orbit presentations and transport data for
that result. A single function $f$ on the triplet classes gives the stable
proper terms. In the first presentation the indices are ambient endoscopic
data $j$ and their proper Levis $h\in H_j$. In the third they are grouped
by proper Levi $m$ and endoscopic datum $a\in U_m$, with a separate set $R$
for entries without a relevant Levi. The outer families and class set are
finite. The assertion gives finiteness of the $H_j$ and the sets of fixed
lifts in the third presentation. The choice of the actual representatives
and identification of the classes with stable terms are external inputs.

`Weights` identifies the two global coefficients with $z_j$ and $b_{m,a}$,
and the fixed relative Weyl order with $n_m$. The inverse endoscopic Weyl
order occurs inside `proper`. At each third-presentation series $s$,
`centralSum` is the sum over fixed lifts with coefficients `iLevi`, as in
X.4.9 (3), p. 1202. Denote this operation on functions of the parameter $y$
by $C_s$. The nonrelevant hypothesis expands each parameter value into a
convergent series and assumes vanishing after $C_s$ for each spectral input.

For a relevant entry, `ExpandsAtLabels` gives the stable value at $y$ as
$\sum_l\sum_p g_{m,a}(y,l,p)$, with summability first over the source pairs
$p$ and then over the target labels $l$. The input can include restriction
to pairs over $l$. The statement asserts convergence over $l$ of `atLabel`,
identifies this sum in terms of $C_s$ applied to the class values, and gives

$$
\sum_j z_j\,\mathrm{proper}(f,j)
=\sum_m n_m^{-1}\sum_l\sum_{a\in U_m} b_{m,a}
  \sum_p C_{s_{m,a}}\big(y\mapsto g_{m,a}(y,l,p)\big).
$$

The source and target summations retain their order. This formulation
allows the extra series for the identity Levi datum in X.5.8 to be included
in $U_m$ with its restricted ambient parameters.
