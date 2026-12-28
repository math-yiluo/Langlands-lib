# Adelic representatives of norm bars

For a finite Galois level $E/F$, a commutative affine group $T$ and a
cocharacter $\nu$ of $T_E$, `TorusClass.AtLevel.normPoint` sends an idèle
$a$ of $E$ to
$$
N_{E/F}\bigl(\nu(a)\bigr)\in T(\mathbb A_F).
$$
Here the norm is `WeilGm.transferPoint` applied to the tensor unit
corresponding to $a$ under $E\otimes_F\mathbb A_F\simeq\mathbb A_E$.
This construction provides the adelic representative needed to apply
the continuity criterion in `KernelNorm`.

## Continuity on idèles

The tautological function on $X=\mathbb A_E^\times$ and its inverse
give a unit in $C(X,\mathbb A_E)$. Transport it across
`adeleContinuousMapTensorAlgEquiv` to a unit in
$E\otimes_F C(X,\mathbb A_F)$. Evaluation at $a$ gives the tensor
unit of $a$ by the evaluation identity in `NumberFieldAdeleContinuousTensor`.
Naturality of `WeilGm.transferPoint` therefore realizes the entire norm
map by specialization of one point over $C(X,\mathbb A_F)$. Each
regular function on the group evaluates on this point to a continuous
function on $X$. This proves `continuous_normPoint` for the topology
of evaluation of regular functions.

## Passage to cohomology

Choose lifts of all elements of $\operatorname{Gal}(E/F)$ to the
absolute Galois group. For a geometric cocharacter $x$ at a splitting
level let $\nu$ be its finite-level descent. The formula `normValue_mk`
expresses the bar for the class of $a$ as the product of the conjugate
evaluations of $\nu(a)$ in the geometric adelic quotient. By `conj_up`,
the lifts act on finite-level points through their restrictions.
`TensorGaloisPoint.extend_norm` identifies this product before projection
with the scalar extension of the norm point. This gives `normValue_adelic`.

For the last torus $V$ of the resolution, both edge classes now have
the same representative in degree zero. Thus `normEdge_mk` identifies
the map on idèles with `classEdge` composed with `normPoint`. Continuity
descends through the quotient by principal idèles. Finally
`regularBars_of_continuous` applies `regularBars_iff_norm` to a continuous
complex unit character of the degree-zero class group. This verifies
the continuity condition for the absolute Weil group at the chosen
splitting level.
