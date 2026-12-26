# Proof of tensor factorization at every unitary parameter

`RGroup.weylTensor` proves `RGroup.WeylTensorStatement` by testing the
regular family on fixed compact spaces.

## A closure argument

For a family $T_z:V\otimes W\to X\otimes Y$, consider the scalar entries
$$
m_z(v,a;w,b)=(a\otimes b)(T_z(v\otimes w)),
\qquad a\in X^*,\quad b\in Y^*.
$$
The linear tests $a\otimes b$ separate tensors. In `entry_ext` one chooses
bases of $X$ and $Y$ and uses the coordinate functionals of the tensor
product basis. This works for arbitrary algebraic dimensions.

`tensorMap_of_dense` assumes continuity after every scalar linear test on
each fixed input. If $T_z$ is a tensor product on a dense set, there the
entries satisfy
$$
m_z(v_0,a_0;w_0,b_0)m_z(v,a;w,b)=
m_z(v,a;w_0,b_0)m_z(v_0,a_0;w,b).
$$
Continuity extends this equality to every $z$. Fix $z$. If all entries
vanish the zero maps suffice. Otherwise, choose data with the first entry
$c=m_z(v_0,a_0;w_0,b_0)$ nonzero and set
$$
f(v)=c^{-1}(1\otimes b_0)T_z(v\otimes w_0),\qquad
g(w)=(a_0\otimes 1)T_z(v_0\otimes w).
$$
The identity gives equality of all entries of $T_z$ and $f\otimes g$.

## Application to the comparison

Unpack `ActualCommonLeviCoherence.IsActualNormalizedComparison` into the two
continued pairs $p,q$, the density part of `HasDenseGenericLocus`, the
regular extension `IsRegularUnitaryExtension` and the generic agreement
`AgreesOnUnitaryGeneric`; the remaining conjuncts are not used. Work with the
compact value `compactValue` of the family, which for each unitary parameter
is a linear map between the two fixed compact tensor carriers.

- Continuity: for every scalar test the compact value is continuous on the
  unitary parameter group by
  `IsRegularUnitaryExtension.continuous_compactValue_postcomp`.
- Density: the preimage under `unitaryParameter` of the genuine generic
  locus is dense in the unitary parameter group.
- Factorization there: at a parameter of that preimage,
  `compactValue_compactTensorEquiv`, the generic agreement and
  `compactComparison_square` identify the compact value with
  `ActualCommonLeviCompactTensor.compactComparison`, which is by definition
  the tensor product of the continued forward operator and
  `compactReverseInverse`.

The closure argument then factors the compact value at every unitary
parameter $z$ as $f\otimes g$ on the compact carriers. Transport $f$ back by
the compact equivalences `compactEquiv` of the two parabolics and $g$ by
`dualCompactEquiv`. Since `compactTensorEquiv` sends $v\otimes w$ to the
tensor of the compact images (`compactTensorEquiv_tmul`) and is injective,
the comparison sends the pure tensor $v\otimes w$ of the positive-Levi
identification `tensorEquiv` to the pure tensor of the transported factors.
This is `MapsTensorFactors` at $z$, with no assumption that $z$ lies in the
generic locus.
