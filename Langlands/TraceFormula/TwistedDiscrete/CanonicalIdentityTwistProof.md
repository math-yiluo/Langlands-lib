# The identity twist on the canonical automorphic quotient

`canonicalIdentityTwist` proves [CanonicalIdentityTwistStatement](SpecializationStatement.md#canonicalidentitytwiststatement).
Let $G$ be a connected reductive group over a number field $F$, and write
$[G]=A_G G(F)\backslash G(\mathbb A_F)$ with measure `canonicalMeasure F G`.
For the identity automorphism of $G(\mathbb A_F)$ and any proofs `hN`, `hC`, `hR`
and `hθν` of the subgroup and measure preservation hypotheses,
`canonicalTwistIsometry` equals `LinearIsometryEquiv.refl` on $L^2([G])$.

By `LinearIsometryEquiv.ext` it suffices to show that the twist fixes each
$L^2$ class $\varphi$. The formula `canonicalTwistIsometry_apply` identifies its
image with `twistOperator` applied to $\varphi$. By `twistOperator_coeFn`, a
representative of this image agrees almost everywhere with
$q\mapsto\varphi(\bar\theta^{-1}q)$, where $\bar\theta$ is the induced quotient
automorphism. To compute this pullback at every $q$, `Quotient.inductionOn`
reduces to $q=[x]$. For `ContinuousMulEquiv.refl` the coset
$\bar\theta^{-1}[x]=[\theta^{-1}x]$ reduces by definition to $[x]$.
Thus the representatives agree almost everywhere, and `Lp.ext` gives the
equality of classes.
