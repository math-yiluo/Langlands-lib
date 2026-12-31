# Families of geometric adelic points

For an affine group $H$ over a number field $F$, a parameter space $X$
and $A=\mathbb A_F$, `GeometricTransport.ContinuousFamily` means that a
family of points of $H(\overline F\otimes_F A)$ is obtained from one
point of $H(\overline F\otimes_F C(X,A))$ by evaluating the second
factor at each parameter. This condition makes sense without a topology
on the geometric adelic ring.

Applied to the extension of a family in $H(A)$, this condition is
equivalent to continuity. For `of_continuous` pull back the universal
point of `InnerStabilizerClosedProof` by precomposition on continuous
functions. For `continuous` use `continuous_of_tmul` on each coordinate
of the point representing the family. The evaluated coordinate is a
pure tensor with first factor $1$, so the second factor is continuous.

Constants give families by extension along the map to constant
functions. Composition with a group morphism, an automorphic action by
a fixed point and conjugated transport through a geometric isomorphism
all preserve families by naturality on test algebras.

For a closed immersion $i:B\to H$ of affine groups, `of_map` recovers
the family condition on $B$ from that on its image. Each defining
equation of $B$ vanishes after evaluation at every parameter. To detect
zero before evaluation expand the geometric factor in a vector space
basis. The coefficients are continuous functions, detected by their
values. The closed immersion criterion `mem_range_affinePointsTarget_iff`
therefore lifts the representing point through $i$, and monicity
identifies its evaluations.
