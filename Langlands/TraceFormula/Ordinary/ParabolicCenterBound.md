# Split orbits of radical-invariant center eigenfunctions

`IsCenterEigenfunction` requires that for each element of the archimedean
complex enveloping center there is a scalar by which it acts on all smooth
infinite slices of the adelic function. The scalar may depend on the function
and the central element. Smoothness of all slices is a separate hypothesis.

`exists_splitOrbitBound_of_center` fixes a standard parabolic and bounds
the dimension of the span of the unnormalized positive split translates of
any such function with smooth slices invariant under left translation by
the adelic unipotent radical. The bound is uniform in the scalars.

This is a consequence of `parabolicLeviCenterRestriction`. At an adelic
point $x$ right translate the infinite slice at its finite coordinate by
its infinite coordinate. Restriction through the identity gives the Levi
function $v_x(m)=\psi(mx)$, with $m$ included into the adeles of the
ambient group. The translated slices are still radical invariant. By
`plotSmoothCenterAction_rightTranslation` they have the original scalars.
The restriction identity then shows that `leviCenterValues` for this family
satisfies `ScalarRestriction` along the finite homomorphism of centers.
Thus `exists_range_bound_of_finite` bounds its range dimension before any
scalars are chosen. Finally $v_{mx}(n)=v_x(nm)$, so
`exists_positive_evaluation_mem_range` puts every positive split translate
in this range. The span inherits the dimension bound.
