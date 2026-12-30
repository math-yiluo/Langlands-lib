# Finiteness of the incident flags of a regular element

Fix a regular twisted rational element $s\theta$ over a number field
and a standard parabolic type $I$ stable under the based action. Assume
the transport and pair preservation hypotheses of `RegularLeviLift`.
Then `finite_incidentFlags` proves that the subset of
$P_I(F)\backslash G(F)$ for which $g s\theta(g)^{-1}$ belongs to
$P_I(F)$ is finite.

The argument uses `flagLift_spec` to choose a representative of each
incident flag that carries $s\theta$ into the twisted Levi.
`rationalFlagLift` recovers its rational point $g$ from the principal
embedding. `rationalFlagLift_mem` verifies the Levi condition on rational
points by `leviEquiv` and injectivity of the embedding.

Choose a fixed cocharacter $\chi$ defining that Levi by
`BasedAction.exists_fixed_dynamic_of_index`, and put $y=\chi(2)$.
Since $g s\theta(g)^{-1}$ commutes with $y$ and $\theta(y)=y$, the
principal point of $g^{-1} y g$ lies in the full adelic twisted
centralizer. Equal labels $g^{-1} y g=h^{-1} y h$ imply that $h g^{-1}$
centralizes $y$, hence belongs to the Levi by
`mem_dynamicCentralizer_iff_commute_two`. Consequently the two flags
coincide. Finally `regularCentralizer_comm` implies pairwise
commutativity of these labels, so `finite_range_conjugate_cocharacterAtTwo`
and injectivity give finiteness.
