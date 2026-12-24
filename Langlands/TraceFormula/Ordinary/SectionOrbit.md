# Compact orbits of inducing forms

Let \(X\) be an inducing parabolic with a realized action at trivial twist.
Use the infinite subgroup \(K\) pulled back from the compact subgroup in
the induction data, and any compact open subgroup \(J\) at the finite places.
For a finite-dimensional space \(E\) of functions on \(K\), `finite_induced`
proves that the \(J\)-fixed profile with coefficients in \(E\) is
finite-dimensional. It assumes that evaluation on finitely many translates
\(r_i KJ\) separates the vectors in the continuous section model.

This is a consequence of the definitions of square-integrable inducing
forms and their completion in `InducingParabolic`, together with
`SectionProfiles.finite_profile`. In particular, separation only concerns
continuous representatives. The proof never evaluates a general element of
the Hilbert completion at a point.

* `orbit` is the span of the joint translates of one vector. It is stable
  under both actions because the archimedean and finite factors commute.
* `finite_orbit` starts with the finite span of archimedean translates of
  the representative. A finite subcover of \(J\) by cosets of the open
  stabilizing level shows that only finitely many translates of this span
  are needed. Equivariance and injectivity of evaluation give the same
  dimension bound in the realized space.
* Every generator of the completed inducing space has such a representative
  by the graph property of the section model. Its joint orbit lies in
  the forms. Thus the finite-dimensional invariant subspaces in the forms
  have dense span. They are closed, so the restriction criterion applies.
