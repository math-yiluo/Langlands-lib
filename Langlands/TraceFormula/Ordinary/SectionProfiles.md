# Finite-dimensional compact profiles from restrictions of sections

Let a unitary action of the adelic group on a Hilbert space \(H\) have a
`ProperLevi.Realization` on a dense space of functions \(B\). Write \(X\) for
`SelectedTrace.profileAtLevel` at an archimedean subgroup \(K\), a finite
adelic open subgroup \(J\) and a finite-dimensional space \(E\) of functions
on \(K\). Vectors of \(X\) are fixed by \(J\) and all continuous linear
functionals on their \(K\)-orbits give elements of \(E\).

`SectionProfiles.finite_profile` uses two hypotheses.

* There are finitely many points \(r_i\) such that vanishing on the sets
  \(r_i K J\) forces a form in \(B\) to vanish.
* The closed subspaces contained in \(B\) and invariant under both \(K\)
  and \(J\) include a family whose sum is dense in \(H\).

Then \(X\) is finite dimensional. No continuity of point evaluation in the
Hilbert norm is required. For \(x\in B\cap X\),
`SelectedTrace.exists_orbit_interpolation` expresses every \(K\)-translate
as a linear combination of finitely many translates with coefficients in
\(E\). Since all translates belong to \(B\), applying point evaluation to
this identity proves `eval_mem`. Thus `restrict` sends \(x\) to the function
\(k\mapsto x(r_i k)\) in \(E\). Together these maps give an injection into
a finite product of copies of \(E\) by \(J\)-invariance and the first
hypothesis. This proves `finite_forms`.

Orthogonal projection onto each subspace in the second hypothesis commutes
with both subgroup actions by `starProjection_map_comm`. The projected vector
therefore retains its level and compact profile. Applying
`SelectedTrace.inf_closure_sSup_of_finite` with finite-dimensional bounding
space \(B\cap X\) shows that all of \(X\) lies in that space. This argument
bounds the full profile before any spectral selection.
