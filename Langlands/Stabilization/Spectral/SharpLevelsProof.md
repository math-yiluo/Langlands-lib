# Decomposition and insertion of projected units

`sharpLevels` proves `SharpLevelsStatement` for decomposable tests in
`TensorSystem`. The proof follows the lemma and proposition of
Mœglin–Waldspurger, volume II, X.6.3, pp. 1223–1225, allowing finitely
many new places at once. The comparison uses `refine_level` for the
unprojected tensor, and uses `TraceAction` for the trace. It assumes
these data without constructing the discrete spectral distribution.

For \(V\subseteq U\) with \(U\) large, `finite_of_large` gives finiteness
of \(\mathcal C(V)\). The tuple `GlobalAction.locals` of a global
character consists of its components at the indicated places, each
viewed as an extension by `extends_omega`. This makes `globalProject`
definitionally the projection for that tuple.

Expand each local test as a sum over all extensions of the local
character. The sum over the transfer characters is already the test by
`sum_project`, and `project_ne_zero` implies that the extra terms vanish.
Multilinearity expands the tensor over tuples of local extensions.
Equivariance and the local `act_project` formula give the prescribed
eigencharacters on this tensor. At a large level the construction in
`TraceAction.character` therefore supplies a global extension whenever
the trace of a term is nonzero. Injectivity of restriction to a large
level lets us reindex by the finite global character set, since terms
outside the image vanish. In Lean `tsum_fintype` turns the infinite-sum
notation into a finite sum, and `Fintype.sum_of_injective` gives the
reindexing.

For general \(V\subseteq U\) with \(U\) large, start with the projected
tensor at \(V\), adjoin units, and expand at \(U\). A nonzero trace
requires every projected local factor to be nonzero. At an old place
two projections give zero unless their characters agree, and a repeated
projection is idempotent. Both assertions follow by applying the
injective transfer and comparing each component. At a new place
`unit_support` makes the character trivial on the sharp compact.
Consequently the global extension at \(U\) already belongs to
\(\mathcal C(V)\). In `descends` one removes the new compact coordinates
individually, leaving an element of the outside compact for \(U\).
This proves vanishing if no extension exists at \(V\).

Finally, if \(V\) is large and the original tuple comes from \(\chi\),
every nonzero summand must come from that very \(\chi\) by injectivity
at \(V\). The sum thus equals its term indexed by \(\chi(U)\), even if
that term vanishes. Idempotence at the old places leaves exactly the
projected units at the new places.
