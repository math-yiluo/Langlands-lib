# A marked rational torus in the geometric inner chart

This module gives the geometric identities used to transfer an inner
abelianization to the rational side of a `Corrected.Marking`. They use
only the ambient part of a marking. Write $\pi$ for the projection of the
quasi-split derived cover, $\rho$ for the rational one, and $\psi$ for the
geometric group chart. Choose an isomorphism $e$ of the covers lifting
$\psi$. The equalities below apply to geometric adelic points, with
geometric constants embedded diagonally.

* `exists_conjugator` writes the transporter $x$ as $\pi(P)$ times a central
  point, by the central times derived factorization and surjectivity on
  geometric points of the central isogeny.
* `cover_projection` evaluates the square of $e$ with the two projections.
  `cover_action` proves $e(\sigma v)=U\sigma(e(v))U^{-1}$ when $U$ lifts
  the inner cochain value modulo the centre. The chart descent equation
  proves the projected identity on geometric points. `HasseChart.galConj_eq`
  cancels the finite projection, and `HasseChart.wideIso_action` evaluates
  the resulting equality on geometric adeles.
* `chart_torus` identifies the chart image of the marked rational torus
  point with $\pi(P)^{-1}t\pi(P)$, where $t$ denotes the ambient image
  on the quasi-split side. The marking supplies this identity on geometric
  points. Equality of morphisms follows by reducedness and density.
  `chart_sc` gives $P^{-1}wP$ in the cover, using the same argument after
  projection and cancellation through the derived cover on the connected
  covering torus.

These identities adapt the chart calculations of `InnerImageChart` and
`SpecialAmbientGeometry` to the torus of a marking and its rational
resolution. No condition on the singularity of the marked element enters.
