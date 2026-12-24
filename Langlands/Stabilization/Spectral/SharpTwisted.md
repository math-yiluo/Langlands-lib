# Twisted elliptic coordinates of the trivial sharp projection

`SharpTwistedStatement` treats Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, X.6.1(iii), pp. 1220–1222. Work over a
nonarchimedean local field of characteristic zero with \(\omega=1\).
The split group and the trivial inner twists on the endoscopic side
enter through the following explicit data.

* `Sharp.SplitCharacter` relates the character of the transfer factor
  to the split parameter of `Sharp.SplitLift` by I.2.7, p. 42. It takes
  as input a subgroup of functions on the Weil group containing the
  parameter and an injective character pairing there. In the split case
  the action on the sharp dual centre is trivial, so coboundaries do
  not change the parameter. The identification of the ambient root
  datum includes the implication from empty simple system to torality.
* `Sharp.OrdinaryTarget` gives an ordinary realization of each target,
  with the ordinary elliptic coordinates of `SharpOrdinary`, the stable
  quotient invariant under the adjoint action and commutativity of the
  dual group for a torus. A form on the stable space is elliptic here
  when its pullback factors linearly through these elliptic coordinates.
* `Sharp.TwistedSpectrum` uses the twisted fundamental lemma in the form
  that a spherical test transfers to zero or has a spherical lift to
  the ordinary target. It takes the spectral transfer expansion of the
  given twisted elliptic rows into stable elliptic forms as input.
  The sum is finite because the transfer diagram has finitely many
  elliptic indices. The result applies to every family with this
  expansion.

The conclusion includes X.6.1(1) for the projected test. If the ambient
group is not a torus, each target with trivial sharp character is also
nontoral. The trivial projection of a spherical test has all the given
elliptic coordinates zero. The unit case specializes this conclusion
under the same split hypotheses. The reduction from exceptional classes
by base change in X.6.2(ii) is separate.
