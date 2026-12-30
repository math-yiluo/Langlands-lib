# Restricting centralizers over the ground field

Let \(j:H\hookrightarrow G\) be a closed inclusion with \(H\) connected
reductive. Over an algebraic closure, `WeylRestriction.preimage` applies
when the centralizer of a cocharacter of \(H\) in \(G\) is the range of
a commutative group. It realizes the inverse image of that range as a
maximal torus of \(H\). The two descent arguments here use different
objects defined over the ground field.

* In `quasiSplit` the cocharacter itself is rational. Its geometric
  centralizer in \(H\) is the inverse image of the ambient centralizer.
  By `WeylRestriction.pair` the geometric parabolic of this cocharacter
  is a Borel. Formation of the parabolic commutes with scalar extension,
  so the rational parabolic represents a geometric Borel and \(H\) is
  quasi-split.
* In `intersection` the ambient closed commutative subgroup is rational
  and the cocharacter may be geometric. Take the commutative subgroup
  intersection over the ground field and project it to \(H\). Its range
  is the inverse image under \(j\). After scalar extension this is the
  same subgroup functor as the maximal torus given by `preimage`. The
  isomorphism of the two representatives transports maximality to the
  geometric intersection. `IsMaximalTorus.of_baseChange` reflects that
  property back to the ground field.
