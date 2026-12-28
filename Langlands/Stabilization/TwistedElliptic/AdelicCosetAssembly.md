# The adelic homogeneous space

`adelicCoset` proves [the adelic coset statement](AdelicCosets.md) by
combining three results. Fix a connected reductive group,
an automorphism and a quasi-semisimple rational point over a number field.

* For each coset, [`adelicCosetEndpoint`](AdelicCosetEndpointProof.md)
  descends the twisted conjugate of a local section. Changing the section
  multiplies it on the left by a point of the stable centralizer and
  preserves the twisted conjugate. The resulting endpoint is unique
  because equality can be checked after the cover.
* Each torus resolution supplies a simply connected derived cover of the
  identity component of the stable centralizer. This cover includes a
  proof that the component is connected reductive. With this input,
  [`adelicEnlargement`](AdelicEnlargementProof.md) constructs a connected
  central enlargement for the given resolution.
* For every enlargement of that resolution,
  [`adelicComparison`](AdelicCosetComparisonProof.md) identifies the
  original cosets with Galois-fixed geometric adelic classes. The enlarged
  stabilizer is connected, so the smooth quotient has geometrically
  connected fibers. Each adelic quotient point therefore lifts after
  extension to the geometric adeles. Descent of fixed quotient points gives
  the inverse correspondence. The comparison characterizes all
  representatives by the section test over the geometric adeles.

The endpoint is defined on the original coset, independently of the
resolution and the enlargement.
