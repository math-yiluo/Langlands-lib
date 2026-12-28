# Determining the stabilizer place by place

`Enlargement.Inner.localStabilizer` is the inverse image of the group of points
of the closed subgroup \(I\hookrightarrow H\) over
\(\overline F\otimes_F F_p\). The map on \(B(F_p)\) extends scalars, applies
the inner isomorphism and conjugates by the specialization of the geometric
adelic point \(x\). This is the local analogue of `Enlargement.Inner.stabilizer`
in `SpecialTransport`.

## Detecting equations

* `TraceDensity.adele_eq_zero_iff` follows by extensionality on the infinite
  and finite components of an adele. For an affine closed subgroup, membership
  of an adelic point in its image is the vanishing of the evaluations of all
  functions in the defining ideal. Evaluation commutes with projection, so
  `TraceDensity.adelicImage_isPlacewise` follows by exchanging the two
  universal quantifiers over equations and places.
* `GeometricTransport.eq_zero_iff_specialize` proves the corresponding
  vanishing test on \(\overline F\otimes_F\mathbb A_F\). In a vector space
  basis of \(\overline F/F\), specialization projects each adelic coefficient
  to its component at the given place. This description follows by tensor
  induction. Apply the adelic test to each coefficient. The same argument
  with defining equations now gives `GeometricTransport.mem_range_iff_specialize`
  for the image on geometric adelic points.

## Application

`Enlargement.Inner.stabilizer_isPlacewise` applies the geometric image test
to the conjugate defining the stabilizer. Specialization commutes with the
inner isomorphism by naturality and takes extended points to the extensions of
their projections. The resulting condition at each place is exactly membership
in `localStabilizer`. In particular the one-place and finite product
identifications of `TraceDensityPlacewise` apply to the stabilizer and to the
rational model image. No admissibility or global rationality of \(x\) is needed.
