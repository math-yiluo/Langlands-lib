# Geometric exactness of every torus resolution

`TorusResolution.geometricExact` proves `R.GeometricExact` for every
`TorusResolution` `R` of a closed inclusion \(i:I\to G\) over a field \(F\).
This is the second half of `TorusResolutionStatement`.

`GeometricExact` asks, for every algebraically closed extension \(K/F\), that
the quotient map \(v:T\to V\) be surjective on \(K\)-points and that a
\(K\)-point of \(T\) lie in the inverse image of \(S\) exactly when its image
in \(V\) is trivial.

Both parts follow from the field `quotient` of the resolution, the fppf
quotient condition `RelativeRoot.IsFppfQuotient` for \(v\):

- Surjectivity. The underlying scheme morphism of \(v\) is surjective and
  locally of finite presentation. A morphism with these properties lifts
  every point with values in an algebraically closed field
  (`exists_lift_of_surjective`); the lift is a morphism over \(F\) because
  \(v\) is.
- Kernel. A point maps to the identity of \(V\) exactly when it factors
  through the kernel of \(v\) (`mem_range_kernelι_iff`), and the fppf
  quotient condition identifies the range of that kernel with the inverse
  image of \(S\) in \(T\).
