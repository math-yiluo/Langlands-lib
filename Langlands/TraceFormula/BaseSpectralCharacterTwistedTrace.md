# Character-twisted traces on finite spherical tests of general linear groups

At a finite place \(p\) of a number field \(F\), consider an irreducible,
admissible, unitarizable representation of \(\operatorname{GL}_{r+1}(F_p)\)
in the scheme coordinates of `baseSpectralSphericalTest`. Let \(A\) be
an endomorphism with covariance \(\rho(g)A=\omega(g)A\rho(g)\), where
\(\omega\) is trivial on the integral subgroup. For a representation with
integral fixed vectors, the twisted trace of any spherical test is the
twisted trace of the spherical unit times the ordinary spherical
character of that test. The character is bounded by the spherical
\(L^1\) norm and takes adjoints to complex conjugates. For a
representation with zero integral fixed space, the twisted trace
vanishes throughout the spherical algebra.

`BaseSpectralCharacterTwistedTraceStatement` is obtained by transporting the
fixed-line formula of `CharacterTwistedSphericalTraceRatio` through
`baseSpectralSphericalCorner`. Commutativity of that corner makes the nonzero
fixed space a line. The ordinary trace identifies its scalar action with the
character furnished by `baseSpectralSphericalCharacter`, which also provides
the norm bound and adjoint property. The zero-space case uses
`twistedDistribution_eq_zero_on_biInvariant_of_fixedVectors_eq_bot`.

`adelicUnitaryDeterminant_ofPlace_eq_one_of_isUnramifiedAt` identifies the
triviality premise for the adelic determinant weight. The restriction
to the finite-place scheme group is the local determinant character,
which is trivial on integral matrices when the Hecke character is
unramified at that place.
