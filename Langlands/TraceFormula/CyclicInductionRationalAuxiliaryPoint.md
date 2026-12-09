# A regular rational point in three cyclic induction orbital windows

Fix a cyclic extension \(L/K\) of number fields of degree \(d\) with
generator \(\sigma\), positive rank \(m\), restriction basis \(b\), and
a unitary Hecke character whose kernel is the idele-class norm image.
The transfer data include a nonzero \(e_0\) with
\(\sigma(e_0)=(-1)^{m(d-1)}e_0\) and prescribed ambient Haar measures.
Choose three distinct finite places of the base field with unique upper
places, the two auxiliaries unramified. At the distinguished upper place,
prescribe a Schwartz–Bruhat test with a nonempty open window of ordinary
orbital nonvanishing for every compatible measure triple.
`cyclicInductionRationalAuxiliaryPoint` supplies two inert matching
pairs, each satisfying `IsCyclicInductionAuxiliaryFactor` for the
prescribed transfer data and measures, and a rational upper matrix at whose three localizations the
upper orbital integrals are nonzero for every compatible choice of
measures. The rational restriction is regular elliptic, and both
the localization and the upper test at the second auxiliary place
are regular elliptic there, the latter on its nonzero set.

The inert auxiliary construction provides matched pairs with
vanishing constant terms and upper orbital windows with elliptic
lower images. Pull the three windows back along the unique-place
tensor isomorphisms and apply weak approximation. Under the
isomorphism to a completion, mapping the restriction basis gives
the same lower matrix. With regular semisimple restriction, `isRegularElliptic_uniqueCompletion_iff_of_restriction_regular` identifies ellipticity of the matrix at the unique completion with ellipticity of its restriction.
Ellipticity of the localization of the restricted rational matrix
implies ellipticity over the base field.

Henniart–Herb, *Automorphic induction for GL(n) (over local non-archimedean
fields)*, Duke Math. J. 78 (1995), §§8.3–8.4, p. 174, use Theorem 7.9,
pp. 172–173, at the first auxiliary place and a strongly regular elliptic
projective image at the second. The proof here uses compact matching
pairs at both auxiliary places and establishes regular ellipticity in
the general linear groups.
