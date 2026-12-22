# Admissible pairs and transport of their characters

Labesse, *Stable twisted trace formula* (2004), Definition IV.3.3
(pp. 518–519), uses a single stable conjugacy to identify both entries of
an admissible pair. The proof of Theorem V.3.2 (p. 527) uses equality of
the corresponding orbital integrals. This module specifies the needed
functoriality and proves the consequences for pairs conditional on it.

`SpecialData D` equips a special point with a descended stable centralizer,
a torus resolution, a connected enlargement and a Tamagawa volume.
`exists_of_special` constructs such data from `ConnectedEnlargementStatement`
and `SpecialMeasureStatement` for a connected reductive ambient group.
Ellipticity is the split component condition of `StableModel.Elliptic`.

`AdmissiblePair D` adds a continuous character of the entire relative
abelianized class group. `Matches` expresses the bracket condition on
the image of the ambient adelic group. `matches_iff` unfolds this to
`InnerMatches`. An identification of special points by $y$ uses the
descent condition of III.4.4 (p. 504), as in `TwistedInnerForm.Identifies`.
In `Transports` this same $y$ must induce the canonical comparison $C$
of class groups via $g\mapsto y^{-1}gy$ in `RationalTransport`.
`A.Carries B y` also requires $\kappa_B(Cz)=\kappa_A(z)$ for **every**
relative class $z$. This checks even those characters that agree on the
adelic image. `Equivalent` quantifies over $y$.

`SpecialPairsStatement` is the following derived assertion for a connected
reductive ambient group. Each identification of points admits a transport.
Transports include the identity and are closed under inversion and
composition, with the conjugators multiplied in order. They preserve
ellipticity and satisfy `Compatible`. This means that $C$ identifies
the relative images of the two inner abelianizations of the same adelic
element, and takes the class of each special coset to that of any
corresponding coset under `Enlargement.Related`.

Assuming this assertion, `carries_one`, `carries_inv` and `carries_mul`
prove the three laws for character transport by evaluation at the
identity, inverse and composite maps. They give `equivalence`.
`elliptic_iff` projects the ellipticity comparison. Under
`SpecialBracketStatement`, `matches_of_equivalent` takes an inner
abelianization in the first model and applies compatibility to its
image and any inner abelianization in the second. Under
`SpecialMeasureStatement`, `orbital_eq` uses the comparison of normalized
volumes and `orbital_compare`. The character identity on corresponding
cosets follows by applying the second character to the class comparison.
These results do not require a choice of rational preimage.
