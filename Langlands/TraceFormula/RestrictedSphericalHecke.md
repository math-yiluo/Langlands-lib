# Spherical Hecke characters of restricted spectral summands

`SphericalTraceChart` identifies a local group with a matrix group and carries
the chosen compact open subgroup and Haar measure to their spherical
counterparts. Pullback (`cornerCoordinateEquiv`) gives a homomorphism from
the spherical Hecke algebra to the local corner. It preserves the involution
and the integral of the norm.
The mass of the chosen subgroup is one. Commutativity of the spherical corner
then bounds the dimension of the fixed space in an irreducible admissible
representation by one.

`RestrictedTraceSummand.sphericalCharacter` composes the character of a fixed
line with this pullback. The transported character satisfies the same norm
bound and involution identity in the matrix model. The nonzero intertwiner
from the local factor is injective by irreducibility, so the image of a
nonzero vector on the line is a nonzero smooth fixed vector in the summand.
Together with the given corner action on the summand, this verifies
`HasSphericalHeckeCharacterOn` in the common matrix model.

`SphericalTraceChart.nonempty_equiv_of_sphericalCharacters` uses the two
measure-preserving charts to compute character traces on the same corner
algebra. If both fixed spaces are lines and the transported characters are
equal, these traces determine equivalent irreducible admissible
representations by `nonempty_equiv_of_distribution_cornerTest_eq_of_finrank_one`.
