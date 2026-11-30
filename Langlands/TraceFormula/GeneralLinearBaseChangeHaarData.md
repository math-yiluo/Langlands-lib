# The local Haar factors of the two adelic general linear groups

`weilHaarFactors` and `glHaarFactors` apply
`AdelicHaarFactors.ofLocalMeasures` to the integral families of the
Weil-restricted and ordinary groups. The local homeomorphisms transport
the supplied Haar measures from matrix coordinates to place points at
`S`. Outside `S` the factor measures are normalized on the compact
open integral subgroups. `GeneralLinearIntegralFamilyTopologyStatement`
supplies the uniform integrality and openness used to normalize the
complementary factors.

In matrix coordinates the resulting measures recover the supplied
measures at `S`, and give the matrix unit subgroups volume one outside
`S`. This implements the volume-one choice in Henniart–Lemaire,
II.6.2, with arbitrary supplied factors at the distinguished places.
[Haar normalization](AdelicHaarNormalization.md)
[Integral family topology](GeneralLinearIntegralFamilyTopologyStatement.md)
