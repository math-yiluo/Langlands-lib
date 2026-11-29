# Finite integral groups and measures in the spectral factorization

The ordinary local Haar measure gives volume one to the actual integral matrix group. The upper local Haar measure is the pullback of the product of those normalized measures at the extension places. `baseSpectralFiniteHaar` and `weilSpectralFiniteHaar` pull these measures back to the scheme local groups along the matrix equivalences. The preimage of the scheme integral subgroup under the inverse equivalence is exactly the corresponding integral matrix subgroup, so its volume is also one.

For ordinary adelic points, almost-everywhere membership follows from the actual finite restricted product. For Weil adelic points, the nonintegral upper coordinates form a finite set. The possible nonintegral base places lie in its projection to the base field. This proves the required almost-everywhere membership for each point.

`cyclicFiniteSpectralData` collects the compact open subgroups, Haar normalizations, and integral-family conditions used by restricted cuspidal trace factorization. It takes the uniform-integrality theorem for Weil-restricted general linear points as an explicit input. Uniform integrality for the base family uses the ordinary matrix model.
