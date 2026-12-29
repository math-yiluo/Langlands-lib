# Geometric parts of an enlarged torus

For an adelic pair `P`, the original torus and the auxiliary central torus map
to `P.T`. The inclusion of the second is obtained from `P.z_le_t`.
`AdelicPair.exists_torus_part` uses `local_part` and
`RationalGeometric.geometric_lift` to obtain a part over the algebraic closure.
`HasPart.toral_iff` puts it in the original torus. The relation on parts is
preserved by Galois action, as shown by `HasPart.smul_torus`.

In `AdelicPair.extend_torus`, having part $x$ is equivalent to being the
product of the image of $x$ and an auxiliary point. This gives the surjectivity
hypothesis of `TorusResolution.extend_of_point_kernel`. If the product is one,
`HasPart.quotient` shows that $x$ maps trivially to the quotient torus.
The overlap condition on `P` puts the ambient image of $x$ in the center.
The assumed vanishing therefore gives the kernel condition. The extension
computed by that theorem agrees with the original map on every part because
it is trivial on the auxiliary torus.
