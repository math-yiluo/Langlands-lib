# Denominators of controlled chamber germs

This is an analytic estimate for quotients in the study of normalized
operators in Arthur, *A stable trace formula I. General expansions*, §3,
pp. 47–49. It is derived from Schwarz's lemma.

Suppose `A` controls the germ of \(f_x\) along a ray, with holomorphic
extension \(F_x\) bounded by \(B_x\) on the closed disk of radius \(r_x\).
Assume \(f_x(0)\ne0\) for every \(x\) and polynomial growth of
\(f_x(0)^{-1}\) in the parameter. `RayControl.inv` controls the reciprocal
germ and `RayControl.div` then handles division by this denominator.

The proof uses the radius
\[
  \rho_x=\frac{r_x\,|f_x(0)|}{4B_x}.
\]
It is positive, strictly less than \(r_x\), and has polynomially bounded
reciprocal. On the open disk of radius \(r_x\), the image lies within
\(2B_x\) of \(F_x(0)\). Schwarz's lemma bounds the displacement from
\(F_x(0)\) by \(2B_x|z|/r_x\). Thus on the closed disk of radius
\(\rho_x\) the modulus is at least half its value at the center.
Inversion there gives the analytic extension and the required growth
bound. Inverting the measurable representatives gives representatives of
the new real germs. The smaller radii need no measurability assumption.
