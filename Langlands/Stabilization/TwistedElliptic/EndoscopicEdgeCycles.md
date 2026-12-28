# Projecting the ambient edge on cocycles

`PreIndex.edge` uses `ambientToClasses` and `toPre`, the same projection and inclusion as `EllipticEndoscopy.edge`. Working at the level of `PreIndex` keeps the two torus presentations explicit. `edgeCycle` applies the maps on cycles. On an ambient cycle with last two components $w,t$, its value is

$$\big(1,\ \sigma\mapsto [w_\sigma],\ [v(t)]\big).$$

Here brackets denote projection to adelic classes. This follows directly from `TorusResolution.fromAmbient`, the projection of the three tori, and the inclusion into the pre-endoscopic complex.

`CoeffComplex.Transport.classOf_eq_of_boundary` applies the quotient group equality criterion to the total boundary subgroup. It suffices to multiply the transported representative by a boundary to get the second representative. In `edge_transport_of_cochains` the chosen primitive is $([u],1)$ for a locally constant cochain $u$ with values in the target pre-endoscopic torus. The proof expands the three coordinates of the boundary and substitutes the evaluations of the comparison maps and homotopies given by `Lift.Induces`. The first coordinate uses the coboundary $\sigma(u_\tau)u_\sigma/u_{\sigma\tau}$. The second uses the image of $u_\sigma$ under the first differential. The third is the equality on the quotient tori. Projecting the three assumed equalities on representatives proves the boundary identity.
