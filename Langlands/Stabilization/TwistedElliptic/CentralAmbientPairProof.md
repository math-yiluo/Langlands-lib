# Proof of the ambient class order comparison

`centralAmbientPair` applies `CentralAmbientGeometry.diagram` to an arbitrary torus resolution of the identity of $H$. The resulting torus $V$ has quotients by $K$ and by the torus $S$ of the simply connected cover. `CentralClassSquare.card` identifies the two orders by projection from the common complex of classes of $K\times S$ and $V$, using the cochain argument of `CentralPairProjection`.

The two composites in the diagram are exactly the resolving differential $S\to W$ and the composite $K\to B\to Q$. Substitution gives the stated equality, since `AmbientClassH1` uses precisely the shifted complex of the first differential. Neither projection requires the two kernels in $V$ to have trivial intersection.
