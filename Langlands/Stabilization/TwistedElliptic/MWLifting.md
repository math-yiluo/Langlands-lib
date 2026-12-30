# The lifting conditions for rational realization

`MWLiftingStatement` isolates the last hypothesis of `MW.of_lifting` in
`MWRealization`. It is an internal geometric assertion used to realize
positive representatives. It makes no assumption about the existence of
special prenorms.

Let $F$ be a number field, $G$ quasi-split over $F$, and $\theta$ an
$F$-automorphism becoming inner over $\bar F$. For every quasi-split
chart $L$, frame $A$ in that chart, and twisted inner form $D$ relating
$(G,\theta)$ to $L$, the assertion requires all four parts of `MW.Lifting`.

* The twisting automorphism of $L$ fixes the image of the frame torus
  pointwise on geometric points.
* That image lies in the Borel of the frame.
* If some translate of a rational point in the chart lies in this torus,
  the rational point is quasi-semisimple for $\theta$.
* For each locally constant Weyl cocycle $w$ for the Galois action of the
  frame, there is one geometric point $x$ of the chart group such that
  $x u_\sigma \sigma(x)^{-1}$ carries the frame torus to itself and acts
  there by $w_\sigma$ for every $\sigma$. Here $u$ is the cochain of $D$.

These are precisely the conditions used by `MW.Lifting.realizes` to
construct a rational quasi-semisimple point for each positive parameter,
including the specified Galois and Borel conditions on its transporter.
