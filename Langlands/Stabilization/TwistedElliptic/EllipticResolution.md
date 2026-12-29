# Resolutions adapted to elliptic points

`EllipticResolutionStatement` isolates a geometric choice useful for
comparing the indices in Labesse, Lemma IV.1.3. It strengthens the choice of
resolution by specifying how its tori meet the fixed group.

Let \(p\) be an elliptic point over a number field and put
\(\alpha=\operatorname{Int}(p)\circ\theta\). There exists a torus resolution
of the stable centralizer with the following properties.

* The torus \(S_{\mathrm{sc}}\) is anisotropic.
* Over the algebraic closure, the ambient maximal torus \(T\) occurs in
  a Borel pair whose two members are preserved by \(\alpha\).
* The subgroup \(S\) equals \(T\cap G^\alpha\) as subgroup functors over
  the ground field. This equality includes the disconnected part.
* Each subtorus of \(T_{\mathrm{sc}}\) mapping into \(S\) is anisotropic.
  Here \(T_{\mathrm{sc}}\) lies in the simply connected cover of the
  derived group of the ambient group.

The last condition controls the torus on the ambient cover that can
contribute to the index, even when its map into \(S\) has a kernel.
