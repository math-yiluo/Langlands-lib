# A rational point whose translate is the point of an `L`-pair is quasi-semisimple

This module proves `RationalQuasiSemisimpleStatement` (module
`RationalTransportSteps`) as the theorem
`RationalQuasiSemisimple.rationalQuasiSemisimple`. Let
\(D\) be a twisted inner form of \((G,\theta)\) over the quasi-split chart
\(L\), with group isomorphism \(\psi\colon G_{\bar F}\to L_{\bar F}\) and
origin \(o\). Let \(p\in G(F)\) and \(w\in L(\bar F)\), and suppose the
translate \(q = w\,\varphi(p)\,\theta^*(w)^{-1}\), where
\(\varphi(p)=\psi(p)\,o\), is the point of an `LPair`. Then \(p\) is
quasi-semisimple (`IsQuasiSemisimple θ p`): after base change to
\(\bar F\), the automorphism \(\mathrm{Ad}(p)\circ\theta\) preserves a Borel
pair. It is one of the inputs from which `RationalTransportSteps` derives
the Library's form of Labesse's Lemma IV.2.1. The reason is that
quasi-semisimplicity can be read on the quasi-split side: an `LPair`
carries a Borel pair preserved by \(\mathrm{Ad}(q)\circ\theta^*\)
(`QuasiSplitChart.PreservedPair`), and the inner twist carries it back.

## Inner automorphisms of group schemes

Over an arbitrary base scheme, for points \(g, h\) over the base:

- `innerIso_hom_comp`: a homomorphism \(f\colon G\to H\) satisfies
  \(\mathrm{Int}(g)\,;f = f\,;\mathrm{Int}(f(g))\) (diagrammatic order).
- `innerIso_hom_comp_innerIso_hom`:
  \(\mathrm{Int}(g)\,;\mathrm{Int}(h)=\mathrm{Int}(hg)\).
- `range_comp_congr`: if two homomorphisms into \(G\) have the same
  subgroup functor as range, so do their composites with any
  homomorphism out of \(G\).

The first two are checked on points of every test scheme with
`hom_ext_points`, using that a constant point of a product is the product
of the constant points (`constantPoint_mul`) and that composing with a
homomorphism is multiplicative.

## The intertwining

Let \(\bar p\) be the base point of \(G_{\bar F}\) pulled back from \(p\).
`geomEquiv_baseChangeBasePoint` identifies it with the geometric point
`geometricPoint p`. `point_identity` translates the defining equation of
\(q\) into the identity \(\bar w\,\psi(\bar p)\,\bar o =
\bar q\,\theta^*(\bar w)\) of rational points of \(L_{\bar F}\).

`intertwine`: put \(\chi=\psi\,;\mathrm{Int}(\bar w)\colon G_{\bar F}\to
L_{\bar F}\). Then
\[
\mathrm{bc}(\mathrm{Ad}(p)\circ\theta)\,;\chi \;=\; \chi\,;(\mathrm{Ad}(q)\circ\theta^*).
\]
The base change of \(\mathrm{Int}(p)\) is \(\mathrm{Int}(\bar p)\)
(`baseChange_innerIso_hom`). The compatibility of \(D\) gives
\(\mathrm{bc}(\theta)\,;\psi=\psi\,;\theta^*\,;\mathrm{Int}(\bar o)\).
Moving every inner automorphism to the right with `innerIso_hom_comp` and
merging them reduces both sides to
\(\psi\,;\theta^*\,;\mathrm{Int}(\cdot)\), with the points
\(\bar w\,\psi(\bar p)\,\bar o\) and \(\bar q\,\theta^*(\bar w)\), which
agree by `point_identity`.

## The proof

Take a preserved pair \((b\colon B\to L_{\bar F},\ t\colon T\to L_{\bar F})\)
of the `LPair`. Its image \((b\,;\chi^{-1},\ t\,;\chi^{-1})\) in
\(G_{\bar F}\) is a Borel pair, because Borel subgroups and maximal tori are
carried along isomorphisms (`IsBorelSubgroup.comp_iso`,
`IsMaximalTorus.comp_iso`). By the intertwining,
\(\chi^{-1}\,;\mathrm{bc}(\mathrm{Ad}(p)\circ\theta) =
(\mathrm{Ad}(q)\circ\theta^*)\,;\chi^{-1}\). So
\(b\,;\chi^{-1}\,;\mathrm{bc}(\mathrm{Ad}(p)\circ\theta)\) is
\((b\,;\mathrm{Ad}(q)\circ\theta^*)\,;\chi^{-1}\), whose range is that of
\(b\,;\chi^{-1}\) by `range_comp_congr` and the preservation of \(b\).
The torus is treated in the same way.
