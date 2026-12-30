# Matching small torus points in the enlarged inner form

This module uses `Inner.Model` and `normalSubgroupQuotient` to construct
the translations used in the class calculation. Write \(j':G\to B\) for
the normal embedding in the enlarged inner form, \(p:B\to Q\) for its
fppf quotient and \(e:B_{\bar F}\simeq H_{\bar F}\) for the chart.

The composite from the enlarged maximal torus into \(H\), then through
\(e^{-1}\) and \(p\), descends to a map \(k\) over \(F\). Indeed the
twisting elements of the chart come from \(G(\bar F)\) and disappear under
\(p\). If \(p(g)=k(t)\) on adelic points, then over the geometric adeles
\(g e^{-1}(t)^{-1}\) is in the kernel of \(p\). The defining kernel equality
of the quotient identifies this element with the image of a geometric
adelic point of \(G\). Applying \(e\) gives the difference condition in
`PeriodicityClass`.

`Periodicity.adelic_open` applies to \(p\), since its kernel is represented
by the connected reductive group \(G\). For any neighbourhood in \(B\),
first take its inverse image under the operation of keeping only the finite
part. Its image under \(p\) contains a neighbourhood of one. Pull that
neighbourhood back along \(k\). For a point \(t\) in it trivial at infinity,
keep only the finite part of a lift of \(k(t)\). This gives a point in the
prescribed neighbourhood, still mapping to \(k(t)\), and trivial at infinity.
