# Locally trivial classes on field covers

Fix a number field \(F\), an algebraic closure \(K\), a group scheme
\(G/F\) and an intermediate field \(E\) of \(K/F\). `HasseLevel G E`
is the quotient of the everywhere locally trivial cocycles on the cover
\(\operatorname{Spec} E\to\operatorname{Spec} F\) by cohomology on that
cover. Local triviality is tested on the pullback cover over each
completion of \(F\).

`HasseLevel.inclusion` refines the cocycle along the map from the cover
by \(K\) to the cover by \(E\). Refinement preserves local triviality
and cohomology. Since the cover by \(K\) is faithfully flat and
quasi-compact, `Cocycle.Cohomologous.of_refine_fpqcCover` reflects
cohomology. This gives an embedding into `NumberFieldHasseKernel F G`.
The analogous descent of a trivialization gives `inclusion_mk_eq_trivial`.

For smooth affine \(G\), `HasseLevel.exists_level` uses
[`NumberFieldHasseKernelGaloisLevel.exists_level`](../../GroupScheme/Rational/NumberFieldHasseKernelGaloisLevel.md)
to place each global class in the image of some finite Galois level.
Consequently `HasseLevel.hasse_iff` identifies triviality of the global
kernel with the assertion that on every such level each locally trivial
cocycle is a coboundary. This supplies the finite-cover criterion for
the Hasse condition in [the order comparison](HasseOrder.md).
