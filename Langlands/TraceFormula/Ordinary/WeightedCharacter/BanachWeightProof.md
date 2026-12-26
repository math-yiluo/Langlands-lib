# Proof of smooth extension for Banach-valued chambers

`banachWeight` proves `BanachWeightStatement` at all universe levels. The
argument uses the scalar theorem `Langlands.GMFamily.smoothExtension`
and the transverse integration method of the module
`GMFamilySmoothDivision`. Clearing all chamber denominators at once
follows the approach of the module `GMFamilySchwartzExtension`.

## Division with scalar extensions

Fix a set \(D\). Suppose \(g\) is smooth with values in a complex
Banach space, \(g=p f\) on \(D\), and \(p\) never vanishes there.
Suppose every continuous complex linear functional applied to \(f\)
has a continuous extension from \(D\). A smooth scalar multiplier \(p\)
has the property `Divisor` if these hypotheses imply a smooth extension
of \(f\) from \(D\).

Constants have this property, and it passes to products. For \(pq\),
first divide by \(p\), using the continuous scalar extensions multiplied
by \(q\). Then divide the smooth result by \(q\). This allows repetitions
of the same factor.

Now let \(D\) be dense and \(p=i\ell\) with \(\ell\) real linear
(`divisor_linear`). Every continuous functional applied to \(g\)
vanishes on the kernel of \(\ell\) by density and the scalar extension
hypothesis. Applying a norming functional at each point gives vanishing
of \(g\) there. Since \(p\) does not vanish at a point of the nonempty
set \(D\), \(\ell\ne 0\). Choose \(e\) with \(\ell(e)=1\), put
\(b(x)=x-\ell(x)e\), and use the fundamental theorem of calculus along
the segment from \(b(x)\) to \(x\). The smooth quotient is
\[
 i^{-1}\int_0^1 Dg(b(x)+t\ell(x)e)[e] \,dt.
\]
Smoothness follows from smooth dependence of the interval integral on
its parameter (`Langlands.Analysis.contDiff_intervalIntegral_of_joint`).
Cancellation on \(D\) identifies the quotient with \(f\).

## Application to the chamber sum

For global smooth chamber functions, let \(D\) be the common
nonvanishing set `regular`, which is dense by `dense_theta_domain`.
Each \(\theta_S\) has the division property by its factorization into a
constant and imaginary linear forms. The numerator
\[
 g(\Lambda)=\sum_S \left(\prod_{T\ne S}\theta_T(\Lambda)\right)c_S(\Lambda)
\]
is smooth. On \(D\) it equals the weighted sum multiplied by the product
of all denominators. Each scalar projection of the family is a scalar
\((G,M)\)-family, so the scalar extension theorem supplies the required
continuous extensions; `map_weightedSum` identifies the projection of
the weighted sum with the scalar weighted sum. Division gives
`smooth_extension`.

For germs, multiply every chamber by the same smooth bump supported
where the hypotheses hold and equal to one near zero (`cutoff`). The
resulting family satisfies the global hypotheses. Its extension agrees
locally on \(D\) with the original sum. Continuity yields convergence in
norm, and applying a continuous linear functional commutes with this
limit and, by `map_weightedSum`, with the finite sum.
