# Common gauge normalizations from two arithmetic volume ratios

`rationalGaugeProductReduction` proves
`RationalGaugeProductReductionStatement` from
[RationalGaugeLevels](RationalGaugeLevels.md). Its hypotheses are the
simply connected volume ratio and the relative volume ratio. The proof
uses them to construct one system of local parameter volumes for a
fixed geometric character module, as required in
[RationalGaugeProduct](RationalGaugeProduct.md).

## Cancelling the cover factors

Fix the number field and a group \(G\) giving the character module.
Consider any levels \(a,b\) of dimension \(d\) on groups \(A,B\) with
`SameCharacters G A` and `SameCharacters G B`. Assume that their strip
masses \(t_a,t_b\) satisfy `HasConnectedOrder` for the respective groups.
Composing one character equivalence inversely with the other gives an
equivariant equivalence between the character modules of \(A\) and \(B\).

Write \(M_a\) for the adelic mass of the rectangle of \(a\),
\(m_{a,p}\) for the mass of its one-place slice, and
\(P_a(s)=\prod_{p\in s}m_{a,p}\). Then \(V_a(s)=t_aP_a(s)/M_a\).
[The rectangle calculation](RationalGaugeRectangle.md) gives positivity
of all these numbers. The relative hypothesis supplies two levels
\(c,f\) on simply connected covers of the derived groups, of equal
dimension to each other. It gives

\[
 \frac{V_a(s)/V_b(s)}{V_c(s)/V_f(s)}\longrightarrow t_a/t_b.
\]

The simply connected hypothesis gives \(V_c(s)/V_f(s)\to1\).
Multiplying the limits and cancelling the positive cover ratio yields
\(V_a(s)/V_b(s)\to t_a/t_b\). Multiplication by \(M_a t_b/t_a\) gives

\[
 M_b\,P_a(s)/P_b(s)\longrightarrow M_a.
\]

## Choosing the factors

In each dimension for which such levels exist, fix one of them, \(b\),
and an infinite place \(p_0\). Choose

\[
 q_{d,p}=\frac{1}{m_{b,p}}
 \begin{cases} M_b & p=p_0,\\ 1 & p\ne p_0. \end{cases}
\]

Every sufficiently large finite set of places contains \(p_0\).
Consequently the product of \(q_{d,p}m_{a,p}\) over that set equals
\(M_bP_a(s)/P_b(s)\), hence tends to \(M_a\) for **every** eligible
level \(a\) of dimension \(d\). In an unused dimension take all factors
one. This construction is `exists_common_factors`.

## The chart and complementary limits

Use \(q_{d,p}\,\mathrm{gaugeBall}(p,d,r)\) as the common parameter
volume. Given a positive connected order and a closed representation,
choose a rational Lie basis and use `exists_gaugeLevel` to obtain a
level \(a\) in this representation with the prescribed strip mass.
The Gram determinant is nonzero by `gramOf_det_ne_zero`. Multiply its
local Haar measures by \(q_{d,p}\). In the chart limit the numerator
and denominator acquire the same positive factor, leaving the limit
one. This works at both infinite and finite places.

Keep the global measure unchanged. The full adelic group is placewise,
so `IsPlacewise.boxMeasures` supplies complementary measures for the
new local measures. By `GaugeLevel.mass_eq_away_mul_prod` the mass of
the complementary slice of the rectangle at \(s\) is

\[
 M_a\Big/\prod_{p\in s}q_{d,p}m_{a,p}.
\]

Its limit is one because the denominator tends to \(M_a>0\). This
establishes `BoxMeasures.UnitLimit` with the very same compact identity
neighborhood. Together with the chart limits and the given strip mass,
this proves the conditional assertion.
