# Finite products and relative covolumes

These are internal comparison statements for the normalization problem in
[RationalGaugeProduct](RationalGaugeProduct.md). They separate the simply
connected volume calculation from the calculation relative to the simply
connected cover of the derived group.

## The finite product

`additiveBall` takes the mass of the radius \(r\) open ball about zero in
\(K^d\) for a fixed Borel additive Haar measure. `gaugeBall` uses this
choice at every completion. Only ratios between equal dimensions will
enter the comparisons, so the same additive measure occurs on both sides
at each place.

For a connected reductive group \(A\) over a number field \(F\),
`GaugeLevel A d` includes a closed matrix representation and the images
\(X_i\) of a basis of the rational Lie kernel of size \(d\) under its
differential. The local Haar measures \(m_p\) on the one-place subgroups
satisfy `GaugeMeasureAt` for these matrices and `gaugeBall`. Thus each
has the additive ball mass as its leading term in one chart with the
specified tangent matrices.

Independently take a Haar measure on the top adelic subgroup. Write \(m\)
for its pushforward and \(t\) for its positive strip covolume in the sense
of [ConnectedTamagawa](ConnectedTamagawa.md). The final datum is a compact
identity neighborhood \(K\) with membership tested place by place. Let
\(K_p\) be its preimage in the subgroup supported at \(p\). For a finite
set \(s\) of places, `GaugeLevel.volume` is

\[
  V_A(s) = \frac{t}{m(K)}\prod_{p\in s} m_p(K_p).
\]

This expression comes from rescaling \(m\) so that \(K\) has the indicated
finite product as its mass. The factor \(t/m(K)\) removes the arbitrary
scale of the adelic Haar measure. The definition imposes no convergence
condition and no relation between \(t\) and the cohomological order.

## The two arithmetic assertions

All limits are over finite sets ordered by inclusion.
`SimplyConnectedGaugeRatioStatement` asks for \(V_A(s)/V_B(s)\to 1\)
for any two simply connected semisimple groups with levels of the same
dimension. This is the ratio version of the assertion that the simply
connected Tamagawa number is one. It does not specify an absolute
additive normalization.

`RelativeGaugeRatioStatement` takes two levels of the same dimension on
connected reductive groups \(A,B\) with isomorphic geometric character
modules including Galois action. Write \(v,w\) for any positive values of
`HasConnectedOrder` for the two groups. It asks for groups \(C,D\) covering
their respective derived groups and levels of some common dimension on
\(C,D\) such that

\[
  \frac{V_A(s)/V_B(s)}{V_C(s)/V_D(s)} \longrightarrow \frac{v}{w}.
\]

`CoversDerived` requires an actual derived subgroup inclusion and a
simply connected covering map. The displayed quotient compares the
relative numbers for \(A\) and \(B\), keeping their cover factors. This
formulation is motivated by cancellation of the convergence factors
attached to the common character module. Establishing this limit,
including the cohomological value, is part of the arithmetic assertion.

## Passage to a common normalization

`RationalGaugeProductReductionStatement` says that these two assertions
imply `RationalGaugeProductStatement`. To see the origin of the reduction,
choose levels with \(t=v\) and \(t=w\). The two limits together predict
that the quotient of the finite products of local masses tends to the
quotient of the adelic masses of the two rectangles. Thus for each
realized dimension one can use one reference rectangle, divide each
local measure by its reference local mass, and include the reference
adelic mass at a single place. With these corrections the finite product
for every rectangle should tend to its adelic mass. The box formula then
gives precisely the unit limit on the complementary factors.
