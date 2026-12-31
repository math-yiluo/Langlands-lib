# A local moment problem and a comparison at good places

`SphericalComparisonReductionStatement` proposes two sufficient inputs to
[the power trace comparison](TamagawaHeckePowers.md). Both concern the local
points \(L=A(F_v)\) at a finite place of a number field. The first is local
in its conclusion. The second compares global operators while the test at
\(v\) varies. They use the same local Hecke algebra and can be applied at one
place because the first conclusion holds outside every prescribed finite set
and the second holds off one finite set.

## Local condition

`AuxiliarySphericalMomentsStatement` concerns a simply connected group \(A\)
which is not quasi-split. Affineness is recorded explicitly for the topology
on its local points. For infinitely many finite places, `HasSphericalMoments`
asks for a compact open subgroup \(K\), a Haar measure \(\nu\) with
\(\nu(K)=1\), and a bi-\(K\)-invariant Hecke function \(b\) with
\(\int_L |b|\,d\nu\le 1\). Write \(p=b^* * b\), with convolution for this
measure and \(b^*(x)=\overline{b(x^{-1})}\). Then
\[
   m_k=\Re p^{*k}(1)
\]
must satisfy `HasLaurentMoments`. Here the zeroth convolution power is the
corner unit, the indicator of \(K\) for this normalization. Thus \(m_0=1\).
The condition uses an absolutely continuous parameter law and the positive
Laurent degree in one coordinate specified in `TamagawaHeckePowers`.

## Global condition

`GoodPlaceTraceComparisonStatement` takes the Hasse principle, group,
normalizations, lower-dimensional hypothesis, inner form and pair of
fundamental domains of `KottwitzHeckePowersStatement`. Again affineness of
\(A\) is explicit. At all but finitely many finite places, for **every**
compact open \(K\) and Haar measure normalized as above, there must be a
single real-valued function \(r\) on the Hecke corner. Both groups must
satisfy `GaugeLevel.HasCornerTrace` with this same \(r\).

On either side use the complex Hilbert space for the level's full adelic
measure restricted to its domain. For each function \(c\) in the local corner
there must be operators \(R(c), T(c)\) and a continuous compactly supported
adelic test \(g_c\). The conditions on their products are
\[
  R(c*d)=R(c)R(d),\qquad R(c^*)=R(c)^*,\qquad
  \|R(c)\|\le\int_L |c|\,d\nu,\qquad
  T(c*d)=T(c)R(d)=R(c)T(d).
\]
These requirements leave additivity and preservation of the unit unspecified.
The operator \(T(c)\) must be trace class and act by the rational kernel of
\(g_c\), almost everywhere for each input vector. For the strip volume \(t\)
on this side of the comparison the real normalizations are
\[
   \Re g_c(1)=\Re c(1),\qquad
   \Re\operatorname{Tr}(T(c))=t\Re c(1)+r(c).
\]
The first group supplies the local indexing algebra on both sides. An
identification of the two local groups, when used to construct these
families, is part of the mathematics of the comparison.

## Origin and scope

The model is R. Kottwitz, *Tamagawa numbers*, Ann. of Math. 127 (1988),
§4, pp. 641–643. Kottwitz matches stable orbital terms and varies a spherical
function at one unramified place with a hyperspecial subgroup. The statements
here are internal. They separate the local Plancherel calculation from the
global comparison, require an operator realization on the actual domains,
and ask for variation over arbitrary compact open corners at good places.
The latter is motivated by the matching of corresponding local functions
under an inner identification outside the exceptional set. The two-sided
product rule models convolution when the other local factors are fixed.
It suggests taking \(T(1)\) as base operator and \(R(p)\) as positive
contraction. This module states the reduction and supplies no arithmetic
comparison or local moment calculation.
