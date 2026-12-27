# Factorization over the geometric adeles

`wideCoverTorus` proves `WideCoverTorusStatement`. Write \(\rho:C\to H\)
for the simply connected derived cover followed by the inclusion of the
derived subgroup, and \(t:T\to H\) for the maximal torus.

For a geometric adelic point \(x\) of \(H\), `coverTorusCoset` in
`WideCoverTorusReduction` describes the elements \(k\) of \(C\) for which
\(\rho(k)x\) lies in the image of \(t\). Smooth surjectivity of the product
map gives local solutions in the fppf topology. The subgroup acting on
these solutions is the closed inverse image \(\rho^{-1}(T)\), which is a
torus by `derivedCoverMaximalTorusPreimage`.

Thus `GeomAdelicCoset.nonempty_of_isTorus` applies directly. Its proof
uses the vanishing of the Picard group of the geometric adeles. A global
solution \(k\) comes with \(s\) satisfying \(t(s)=\rho(k)x\), which gives
the required factorization \(x=\rho(k^{-1})t(s)\).
