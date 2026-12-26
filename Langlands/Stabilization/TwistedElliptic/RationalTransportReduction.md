# Assembling the canonical comparison for a rational prenorm

`rationalTransportReduction` proves `RationalTransportReductionStatement`
from `RationalTransportSteps`. Given III.4.9 (`SpecialPrenormStatement`),
the eight rational steps and the two general statements of
`InducedTransport`, it derives `RationalTransportStatement`, the Library's
form of Labesse's Lemma IV.2.1.

## The helper `ThreeTori.classEquiv`

For complexes of tori \(X\) and \(Y\), `ThreeTori.classEquiv` turns a
homomorphism \(f\colon H^0(X)\to H^0(Y)\) of degree-zero class groups that
is bijective, continuous and open into a topological group isomorphism.
The underlying multiplicative equivalence is `MulEquiv.ofBijective`.
Continuity of the inverse comes from `Equiv.toHomeomorphOfContinuousOpen`.
`ThreeTori.classEquiv_apply` records that the isomorphism acts as \(f\).

## The proof

Fix \(p\), \(w\) and \(q\) with \(w\,\psi(p\theta)\,w^{-1}=q\theta^*\),
and a special \(L\)-pair \(A\) with point \(q\) whose cochain is the
translated cochain of \(w\).

1. The translate of \(p\) is the point of \(A\), so
   `RationalQuasiSemisimpleStatement` gives `IsQuasiSemisimple θ p`.
2. Since \(p\theta\) is quasi-semisimple, `SpecialPrenormStatement`
   gives `SpecialPrenormConclusion` at \(p\). Apply its second part to
   the special pair \(A\), which is a prenorm of \(p\) with transporter
   \(w\). This yields `D.IdentifiesInner hG p A.point w`, and
   `A.point = q` rewrites it to the form in `RationalPrenormData`. The
   four facts of `RationalPrenormData` now hold.
3. `RationalEllipticStatement` gives the ellipticity clause.
4. For torus resolutions \(T\) and \(R\), choose an alignment \(A_0\)
   (`RationalAlignmentStatement`), a correction \(B_0\)
   (`RationalCorrectionStatement`) and a transport \(\varphi_0\) induced
   by them (`InducedTransportStatement`). `InducedBijectiveStatement` and
   `RationalContinuityStatement` show that \(\varphi_0\) is bijective,
   continuous and open on \(H^0\). Then \(C\) is
   `ThreeTori.classEquiv` of \(\varphi_0\) on \(H^0\).
5. `TorusResolution.Canonical`: \(A_0\) witnesses that an alignment
   exists. Every alignment has a correction
   (`RationalCorrectionStatement`) and an induced transport
   (`InducedTransportStatement`). Any induced transport \(\varphi\) is
   homotopic to \(\varphi_0\) by `RationalHomotopyStatement`, so
   `Homotopy.onH0_eq` gives \(\varphi\) the same map on \(H^0\) as
   \(\varphi_0\), that is, \(C\).
6. `Enlargement.Compatible`: after rewriting \(C\) as \(\varphi_0\) on
   \(H^0\), its two clauses are `RationalAmbientCompatibilityStatement`
   and `RationalClassCompatibilityStatement` for \(\varphi_0\).

The theorem raises `maxHeartbeats` to \(10^6\). The heartbeat limit
applies to the whole declaration, and elaborating the many instantiated
hypotheses over the torus resolutions exceeds the default limit.
