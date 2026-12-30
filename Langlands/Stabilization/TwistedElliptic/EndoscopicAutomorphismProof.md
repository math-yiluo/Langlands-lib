# The stabilizer criterion for rational endoscopic points

The theorem `endoscopicAutomorphism` proves
[`EndoscopicAutomorphismStatement`](EndoscopicAutomorphism.md).
The argument applies the [geometric stabilizer criterion](EndoscopicAutomorphismGeometryProof.md)
through `EndoscopicAutomorphismGeometryStatement.toAutomorphism`.
For each elliptic endoscopic pair \(A\) we supply two facts about its marked torus.

First, every self-equivalence of \(A\) admits a compatible isomorphism of
the marked endoscopic group. This follows from `Carries.compatible` applied
to [`weylComparison`](WeylComparisonProof.md).

Second, the endoscopic Weyl group of \(I=A.I\) lies in \(A.\mathrm{Aut}\).
Take \(w\in I.\mathrm{Weyl}\). The [Weyl comparison](EndoscopicWeylProof.md)
places \(w\) in the ambient Weyl group, and `matchesRoots_of_mem_weyl`
applies because the endoscopic root pairs form a reduced system.
For a Galois element \(\sigma\), the discrepancy
\[
  w\bigl(\sigma w^{-1}\sigma^{-1}\bigr)
\]
belongs to \(I.\mathrm{Weyl}\) by Galois stability. These three facts give
`I.Related I w`.

To see that the identity on degree-zero classes is canonical for \(w\),
use four [transport results](EndoscopicTransportReduction.md).
The comparison lifts by [`geometricLift`](LiftProof.md). Each lift admits
a correction by [`correction`](EndoscopicCorrectionProof.md), and
[`induced`](EndoscopicInduced.md) gives a cochain transport for every
such choice. By [`weylTrivial`](WeylTrivialProof.md), every induced transport
acts as the identity on degree-zero classes. This proves `I.Transports I w (.refl _)`.
The identity preserves the descended character, so `A.Carries A w` holds.
Thus \(w\) belongs to the generating set of \(A.\mathrm{Aut}\).

The geometric criterion now shows that stable conjugacy is an equivalence
relation on the rational points of the central form. For each rational torus point \(c\), the
elements satisfying `A.Fixes c` form exactly the subgroup `A.autAt c`.
Fix a comparison `A.Carries B w` and automorphisms \(u,v\) of \(A\).
For any images \(p,q\) of \(c\) under compatible isomorphisms for
\(w\circ u\) and \(w\circ v\), respectively, \(p\) and \(q\) are stably
conjugate in \(B\) exactly when \(u\) and \(v\) represent the same coset
modulo `A.autAt c ⊔ A.inner`.
