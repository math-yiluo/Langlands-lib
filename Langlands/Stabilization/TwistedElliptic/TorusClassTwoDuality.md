# Degree-two duality for adelic classes of tori

For a number field \(F\) and a torus \(T/F\), write \(C(T)\) for
\(T(\bar F\otimes_F\mathbb A_F)/T(\bar F)\) with its Galois action.
`TorusClassTwoDualityStatement` asserts that one can choose additive
isomorphisms
\[
 H^2(\operatorname{Gal}(\bar F/F),C(T))
 \simeq \operatorname{Hom}(X_F^*(T),\mathbb Q/\mathbb Z)
\]
for all such \(T\), naturally in \(T\). The cohomology on the left is
computed with locally constant cochains using `CoeffComplex.degreeTwo`.
The `Additive` wrapper writes its group law additively.

For \(f:S\to T\), `Adelic.classTwoMap` applies \(f\) to the coefficients
in degree \(-2\). Naturality says that evaluating the image of a class
at a rational character \(\chi\) of \(T\) agrees with evaluating the
original class at \(\chi\circ f\).

This internal formulation comes from the degree-two Tate–Nakayama
comparison at finite splitting fields. The use of rational characters
allows the kernel of a map on cohomology to be related to the index of
character restriction in `CentralTamagawaIndex`.
