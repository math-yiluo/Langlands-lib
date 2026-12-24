# Rational points of the sharp group

Mœglin–Waldspurger I, §2.7, pp. 41–42 and II, X.6.1, p. 1220 use
\(G_\sharp=G/Z(G)^\theta\) acting on the twisted space. The following
construction gives the action in a chart at a rational origin, over a
field \(F\) of characteristic zero.

In `TwistedElliptic.Geom G`, the group of geometric points, let
\(Z=Z(G(\bar F))^\theta\). `Sharp.lifts θ` consists of \(x\) whose
image modulo \(Z\) is fixed by every element of the absolute Galois
group. Its image `Sharp.Points θ` in the quotient thus describes

\[
   G_\sharp(F)=\bigl(G(\bar F)/Z\bigr)^{\Gamma_F}.
\]

`Sharp.rational θ` takes \(G(F)\) to this group. The distinction
between the codomain and the image matters for the characters in X.6.

`Sharp.Conjugates θ a p q` says that every geometric representative
\(x\) of \(a\) satisfies \(x^{-1}p\theta(x)=q\) on geometric points.
`SharpPointsStatement` asserts existence and uniqueness of a rational
\(q\), the identity and product rules of the right action, and membership
of all commutators in the image of `Sharp.rational θ`. These assertions
unpack the action and the abelian quotient used in X.6.1 and X.6.3.
The argument applies to affine group schemes in this chart and makes no
finiteness assertion about the quotient of rational points.
