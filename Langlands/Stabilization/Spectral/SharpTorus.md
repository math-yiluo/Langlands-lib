# Trivial sharp parameter in the split case

`SharpTorusStatement` isolates the dual group argument on pp. 1221–1222
of Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
X.6.1(iii). The parameter uses I.2.7, p. 42, equation (2) and the
subsequent sequence for the centre.

`Sharp.SplitLift` works in a split presentation of an `EndoscopicDatum`
\(N\), with ambient based root datum \(B\) and pinned action \(\hat\theta\).
Here `torus` places the dual torus in matrix coordinates and reflects
centrality. The image of the connected fixed torus lies in \(N\)'s dual
group. The map `cover` and automorphism `aut` model the simply connected
cover of the derived group and the lift of conjugation by \(N.s\).
The coordinates on its torus use the simple coroots of the dual datum.
The required compatibility and the connectedness of the fixed subgroup
of the lift are explicit hypotheses.

Over each Weil element \(w\) the matrix part of a chosen lift is
\(z(w)\pi(x(w))\), with \(z(w)\) central. Its defect is defined by
\(\operatorname{aut}(x(w))=a_{\rm sc}(w)x(w)\).
`SplitLift.parameter` is the image of \((z(w),a_{\rm sc}(w))\)
in `Local.DualTwist.Sharp`, after projection of the first coordinate
modulo the connected fixed torus. The quotient identifies the pairs
\((\pi(c),c/\hat\theta(c))\) with the identity for central \(c\)
on the simply connected cover.

If this parameter is pointwise trivial, the matrix part of every
element of the endoscopic subgroup belongs to \(N\)'s dual group.
For an elliptic datum with commutative dual group this forces the
simple system of \(B\) to be empty. These conclusions use only the
displayed data and relations. In particular the implication from a
trivial local character to a trivial parameter in split coordinates
belongs to the local duality input of the application.
