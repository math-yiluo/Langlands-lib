# A quotient of directional half shifts

This module treats the scalar part of the normalization in the comparison
following (3.14) in Arthur, *A stable trace formula I. General expansions*,
pp. 47–48. It uses the factor \(c_\alpha\) in the proof of Lemma 2.1 of
Arthur, *Canonical normalization of weighted characters*, pp. 6–7.

For the two normalized shifts \(d_+,d_-\) of a root \(\alpha\) in the
base chamber \(P\), `ShiftRatios.fixed` contributes one if \(\alpha\)
is in the chamber \(Q\), and otherwise contributes
\[
   \frac{d_-(v)}{d_+(v/2)d_-(v/2)}.
\]
`ShiftRatios.jet` takes the half-shift correction on the roots of
\(-P\), reversing the argument as well as the root. Exactly when the
sign changes, the correction contributes \(d_-(v/2)^2/d_-(v)\).
`jet_fixed` reindexes the product by negation and cancels the nonzero
terms near zero. The resulting `relative` factor for a change of sign is
\(d_-(v/2)/d_+(v/2)\).

`relative_control` assumes that for each root the latter quotient on
the chosen ray agrees as a germ with \(f_x(0)^{-1}f_x(t)\), for a
controlled family \(f\) of unit modulus at the center. It constructs
control of the relative product by inversion, freezing the inverse at
zero and finite multiplication. There is no separate growth hypothesis
on either directional shift. The existence of the controlled families
representing the quotients is an input.
