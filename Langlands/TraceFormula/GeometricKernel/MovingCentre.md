# The moving central quotient and its Jacobian

Let \(Z\) be the canonical positive split centre, let \(U=Z^\theta\), and
write \(V\) for the real dual of the rational characters of \(G\). The
linear action \(t\) on \(V\) is `realCharacterDualMap` for the twist.
The quotient \(V/\ker(t-1)\) and the endomorphism induced on it by \(t-1\)
are `MovingHaar.Space` and `quotientDifference` in
`Langlands.Stabilization.TwistedElliptic`.

`movingCoordinates` chooses linear coordinates on this finite-dimensional
quotient. `movingLog` is the positive central logarithm followed by the
quotient map in these coordinates. The fixed logarithm criterion of
`FullCentralizer` identifies its fibres with the left cosets of \(U\).
A linear right inverse of the coordinate projection, followed by the
inverse positive-centre logarithm, gives a continuous section. Thus
`movingChart` identifies \(U\backslash Z\) homeomorphically with the
coordinate space. Right translation on the quotient becomes addition.
Consequently `CentreMeasures.movingHaar`, the image of the compatible
quotient measure, is additive Haar.

Under `SplitRegular`, the induced endomorphism is invertible. Conjugating
it by the chart gives `movingShift`. On representatives this is
\([z]\mapsto[\theta(z)z^{-1}]\) by naturality and additivity of the
logarithm. `CentreMeasures.map_movingShift` transports
`MovingHaar.pushforward` back from coordinates, giving
\[
 (\mathrm{movingShift})_*\,d\dot z
   = |\det(\overline{t-1})|^{-1}\,d\dot z .
\]
This holds for every compatible choice of the fixed and moving measures.
