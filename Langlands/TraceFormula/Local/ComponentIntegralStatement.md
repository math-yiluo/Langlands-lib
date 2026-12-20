# Integrating over rational components

`Langlands.TraceFormula.Local.ComponentIntegralStatement` concerns a
locally compact Hausdorff second countable group \(G\) with its Borel
structure, Haar measure \(dg\) and a topological twisted space \(B\).
Fix \(p\) in the twisted space and put \(Z=Z_G(p)\). Take a subgroup
\(H\le Z\), `OrbitMeasure` data \(m,n\) for \(H,Z\) with the same
ambient \(dg\), and `Components` data. In particular both subgroups are
closed, their Haar measures are also right invariant, and the Haar
measure of \(Z\) integrates along \(H\) with counting measure on the
finite set \(H\backslash Z\). In the intended algebraic application \(H\)
is the group of rational points of the neutral centralizer. The statement
works without normality or commutation assumptions on \(H\).

For every measurable \(m.\nu\)-integrable complex density \(\varphi\) on
\(H\backslash G\) there is a measurable \(n.\nu\)-integrable function
\(\psi\) on \(Z\backslash G\) satisfying

\[
 \psi(Zx)=\sum_{Hz\in H\backslash Z}\varphi(Hzx),\qquad
 \int_{H\backslash G}\varphi\,d m.\nu
   =\int_{Z\backslash G}\psi\,d n.\nu .
\]

The sum, written `tsum`, is finite. The pushforward of \(m.\nu\) by the
projection to \(Z\backslash G\) is \(k\,n.\nu\) for
\(k=\#(H\backslash Z)\). Thus a density constant on each fiber contributes
\(k\) times that value. For a general geometric weight the whole sum is
needed.

For a multiplicative character with continuous complex values and a
continuous complex test \(f\), write \(O_H^\omega\) for `orbital` with
\(m\) and \(O_Z^\omega\) for `orbital` with \(n\). These integrals use
the character weight and no convex hull factor. Then
\(O_H^\omega(f)=0\) if \(\omega|_Z\ne1\), and
\(k^{-1}O_H^\omega(f)=O_Z^\omega(f)\) in all cases. This last assertion
uses total Bochner integrals and makes no convergence claim for an
arbitrary continuous test.

## Mathematical origin

This internal statement combines the nested quotient calculation of
`Analysis.Local.NestedQuotientFiberBound` with the component and character
conventions of `Endoscopy.SimultaneousTransfer.Centralizer`. It extends
the comparison in `centralizerIndex` to include noncommuting components.
For example in \(\mathrm{GL}_2\) with twist \(g\mapsto g/\det(g)\)
and \(p=\operatorname{diag}(1,-1)\), the exchange matrix belongs to
the twisted centralizer and acts by inversion on its diagonal torus.

The proposed derivation first uses a normalizing function for \(H\) and
two applications of quotient integration, over \(Z\backslash G\) and
then over \(H\backslash Z\). For nonnegative data the inner \(H\)-integral
of the normalizing function is one. This leaves precisely the counting
sum. Applying this calculation to the norm controls integrability, and
the four nonnegative parts of the real and imaginary coordinates give
the complex identity. Right multiplication by any \(z_0\in Z\) permutes
\(H\backslash Z\). This proves independence of the representative \(x\)
and, for the unweighted orbit with \(\omega|_H=1\), multiplies the sum
by \(\omega(z_0)\). A nontrivial value forces the sum to vanish. If the
character is already nontrivial on \(H\), the definition gives zero.
When \(\omega|_Z=1\), the pushforward formula applies directly.
