# Geometric homotopies and adelic classes

For two corrected alignments of the same torus resolutions,
`Alignment.GeometricHomotopy` expresses the six equations of
`CoeffComplex.Transport.Homotopy` on geometric points. Its formulation
comes from substituting the representative formulas in `Alignment.Induces`
into the homotopy equations and evaluating over the algebraic closure.
The source complex is $[S_{sc}\xrightarrow{f}T_{sc}\xrightarrow{vr}V]$.
Write primes on the tori of the target. The two maps lowering degree are
$H:T_{sc}\to S'_{sc}$ and $K:V\to T'_{sc}$. The last map is given by a
locally constant family of morphisms $L_\sigma:V\to S'_{sc}$, acting by
$x\mapsto L_\sigma(\sigma x)$.

`GeometricHomotopy.onClasses` constructs a homotopy for any two transports
induced by these corrected alignments. It first transfers the identities
to the geometric adeles. For the first three identities, each side is a
product of composites of geometric morphisms. By
`GeometricEvaluation.Represents.wide_eq`, equality on geometric points of
the source torus implies equality on geometric adelic points.

For the $U$ and $V$ identities put $z=\sigma x$. This turns the translated
outputs into values of the conjugates ${}^{\sigma}H$ and ${}^{\sigma}K$
at $z$, where ${}^{\sigma}H(z)=\sigma H(\sigma^{-1}z)$. For $W$, put
$z=\sigma\tau x$. In these coordinates the identity reads
\[
 W'_{\sigma,\tau}(z)=
 \frac{W_{\sigma,\tau}(z)L_{\sigma\tau}(z)}
 {({}^{\sigma}L_\tau)(z)L_\sigma(z)}.
\]
`Represents.conj` realizes the conjugates by geometric morphisms, so
`wide_eq` applies again. Evaluating at the translated adelic input then
restores each semilinear formula.

Finally `atWide_diagonal_mem` shows that each morphism preserves diagonal
points. Thus $H$, $K$ and each $L_\sigma$ give homomorphisms on the
quotients. Composing the last with the source Galois action gives the
required family on classes. Its value at a fixed class $c$ is locally
constant because both $\sigma\mapsto L_\sigma$ and
$\sigma\mapsto\sigma c$ are locally constant, the latter by
`AdelicCoefficient.isLocallyConstant_classes`. Projecting each of the six
adelic identities and applying the two `Induces` hypotheses proves the
corresponding identity on arbitrary classes by surjectivity of projection.
