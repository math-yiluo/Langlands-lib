# Triviality of endoscopic Weyl transport on degree-zero classes

`weylTrivial` proves `WeylTrivialStatement` of
[EndoscopicTransportReduction](EndoscopicTransportReduction.md). This
is the action on the three-term model for the comparison used by
J.-P. Labesse, *Stable twisted trace formula: elliptic terms* (2004),
§IV.3, p. 517, immediately before Definition IV.3.1
(`labesse-2004-stable-twisted-elliptic-terms`, PDF SHA-256
`e129df3620e371648920cf948198ee0afdf1dcb806edac2c51be28359f15668f`).
Labesse uses the trivial action of the Weyl group of the pre-endoscopic
group on its abelianization. The formulation here concerns every
corrected lift of an element of `I.Weyl` and every transport induced
by that lift and correction on the adelic classes of
$[A\to T_{\rm sc}\to V]$.

Let $I$ be good. For the given lift, the ambient conjugation and its
action on the quotient torus meet the hypotheses of
`WeylCorrection.decompose` from
[EndoscopicCorrectionProof](EndoscopicCorrectionProof.md). This gives geometric maps $H,k$ splitting
the displacement of the full torus map $t$ as $t-1=r(fH+kv)$, with
$H$ trivial on central points. Here $f$ is the first differential,
$r$ is the map from the covering torus and $v$ is the quotient by the
fixed subgroup.

For the specified correction, `WeylHomotopy.kills_fixed` proves that
$D_\sigma=Z_\sigma-({}^\sigma H-H)$ kills the kernel of $v$ on geometric
points. Thus `WeylCorrection.factor_v` gives $K_\sigma$ with
$K_\sigma v=D_\sigma$. The latter family $D$ is locally constant by the
correction hypothesis on $Z$ and `WeylCorrection.lc_conjugate` for $H$.
Precomposition with $v$ is injective, so local constancy passes to $K$.

Finally [WeylHomotopyClasses](WeylHomotopyClasses.md) gives a homotopy
with the identity transport for this particular correction. The argument
uses one splitting for the given Weyl element. It requires no choice of
compatible corrections or transports for individual generators.
