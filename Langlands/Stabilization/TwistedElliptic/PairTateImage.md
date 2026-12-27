# The image on the relative character group

`MatrixPairing.NormMark` requires the marked torus of the endoscopic
dual group to be conjugate in the ambient dual group to the image of
`dualNorm` in the ambient torus. This extra compatibility concerns the
two matrix embeddings. It is a hypothesis of the image calculation.

Write \(Z\) for the ambient dual centre and \(M\) for its character
group. With \(p:X(T)\to M\) the projection and \(i:V\to T\) the
image torus inclusion of `PairTateAmbient`, `NormMark.range_eq` gives
\[
 \operatorname{im}(-p X(i))
   = \{m\in M : m|_{Z\cap\widehat H}=1\}.
\]

## Proof

A central element belongs to \(\widehat H\) exactly when it belongs
to the marked torus. Indeed, it centralizes that torus, which is its
own centralizer in \(\widehat H\). Conjugation in the ambient group
leaves this element unchanged. `NormMark` therefore reduces membership
to the dual norm image criterion in `PairTateNorm`. Evaluating the
lifted character of the ambient torus gives `NormMark.intersection`,
which identifies the intersection with the annihilator of the signed
projection. Negation only inverts the character value.

The reverse annihilator calculation is integral. A nonzero class modulo
the image admits a character to \(\mathbb Q/\mathbb Z\) nonzero on that
class. Composition with the injective `circleChar` gives a separating
complex character. Surjectivity of the centre coordinates realizes it
by a central matrix, proving the asserted equality.
