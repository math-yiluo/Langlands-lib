# Central intersections for norm markings

Fix a twisted matrix \(L\)-group and a quasi-split chart over a number
field. Consider two matrix pairings \(P,Q\) for elliptic endoscopic data
\(U,V\), possibly with distinct cocycles. `CompatibleEmbedding P Q`
requires that the two ambient models embed the dual of the **second**
maximal torus by maps conjugate in the ambient dual group. Equality of
these maps suffices by `CompatibleEmbedding.of_eq`.

Suppose both marked tori agree with their respective dual norm images
up to ambient conjugacy (`NormMark`). In particular, the norm equality
in `AmbientMarking` implies this condition by taking the identity as
conjugator. Then `NormMark.central_iff` proves
\[
  z\in \widehat U \quad\Longleftrightarrow\quad z\in\widehat V
  \qquad (z\in Z(\widehat G)).
\]

Indeed `central_mem_mark` detects membership on the marked torus. Since
ambient conjugation fixes \(z\), any preimage under the full torus
embedding tests membership by the dual norm criterion
(`NormMark.mem_of_embedding`). Take the preimage from the center
coordinates for \(Q\). Compatibility allows its use in the first model
at the second torus. Choose a geometric comparison respecting the twist
by `EndoscopicTorus.nonempty_twistComparison`. The first dual model's
comparison law shows that pullback along this comparison gives a preimage
of the same \(z\) at the first torus. The two tests agree by
`TwistComparison.mem_dualNorm_iff`, using finite order from each matrix
realization.

With a reductive ambient model and diagonal Cartan hypotheses for the
two data, `NormMark.transportIndices` now applies the component
equivalence and overlap equality of `DiagramTransport`. It retains the
rational point, its resolution, and the intermediate additive group.
`NormMark.transportDiagram` gives the corresponding implication for
`HasDiagram`. These results are derived from the norm and component
comparisons and require no identification of the two rational tori.
