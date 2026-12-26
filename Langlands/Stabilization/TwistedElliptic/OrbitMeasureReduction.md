# Orbit measures from reductivity of the stable identity component

`OrbitMeasureReductionStatement` is an implication between two propositions.

Its hypothesis concerns a number field \(F\), a connected reductive group \(G\)
over \(F\) (`IsConnectedReductive G`), an automorphism \(\theta\) of \(G\) and a
rational point \(p\). When the twisted point \(p\theta\) is quasi-semisimple
(`IsQuasiSemisimple θ p`), the identity component of its stable centralizer
\(I\) (`stable hG θ p`, from the module
`Langlands.Stabilization.TwistedElliptic.StableCentralizer`) must be connected
reductive. The hypothesis asks this for every such \(F\), \(G\), \(\theta\)
and \(p\).

Its conclusion is `OrbitMeasureStatement` from the module
`Langlands.Stabilization.TwistedElliptic.OrbitMeasure`. That statement asks,
for each such quasi-semisimple point, for closed embeddings and unique
quotient measures on \(I(\mathbb A_F)\backslash G(\mathbb A_F)\) and on
\(I^\circ(\mathbb A_F)\backslash I(\mathbb A_F)\), for every choice of Haar
measures, and for compactness of the second quotient. Both statements are in
the universe `u`.

## Origin of the hypothesis

The hypothesis is the number-field case of a theorem of Steinberg, in the form
of Kottwitz and Shelstad, *Foundations of twisted endoscopy* (1999), §1.1,
Theorem 1.1.A (1), printed p. 13. Over a field of characteristic zero, take a
quasi-semisimple automorphism of a connected reductive group, that is, one
preserving a pair \((B,T)\). The identity component of its group of fixed
points is reductive. Here the automorphism is \(\operatorname{Ad}(p)\circ\theta\).
Being quasi-semisimple in the sense of `IsQuasiSemisimple` means preserving a
Borel pair over an algebraic closure.

The stable centralizer contains the identity component of the full centralizer
and is contained in the full centralizer (`StableCentralizerStatement`). So
its identity component is the identity component of the fixed points of
\(\operatorname{Ad}(p)\circ\theta\), the group in Theorem 1.1.A. Labesse,
*Stable twisted trace formula: elliptic terms* (2004), uses this reductivity
throughout.

## Role of the implication

Beyond the following facts, reductivity is the only input needed for
`OrbitMeasureStatement`:

- the adelic points of a connected reductive group are unimodular;
- `AdelicComponentCompactStatement` (module
  `Langlands.Stabilization.TwistedElliptic.ComponentCompact`) gives
  compactness of \(I^\circ(\mathbb A_F)\backslash I(\mathbb A_F)\);
- quotient measures exist and are unique for unimodular closed subgroups.

The reductivity of \(I^\circ\) makes \(I^\circ(\mathbb A_F)\) unimodular. The
modular character of \(I(\mathbb A_F)\) is trivial on the closed normal
subgroup \(I^\circ(\mathbb A_F)\) and continuous, so it factors through the
compact quotient and is trivial. This file states the implication and does not
prove it.
