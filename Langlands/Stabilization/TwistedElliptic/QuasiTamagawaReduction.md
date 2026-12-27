# Reduction of the component normalization to its inputs

This module proves `QuasiTamagawaReductionStatement` from
`Langlands.Stabilization.TwistedElliptic.QuasiTamagawaInputs`: the component
normalization `QuasiTamagawaStatement` for stable centralizers follows from
`ConnectedTamagawaStatement`, `OrbitMeasureStatement`, reductivity of the
identity component of the stable centralizer, `LocalComponentOrdersStatement`
and `StableCovolumeStatement`. The proof is the bookkeeping by which Labesse
(2001), §1.2, pp. 410–411, defines the Tamagawa measure of a non-connected
group from that of its identity component: the measure on \(I(\mathbb A)\) is
the Haar measure whose quotient by the Tamagawa measure of
\(I^\circ(\mathbb A)\) has total mass equal to the product of local component
ratios. The module uses no axioms beyond `propext`, `Classical.choice` and
`Quot.sound`.

Throughout, \(I\) is a smooth affine group scheme over a number field \(F\),
\(I^\circ\) its identity component with inclusion `identityComponentι I`, and
`Components.mass I` is the product of local component ratios from
`Langlands.Stabilization.TwistedElliptic.QuasiTamagawa`.

## Scaling the quotient measure

`IsOrbitMeasure.smul`: if \(dq\) is the quotient measure for Haar measures
\(m\) on \(I(\mathbb A)\) and \(dg\) on \(G(\mathbb A)\), then for every
\(c\in(0,\infty)\) the measure \(c\,dq\) is the quotient measure for \(m\) and
\(c\,dg\). Each field of `QuotientIntegration.IsCompatible` is checked
directly: \(c\,dq\) is nonzero because \(c\neq0\); it is regular by
`Measure.Regular.smul`; right invariance follows from `Measure.map_smul`;
integrability of the averaged function is kept by `Integrable.smul_measure`
since \(c<\infty\); and the integral formula
\(\int_G f\,d(c\,g) = \int_{I\backslash G}\int_I f(hg)\,dh\,d(c\,\dot g)\) is
the original formula multiplied by \(c\) on both sides
(`integral_smul_measure`). Haar-ness of \(c\,dg\) is
`Measure.IsHaarMeasure.smul`.

## Uniqueness

`IsConnectedTamagawa.isHaarMeasure` and `IsQuasiTamagawa.isHaarMeasure`
extract the Haar property from the definitions.

`IsQuasiTamagawa.eq`: suppose the measure on \(I^\circ(\mathbb A)\) satisfying
`IsConnectedTamagawa` is unique and `HasOrbitMeasures (identityComponentι I)`
holds. Let \(m\) and \(m'\) both satisfy `IsQuasiTamagawa I`, with connected
measures \(m_0\), \(m_0'\) and quotient measures \(dq\), \(dq'\). Then
\(m_0'=m_0\). Haar uniqueness on the locally compact group \(I(\mathbb A)\)
(`Measure.isMulLeftInvariant_eq_smul`) gives \(m' = k\,m\) with
\(k\) = `Measure.haarScalarFactor m' m`; \(k\neq0\) because \(m'\) gives
positive mass to the nonempty open set \(I(\mathbb A)\). By the scaling lemma
\(k\,dq\) is a quotient measure for \(m_0\) and \(m'\), so uniqueness of
quotient measures in `HasOrbitMeasures` gives \(dq'=k\,dq\). Both quotient
measures have total mass `ENNReal.ofReal (Components.mass I)`, which is
positive and finite, so \(k\cdot\mathrm{mass}=\mathrm{mass}\) forces \(k=1\)
(`ENNReal.mul_left_inj`), and \(m'=m\).

## Existence and the Tamagawa number

`quasiTamagawa_of_inputs`: for a smooth affine \(I\) over \(F\), assume

- `Components.HasLocalOrders I`;
- a unique measure on \(I^\circ(\mathbb A)\) satisfying `IsConnectedTamagawa`;
- `HasOrbitMeasures (identityComponentι I)`;
- `HasCompactOrbit (identityComponentι I)`, compactness of
  \(I^\circ(\mathbb A)\backslash I(\mathbb A)\);
- `HasCovolumes I`.

Then `HasLocalOrders I`, `0 < Components.mass I` (from
`Components.mass_bounds`), there is a unique measure satisfying
`IsQuasiTamagawa I`, and every such measure has a unique Tamagawa number.

For existence, take the connected Tamagawa measure \(m_0\) and the quotient
measure \(dq\) for \(m_0\) and the Haar measure `Measure.haar` on
\(I(\mathbb A)\). The quotient is compact and \(dq\) is regular, so
\(0<dq(\text{univ})<\infty\). Put
\(c = \mathrm{ofReal}(\mathrm{mass}\,I)/dq(\text{univ})\in(0,\infty)\). By the
scaling lemma \(c\,dq\) is the quotient measure for \(m_0\) and
\(c\cdot\)`Measure.haar`, and its total mass is
\(\mathrm{ofReal}(\mathrm{mass}\,I)\) (`ENNReal.div_mul_cancel`); so
\(c\cdot\)`Measure.haar` satisfies `IsQuasiTamagawa I`. Uniqueness is
`IsQuasiTamagawa.eq`. For a measure \(m\) satisfying `IsQuasiTamagawa I`,
`HasCovolumes I` applied to the Haar measure \(m\) gives a covolume \(t\),
hence `HasTamagawa I m t`; uniqueness of \(t\) is `IsCovolume.unique`.

## The statement

`quasiTamagawaStatement_of_inputs` applies `quasiTamagawa_of_inputs` to the
stable centralizer `stable hG θ p` of a rational point \(p\) with
\(p\theta\) quasi-semisimple. Its connected Tamagawa measure comes from
`ConnectedTamagawaStatement` applied to the identity component, which is
connected reductive by the reductivity hypothesis; `OrbitMeasureStatement`
supplies `HasOrbitMeasures` and `HasCompactOrbit` for the identity
component; and the local orders and covolumes come from the remaining two
hypotheses. `quasiTamagawaReduction` is `QuasiTamagawaReductionStatement`:
it specializes `LocalComponentOrdersStatement` to the stable centralizer and
calls `quasiTamagawaStatement_of_inputs`.

## References

- J.-P. Labesse, *Nombres de Tamagawa des groupes réductifs quasi-connexes*,
  Manuscripta Math. 104 (2001), 407–430; §1.2, pp. 410–411.
