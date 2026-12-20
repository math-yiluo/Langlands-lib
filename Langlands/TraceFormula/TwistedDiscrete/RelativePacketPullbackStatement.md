# Transport of relative wave packets and closed parabolic spectra

Let $X,Y$ be `InducingParabolic` data for the same connected reductive group
$G$ over a number field, with parabolic subgroups $P,Q$ respectively. Ambient
induction data and Levi groups may differ. Suppose $\tau$ is an automorphism
of $G$ over the field and $e:Q\to P$ is an isomorphism over $\tau^{-1}$.
The inverse automorphism takes the target compact into the source compact.
Let $\chi$ be a continuous unitary character trivial on $A_G G(F)$ and
$\nu$ a real **relative** parameter of $Q$. Put $b(\lambda)=e^*\lambda+i\nu$.

`RelativePacketPullbackStatement` is a reduction with two further hypotheses.

* `shiftedSection` at $\nu$ carries all square-integrable inducing forms of
  $X$ into those of $Y$. This includes the automorphic conditions in
  `IsSquareIntegrableInducedForm`.
* For each source threshold $R$ there is a target threshold $S$ such that
  regularity of $b(\lambda)$ at $S$ for $Y$ implies regularity of $\lambda$
  at $R$ for $X$. Here regularity means the strict inequalities of
  `ParabolicRootPresentation.IsRegularParameter`.

The conclusion on adelic points sends every relative wave packet $\Theta$
of $X$ to the relative wave packet $(\chi\Theta)\circ\tau^{-1}$ of $Y$.
On $L^2([G])$ form $U$ by multiplying by $\chi$ and then applying
`canonicalL2Iso` for $\tau^{-1}$. If $f$ has representative
$z\mapsto\Theta(z.\mathrm{out})$ almost everywhere, $Uf$ has the analogous
representative for the transported packet. Finally $U$ maps `parabolicSpectrum`
for $X$ into `parabolicSpectrum` for $Y$. The direction here is inclusion.
The statement does not choose the shift, establish its two extra hypotheses,
or compare the symmetric spectral fields fibre by fibre.

## Derivation

The comparison comes from `IsRelativeWavePacket` in `AdelicParabolicSpectrum`
and the transport of the Eisenstein sum in `EisensteinPullbackStatement`.
The inverse isomorphism on adelic points preserves $A_G$ by functoriality
of `canonicalSubgroup`. Thus the linear part $e^*$ identifies the relative
real parameter spaces, by pairing with the parabolic logarithm on the
preimage of $A_G$. For source coordinates $r$, take target coordinates
$s=e^*r$ and write $\nu=s(t)$. Replace a coefficient $c(x)$ by $c(x-t)$.
Translation preserves smooth compact support and `spectralMeasure` in these
coordinates. In particular this choice requires no determinant factor.

For a continued Eisenstein family $E$ use
\[
 E'(\zeta,g)=\chi(\tau^{-1}g) E(b^{-1}\zeta,\tau^{-1}g).
\]
An affine complex change of coordinates transports meromorphy and the
domain of holomorphy, including the imaginary axis. The two hypotheses
ensure that the new family has the required inducing forms and agrees with
the corresponding sum in a regular region. Substituting $x+t$ in the
new packet integral yields the stated pullback.

To pass to $L^2$, `RelativeWavePacketDescentStatement` permits a change of
representative. The scalar in `map_canonicalMeasure` for an automorphism
must be one by evaluation on the whole quotient, since `canonicalMeasure`
has finite positive mass for a connected reductive group. This removes the
normalizing scalar in `canonicalL2Iso`. Linearity and continuity then extend
the inclusion from the packet generators to the closed span.
