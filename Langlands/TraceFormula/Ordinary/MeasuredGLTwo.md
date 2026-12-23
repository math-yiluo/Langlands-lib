# Ordinary discrete data for the measured rational GL₂ Borels

The specialization uses three geometric hypotheses from
`Langlands.Stabilization.Spectral`. `GLTwoFamilyStatement` gives measured
opposite Borels for \(\mathrm{GL}_2/\mathbb Q\), the normalizer description and
a proper family for the identity twist. `LeviHeightActionStatement` gives the
unique action on the height space. `GLTwoCoefficientStatement` calculates the
regular classes and their coefficient for measured inducing parabolics with
the given rational Levi. The construction also takes Euclidean coordinates
on the real character dual and a Cartan frame for the radius.

`MeasuredGLTwo.borels` chooses the measured pair, and `parabolics` specializes
the family to `ordinaryDatum`. The identities `diagonal` and `upper` give the
rational Levi image and the adelic unipotent image of the upper Borel.
`exchange_calculation` transfers the normalizer description across `diagonal`
and applies the measured coefficient calculation. The rational Weyl order is
two, the identity has determinant zero, and the permutation matrix represents
the only regular class. On the height quotient the determinant of the
exchange minus the identity is \(-2\). Thus the Weyl factor and the absolute
inverse determinant both contribute \(1/2\).

`data` constructs `Ordinary.DiscreteData` with the common induction data of
the Borels. Properness and the nonzero Weyl order give the required properness
and finiteness fields. The unique height action supplies the remaining field.
The ordinary construction then realizes the standard operator at zero.

Write \(D\) for `data` and \(j\) for `exchangeIndex`. By `index_eq` every
proper pair equals \(j\), so `proper_sum` evaluates any weighted proper sum as
one quarter of its value at \(j\). In particular `aDisc` and `trace` give

\[
 D.a_{\rm disc}(\pi)=a_G(\pi)+\tfrac14 a_j(\pi),\qquad
 D.\operatorname{tr}_t(k)=\operatorname{tr}_{G,t}(k)
      +\tfrac14\operatorname{tr}_{j,t}(k).
\]

Here \(a_G,a_j\) and the two traces are those of the ordinary main and proper
`TraceTerm`s. The traces use the same set `D.atRadius t` and the same
norm-one measure, assumed finite on compact sets. These are finite algebraic
identities. The trace-class and character expansion estimates remain separate
analytic conditions.
