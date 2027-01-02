# The multiplier bound under central projection

Arthur, *A stable trace formula I. General expansions*, §3, pp. 36–39,
passes from cuspidal labels in (3.1) to the centrally projected forms
and uses a noninvariant multiplier estimate in Proposition 3.1.
`GlobalInput.Spectrum.LabelEnvelope` expresses the input needed for this
passage on a family of norm-one lifts $u(g)$. The multiplier variable $g$
is a smooth invariant function on a finite dimensional real inner product
space, supported in the ball of radius $N$. The transform convention is
$\widehat g(z)=\int e^{z(v)}g(v)\,dv$. The strip and support predicates
are those of `Langlands.Stabilization.Ordinary.Spectral.Multiplier`.

`radius` is the given frame's norm of the imaginary part of the label's
infinitesimal character. `selectedLabel` tests equality of the label's
character with the prescribed character on the central kernel. Only these
labels enter the two hypotheses below.

* Up to any radius there is a common finite set of possible radii for
  nonzero terms, independent of $N$ and $g$.
* Given $R,N>0$ and a positive upper bound $U$ for $|\widehat g|$ on the
  Hermitian strip of width $r$ with imaginary norm at least $R$, every
  finite sum of absolute label values above radius $R$ is bounded by
  $C e^{kN}U$.

Suppose the cuspidal series sums to the norm-one geometric value and the
chosen lifts project to the adelic extensions of the specified level tests.
`selected_radius` uses independence of the lift and central averaging to
write `JAt` as a sum of selected labels. `LabelEnvelope.project` deduces
`Envelope` for these level forms with the very same constants. For a
finite set of tail radii, restrict the summable absolute series by its
indicator, regroup by fibres, and use the triangle inequality. The bound
on each finite partial sum applies after filtering by central character.
Outside the finite set of possible radii every term in the corresponding
fibre is zero. This argument transfers the estimate and does not require
that a particular operator realizing the test family has been chosen.
