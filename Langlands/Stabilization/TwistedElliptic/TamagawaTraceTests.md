# Local estimates and simple trace tests for the absolute volume

`TamagawaTraceReductionStatement` separates three arithmetic and analytic inputs
to the [absolute volume formula](SimplyConnectedTamagawaOne.md). These are
internal statements. The third uses the comparison in R. Kottwitz, *Tamagawa
numbers*, Ann. of Math. 127 (1988), §4, pp. 640–643, as its model. It asks
for a restricted family of tests and makes extra analytic requirements explicit.

## Local factors and the quasi-split case

For a [level](RationalGaugeLevels.md) write \(m\) for its adelic measure on the
full group, \(K\) for its rectangle, and \(c_F\) for `unitBallCovolume F`.
`GaugeLevel.localFactor` is the local slice mass of \(K\) divided by the
additive closed unit ball mass in the same dimension. `ProductNormalized`
requires the product of these factors to converge to \(m(K)c_F^d\). This
specifies a scale for \(m\), leaving the strip covolume \(t\) to be calculated.

* `SemisimpleGaugeEstimateStatement` asks that at all but finitely many
  finite places \(v\) the factor differ from one by at most \(Cq_v^{-2}\),
  where \(q_v\) is the absolute norm of the prime ideal and \(C>0\) may
  depend on the level. Its motivation is the good reduction formula
  \(\#G(k_v)/q_v^d\) and the absence of degree-one invariants for a
  semisimple group. The estimate includes the passage from the rational
  gauge and the rectangle to the good local masses. It applies also to
  semisimple groups with nontrivial fundamental group.
* `QuasiSplitGaugeVolumeStatement` asks for \(t=1\) for every such
  product-normalized level on a **simply connected quasi-split** group.
  This is the quasi-split computation used on p. 643, expressed in the
  closed ball convention of the absolute volume formula.

## Paired tests on actual adelic groups

`KottwitzGaugeTraceTestsStatement` compares a simply connected group which
is not quasi-split with the model of a `QuasiSplitInnerForm`. It assumes
`NumberFieldHassePrincipleStatement` and the value one for product-normalized
levels on simply connected groups of strictly smaller Lie dimension over the
same field. The dimension is the size of the Lie basis in a level. The Hasse
principle includes type \(E_8\). Kottwitz excludes \(E_8\) in his stated
theorem and explains the dependence on the Hasse principle on pp. 629–630.
The comparison here includes all types.

For \(b,x\in [0,1]\) and \(n\in\mathbb N\), put
\(P_{b,n}(x)=(1-(x-b)^2)^n\), called `tracePeak`. On each group
`GaugeLevel.HasTraceTests` asks for a rational fundamental domain \(D\)
and real continuous compactly supported adelic functions \(f_{b,n}\).
The two groups use the same probability measure \(\nu\) on \([0,1]\)
vanishing on singletons. Each family must satisfy

\[
  f_{b,n}(1)=\int P_{b,n}\,d\nu,\qquad
  \int_D \sum_{g\in G(F)} f_{b,n}(x^{-1}gx)\,dm(x)
      =\sum_i c_i P_{b,n}(s_i).
\]

The rational points in the sum are their image in the adelic group.
The diagonal sum is required to be summable at each point. Its difference
from the identity term, `traceRemainder`, must be integrable on \(D\).
The coefficients \(c_i\) are real and summable, the parameters \(s_i\)
belong to the unit interval, and both sequences are fixed as \(b,n\) vary.
They may differ on the two groups. The last requirement equates the two
integrals of `traceRemainder` for every \(b,n\).

The motivation is to vary a spherical test at the auxiliary unramified
place on p. 643. One can seek these polynomials in a bounded self-adjoint
Hecke operator scaled to have spectrum in the unit interval. Evaluation
at the identity should give the projected Plancherel law after normalizing
the constant test. The test construction must ensure this projection gives
singletons mass zero. The discrete expansion should come from the cuspidal
trace, taking real parts, and equality of the nonidentity terms from the
comparison on pp. 641–643. This formulation requires an integrable
diagonal realization of the trace. It does not identify a truncated
geometric distribution with that integral by definition. The choice of
operator, the two expansions, the integrability and the matching are
mathematical obligations of the paired-test statement.

The polynomials recover the individual masses of the discrete expansions
as \(n\) tends to infinity. At \(n=0\) they give the constant function
one. This explains why the limited family can suffice to compare the two
covolumes. The statements in this file do not supply the three inputs.

The source for the comparison is `kottwitz-1988-tamagawa-numbers`,
SHA-256 `c2d49683af6aa19ac0796a54dfacec4801f17af0ce83d098bf9505ac32c9389c`,
pp. 629–630 and §§4–5, pp. 640–645.
