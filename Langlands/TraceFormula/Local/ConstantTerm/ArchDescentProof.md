# Descent on full archimedean orbital quotients

`archDescent` proves [ArchDescentStatement](ArchDescent.md) for `RCLike F`.
It constructs a single linear map on the two orbital quotients that works
for every compatible choice of coordinates with the specified inclusions
and every chart realizing those coordinates.

## The two kernels

Write $X,Y$ for the ambient and Levi spaces of compact smooth tests. At
an ambient strongly regular point $q$, `rawForm` integrates the linear
restriction `GeometricTransfer.ArchIntegrals.restriction` against the
chosen measure on the quotient by the **full** stabilizer. The theorem
[`orbitalIntegrals`](../../../Endoscopy/Transfer/ArchimedeanOrbitalProof.md)
supplies absolute convergence for `integrateForms`. Its value is
`sourceOrbital D q f` by definition. Use the same construction for the
Levi source data $R$. Write $I_q^G$ and $I_p^M$ for these forms and set

$$
 A=\bigcap_{q\in\operatorname{Regular}(\alpha)}\ker I_q^G,
 \qquad B=\bigcap_{p\in\operatorname{Regular}(\beta)}\ker I_p^M.
$$

Membership in $B$ follows already from vanishing of $d_M(p)I_p^M$ for
all pairs $p,q$ with $j(p)=q$, where $d_M(p)$ is `targetRoot p`.
Indeed `TwistedSemisimple.movingDet_ne_zero` gives $d_M(p)>0$, so one
can cancel it and apply [ArchLevi.detect](ArchDetection.md).

## The quotient map

Choose a chart from `archFactors` for the original coordinates and let
$S$ be the continuous linear map of [ArchLevi.testMap](ArchTestMap.md).
At every common regular pair it satisfies

$$
 d_M(p) I_p^M(Sf) = d_G(q) I_q^G(f).
$$

Thus $f\in A$ implies $Sf\in B$ by the preceding criterion.
`Submodule.liftQ` gives $T:X/A\to Y/B$ with $T[f]=[Sf]$.

For each other compatible choice, `archFactors` again gives existence
of a chart. For every realization take its test map $S'$. Equality of
the twisted inclusions $j$ identifies the pairs $p,q$ in the two orbital
identities. Their right sides coincide because the source data are fixed.
Subtracting shows $Sf-S'f\in B$, proving $T[f]=[S'f]$ simultaneously for
all the choices.

For uniqueness, apply the asserted property of a competing map to the
original chart. The pointwise constant term formula forces its test map
to agree with $S$ on each test. The two quotient maps agree on every
class because the projection $X\to X/A$ is surjective.
