# Comparing connected enlargements through central torus extensions

`EnlargementIndependenceReductionStatement` gives sufficient conditions for
`EnlargementIndependenceStatement`. For a rational quasi-semisimple point, fix
two torus resolutions of its stable centralizer inclusion and respective
connected enlargements $P,P'$. The conclusion takes any `CosetMeasure` computed
using $P$ to a computation using $P'$ with the same topology and the same Borel
measure. The assumptions include `ConnectedTamagawaStatement` and
`AdelicTransportStatement`, as well as the three statements below. All are
quantified over number fields in the same universe.

## Common enlargement

`CommonEnlargementStatement` asks for a third resolution and enlargement $Q$
with a `Refinement` to each of $P,P'$. Each refinement consists of a square

$$
\begin{array}{ccc}
 A_Q & \hookrightarrow & H_Q \\
 \downarrow\alpha && \downarrow\pi \\
 A_P & \hookrightarrow & H_P .
\end{array}
$$

The right arrow carries the given inclusion of the original group to that for
$P$. The upper subgroup is the full inverse image of the lower subgroup on
every test scheme. Both vertical arrows are `CentralSequence`s with the same
torus $K$ as kernel, and the horizontal inclusion identifies the two embeddings
of $K$. Here a central sequence requires a central closed subgroup and an fppf
quotient with that kernel. The model motivating this condition is a simultaneous
enlargement using both central tori, identifying their common overlap with the
original group. The assertion includes the existence of the full resolution and
enlargement data required by `AdelicPair`.

## Integration along the kernel

For $K\xrightarrow{k} B\xrightarrow{\pi} H$, `CentralSequence.Average` relates
nonnegative extended-real functions on the adelic groups by

$$
 g(\pi b)=\int_{K(\mathbb A)} f(k(t)b)\,dk(t),
 \qquad g|_{H(\mathbb A)\setminus\pi(B(\mathbb A))}=0 .
$$

`CentralSequence.Integrates` asks for $\int g\,dh=\int f\,db$ for all such
measurable pairs. This formulation also applies to pushforwards of stabilizer
measures. `CentralTamagawaIntegrationStatement` asserts the integral identity
for the three connected Tamagawa measures of a central
sequence with torus kernel. The image on adelic points may be proper.

## Change at one place

For a refinement and two representatives upstairs whose stabilizers agree away
from a place $v$, `CentralDensityStepStatement` requires the projected
stabilizers to agree away from $v$ as well. Given a Haar measure on the common
kernel and four Haar measures on the respective stabilizers, suppose the two
upstairs measures and the two downstairs measures separately satisfy `DensityAt`.
This is the one-place comparison from `IsTransport`, tested on every closed
matrix representation and every compact identity neighborhood in the common
away subgroup. Then the integral identity for the first pair of vertically
related stabilizers implies it for the second pair. This is a relative condition
on Haar measures and does not prescribe their initial scale.

## Origin

These are internal statements motivated by the fibre integral in Labesse,
*Nombres de Tamagawa des groupes réductifs quasi-connexes* (2001), §3.3,
p. 428, after Lemma 3.8, and its use in the first integral of §V.2, p. 524,
of *Stable twisted trace formula: elliptic terms* (2004). The normalization by
invariant forms and character factors in §1.2, pp. 409–410 of the former paper
suggests cancellation of a common torus factor in the ambient and stabilizer
measures. The connected normalization here is defined by cohomological
covolume, following Corollary 3.6, p. 425. Its compatibility with integration
along the kernel is an explicit hypothesis. The sources motivate the reduction
and are not being invoked as proofs of the three inputs.
