# Ambient invariance of the normalized opposite operators

`SquareUnitaryStatement` concerns a connected reductive group over a
nonarchimedean local field. A cocharacter determines a pair of opposite
parabolics with Levi subgroup $M$. Fix a smooth irreducible complex
representation of $M$ with `LeviNormalization` data, including square
integrability modulo the indicated split center with respect to the given
inversion-invariant quotient Haar measure.

There exists an `OppositeCompact` for this pair. For **every** such compact
subgroup with its Iwasawa and projection properties, the opposite
intertwining integrals admit `OppositeScalarData` and the representation
admits an invariant positive form. For every choice of those data and form,
use the resulting normed compact models. Denote the forward and reverse
continuations by $J,J'$ and their canonical composite scalar by $j$.

## Normalization and invariance

`OppositeCompact.UnitaryNormalization` gives a product $q$ of powers of
unitary basis pole factors and regular functions $m,d$ with
$$
j^{-1}=q^2 m/d
$$
in the rational function field. Put $\sigma=m/d$ on the unitary torus.
Here `FixedNormalization` includes `TorusNormalization` from
`StandardUnitary`. In particular $m$ and $d$ have no unitary zeros,
$q^2\sigma$ is real nonnegative, and the joint regular set with $q\ne 0$
is dense on that torus. There are global cleared families $A,B$ agreeing
with $qJ,qJ'$ on their respective regular regions. With
$u=\operatorname{polarScale}(\sigma)$ the positive square root of
$|\sigma|$, the normalized maps
$$
U=u A,\qquad U^{-1}=(\sigma/u)B
$$
are inverse complex linear isometries with continuous columns. Their
columns and the phase $\sigma/u^2$ are real analytic along every map
from a real normed space at points where all character evaluations are
real analytic.

Write $f$ for the inclusion of the represented Levi in the ambient group.
For every complex unramified ambient character $x$ and every complex
unramified Levi character $y$ one has $q((f^*x)y)=q(y)$. For unitary
$x,y$ one also has
$$
\sigma((f^*x)y)=\sigma(y),\qquad U((f^*x)y)=U(y).
$$
The last identity holds for every balanced realization with these cleared
families' defining properties and this fraction, including at zeros of $q$.
It implies the corresponding equality for the inverse. The assertion
concerns each opposite pair separately and uses the measures in the
standard compact integrals. It leaves compatibility across different pairs
and changes of measure open.

## Origin

The composite scalar and compact pairing follow the conventions discussed
in `SquareLine` and Waldspurger, *La formule de Plancherel pour les groupes
p-adiques* (2003), IV.3, pp. 285 and 287, especially (6). This is a derived
step toward the normalization properties in Arthur, *Intertwining operators
and residues I. Weighted characters* (1989), §2, Theorem 2.1, pp. 28–29,
and the comparison of factors in *Canonical normalization of weighted
characters and a transfer conjecture* (1998), §2, pp. 5–8. The additional
invariance follows from the ambient symmetry of the composite fraction and
the integrals, using the orbit criterion of `FixedPoleProduct` to control
the common clearing factor.
