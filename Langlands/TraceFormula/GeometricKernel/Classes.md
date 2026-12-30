# Rational classes of the quasi-semisimple part

The field can lie in any universe. The unipotence tests still use representations indexed by `Fin n`.

In the namespace `Langlands.TraceFormula.GeometricKernel`, use left
coordinates $d\delta_0$ on a twisted space, with
$\theta=\operatorname{Ad}(\delta_0)$. A rational element $s\delta_0$
is quasi-semisimple if $\operatorname{Int}(s)\circ\theta$ preserves a
Borel subgroup and a maximal torus in it over the algebraic closure.
This is `Endoscopy.SimultaneousTransfer.TwistedSemisimple`. It places
no finite-order restriction on the action on the centre.

`IsUnipotentSection u` requires $\rho(u)-1$ to be nilpotent for each
algebraic matrix representation $\rho$ over the field. The dimensions
range over all natural numbers. `IsSemisimplePart θ d s` asks for a
quasi-semisimple $s\delta_0$ and such a unipotent $u$ with
$$d=us=s\theta(u).$$
These are the two orders of the commuting factorization of $d\delta_0$.

Over a number field `coarseClass θ s` consists of the principal adelic
points of the rational sections $d$ that have $g^{-1}s\theta(g)$ as a
quasi-semisimple part for some **rational** $g$. The conjugator formula
is `TwistedSpace.conj_chart` in the base point chart. `Classes θ` is the
type of distinct such sets as $s\delta_0$ ranges over rational
quasi-semisimple elements. The underlying set of an index can be passed
directly to `Adelic.kernel` and `Adelic.diagonal`. These definitions
do not rely on a chosen decomposition map. Existence, uniqueness and
the partition of the rational points require separate arguments.

## Source

Labesse–Waldspurger, *La formule des traces tordue*,
`labesse-waldspurger-2012-friday-morning-seminar`, folder SHA-256
`5ec894a8148b92d96ef54d26f3245627224c138065bd401f535c05ec7a13cd71`,
file `1204.2888.tex`, SHA-256
`05ed4ee94565290cfd17270875e0febc0ab9683afa14101cca9873cea70611ae`,
lines 4445–4474 for the base point, Borel pair criterion and Jordan
factorization, and 9567–9586 for the equivalence relation and its use
in the geometric kernel. The matrix condition spells out unipotence
using all finite dimensional algebraic representations.
