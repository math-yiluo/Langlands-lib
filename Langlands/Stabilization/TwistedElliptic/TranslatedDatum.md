# The endoscopic datum of a split translation

Start with a matrix pairing $P$ for $U$ over $b$, a total cocycle $z$ and
a [full lift](FullLift.md) $M$. Write $s',g'_w,a'$ and $H'$ for the
[translated element, Weil lifts, central cocycle and connected centralizer](MarkedTranslate.md).

## The parameter of the translation

`translatedCocycle_compare` proves that two translated cocycles are
cohomologous precisely when their total classes have the same image in
the [ambient complex](AmbientClass.md). By centrality one can put the
common factor $a_U$ on the left and cancel it in the coboundary identity.
The result follows from
[`cohomologous_matrixFactor_iff`](MatrixFactor.md), since the original
datum provides lifts over every Weil element. The trivial cocycle with
`unitLift` translates $a_U$ to itself. Since $a_U$ is cohomologous to
$b$, the criterion specializes in `translatedCocycle_class_iff` to
$$
 [a']=[b]\quad\Longleftrightarrow\quad
 \operatorname{ambientClass}([z])=1.
$$

## The extension and its section

A `TranslationSection` is a continuous homomorphism $c$ to the matrix
group satisfying $c(w)(g'_w)^{-1}\in H'$ for each $w$. Its existence is
an explicit hypothesis here. Given an ambient marking and a parameter
$b'$ cohomologous to $a'$, `translatedSection` uses $c$ to present the
translated datum. Indeed, $c(w)$ differs from $g'_w$ by left multiplication
by an element of the dual group commuting with $s'$ and with $a'(w)$.
This proves both membership above $w$ and the required intertwining.
Closedness of the ambient dual follows from its Galois matrix model.
[`MatrixSection.datum`](MatrixSection.md) now gives `translatedDatum`
of type `EndoscopicDatum` over $b'$.

`mem_translatedDatum` identifies the fiber above $w$ with $H'g'_w$ by
cancelling $c(w)(g'_w)^{-1}$ in the membership condition. Thus the subgroup,
twisted element and actual cocycle are independent of the correcting section,
which gives equality of the resulting data in `translatedDatum_independent`.
