# The companion piece on compatible families

Arthur, *The Endoscopic Classification of Representations*, §5.2,
pp. 265–268, adds (5.2.12) to the ordinary spectral sum (5.2.11).
The interpretation by an involution occurs in §5.4, p. 293, (5.4.11).
For the unitary case see Mok, *Endoscopic Classification of Representations
of Quasi-Split Unitary Groups*, §6.2, p. 163, (6.2.10) and §6.4,
pp. 184–185, (6.4.21)–(6.4.22).

`FamilyCompanionStatement` describes this addition using
`MokSummed.GlobalFamilies`, whose operations `spectral` and `spectralWith`
apply to either series. Start with an expansion `E` presenting the ordinary
pieces, with finite character support on each family bound. Take the test
$f$ at the companion coordinate $e$ of the same family via `E.families`.
The extra piece is

$$
\frac18\bigl(T.\mathrm{levi}(f)-X.\mathrm{op}_x(f)\bigr).
$$

The two product identities at the auxiliary finite place identify the
untwisted and twisted traces with the endoscopic and operator forms of
`X` at the specified component $x$. The statement uses
`CompanionTraceStatement` and `HilbertSumTraceStatement` to identify the
extra piece with one quarter of the trace on the negative space of the
involution. It also asserts the two identifications for every test. The
new total is the ordinary total plus the extra piece. The distinguished
member still gives an embedding in the sense of `SpectralSide.Embeds`,
and the companion projection stays surjective given surjectivity at $e$.

The hypothesis `FiniteRange` requires that for each Hecke bound the ranges
of **all** induced test operators of that bound lie in one finite-dimensional
space. An orthogonal decomposition of the negative space into irreducibles
is also an input. `Models` records the trace comparison with the compressed
operators on its summands. The resulting expansion preserves every ordinary
coefficient and assigns each new summand coefficient $1/4$. Its part index
is `none`, distinct from each ordinary `some g` even when the test
coordinates coincide. Finite support on each family bound is a conclusion.
This construction does not establish admissibility of a particular
induction or the global identity with the endoscopic side.
