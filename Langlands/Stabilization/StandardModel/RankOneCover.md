# Rank-one coordinates in every barred realization

Arthur, *The Endoscopic Classification of Representations*, §4.5,
pp. 207–209, (4.5.11)–(4.5.13), and Mok, *Endoscopic Classification
of Representations of Quasi-Split Unitary Groups*, arXiv:1206.0882v5,
§5.7, pp. 134–135, (5.7.12)–(5.7.15), identify the exceptional
multiplicity factors before passage to the central quotient. The same
doubled symplectic factor occurs in Arthur, §5.2, pp. 267–268, and
Mok, §6.2, pp. 162–163.

`RankOneCover S` records the structural information used here. The
identity component of the unbarred group is the image of a regular
homomorphism from $\mathrm{SL}_2(\mathbf C)$ with central kernel, and
every component has a representative commuting with the image. This
captures both the $\mathrm{Sp}_2$ factor and the adjoint $\mathrm{SO}_3$
factor with the other sign factors. No identification of the quotient
with an explicit standard representation is required.

`RankOneCoverStatement` is an internal coordinate result. For any
`Barred S Z` it asks for the `RankOneBlock` of the composite
$\mathrm{SL}_2\to S\to S/Z$ in its given matrix realization. In
particular the four polynomial readouts and the cleared reconstruction
identities in `RankOne` must be constructed. The degree is two precisely
when the image in $S$ of $-I$ belongs to $Z$, and otherwise one.
For the parameter application $S$ is the centralizer and $Z$ the fixed
centre, as in Arthur, §4.1, p. 169, (4.1.11).

The coordinate distinction comes from the action of the central sign.
The adjoint action detects the quadratic functions of the four entries.
If the sign survives, odd matrix coefficients separate its two translates
and permit recovery of the linear entries. If it dies, the matrix
coefficients are even and can be written using quadratic monomials.
The determinant equation gives the reconstruction on the big cell,
with denominators cleared as in `RankOne`.
