# Langlands' criterion for a global prenorm

`langlandsCriterion` proves `LanglandsCriterionStatement`, the criterion of
Labesse, *Stable twisted trace formula, elliptic terms* (2004), Theorem IV.2.2,
pp. 513–515. Fix the twisted inner form $D$, the point $q$ of its quasi-split
chart, and an enlargement $P$ for the chosen stable model and resolution $R$.
Suppose $\delta\in G(\mathbb A_F)$ satisfies `P.LocallyEverywhere D δ`.
Then $1\in P.\mathrm{obs}(D,\delta)$ if and only if there are $p\in G(F)$ and
$y\in G(\mathbb A_F)$ with
\[
 y^{-1}\delta\theta(y)=p_{\mathbb A_F}
 \quad\text{and}\quad D.\mathrm{SpecialPrenorm}(p,q).
\]
The local hypothesis gives both specialness of $q$ and existence of a
transporter. Only specialness is needed from this hypothesis. Each implication
provides its own transporter.

## From a trivial obstruction to a rational point

The proof applies [`langlandsCriterion_of_comparison`](CriterionComparison.md).
By [`Enlargement.one_mem_obs_iff`](CriterionReduction.md),
membership of the identity in the image set amounts to a choice of one transporter
and one factorization representing `R.ambientToClasses z` for some
`z : R.AmbientH0`. Indeed, the kernel of the quotient map is exactly the range of
`R.ambientToClasses`. This keeps the original ambient group throughout, including
when a connected enlargement is used for a disconnected stable centralizer.
No comparison between classes of distinct transporters is required.

The arithmetic step is
[`trivialObstructionTransporter`](TrivialObstructionTransporterProof.md).
By [`innerImageCovers`](InnerImageCoversProof.md), right translation by an
adelic point of the original group can cancel the class represented by $z$.
[Exactness on the cover](CriterionCorrection.md) then gives a representative
with identity cycle. The remaining correction involves a cochain $m$ on a
simply connected group over $\overline F\otimes_F\mathbb A_F$ whose defect
$m_\sigma \sigma(m_\tau)m_{\sigma\tau}^{-1}$ is diagonal and central.

To match this defect by a geometric cochain $n$, the proof
[transfers the problem](CriterionDefectTransfer.md) to a quasi-split group.
There [`quasiSplitTorusChoice`](CriterionArchimedeanTorus.md) supplies a
maximal torus with the local lattice conditions needed to
[solve the factor set equation](CriterionQuasiSplitDefect.md). After transfer
back, $m(\Delta n)^{-1}$ is a crossed cocycle for the action twisted by $n$.
[Realizing this cocycle](CriterionDefectRealization.md) gives a change of
base point making $m$ diagonal. The [stable correction](CriterionStableCorrection.md)
and [Hasse principle for the inner form](CriterionInnerHasse.md) now give
a transporter of the form
\[
 j\bigl(\Delta(x_0)\,\psi(\operatorname{ext} y)^{-1}\bigr),
 \qquad x_0\in G^*(\overline F),\quad y\in G(\mathbb A_F),
\]
with $x_0u_\sigma\sigma(x_0)^{-1}\in Z(J_q) I_q$ for every $\sigma$.
Here $\Delta$ is the diagonal map on geometric points and $j$ maps the chart
group into the enlargement. Only existence of this product transporter matters.

[`Enlargement.hasGlobalPrenorm_of_product`](CriterionProduct.md) uses the
transporter equation to write
\[
 \phi_{\mathbb A}(y^{-1}\delta\theta(y))
   =\Delta\bigl(x_0^{-1}q\theta^*(x_0)\bigr).
\]
Rational descent gives $p\in G(F)$ with the required adelic image. Translation
by $x_0$ carries its geometric point to $q$. The cochain
$x_0u_\sigma\sigma(x_0)^{-1}$ satisfies descent and the prescribed defect
identity. Its central factor acts trivially on $J_q$, so the remaining factor
in $I_q$ witnesses the required inner action. Together with the special point
hypothesis this constructs the special pair at $q$ witnessing the prenorm.

## From a global prenorm to a trivial obstruction

[`Enlargement.one_mem_obs_of_hasGlobalPrenorm`](CriterionComparison.md)
first uses the given special
prenorm and the adelic conjugator to get a product transporter. In
`globalPrenormObstruction` its geometric factor yields a rational base point
with a special pair. Quasi-semisimplicity follows by translation. The rational
base point calculation `rationalBasePoint` supplies a factorization at the
constant transporter representing the identity class. The inner form and
translation laws then give `Enlargement.represents_ambient_of_base` for the
product transporter. Translation by the inverse adelic factor contributes a
class in the original ambient image. Its image in the quotient is the identity,
which proves membership in the obstruction set.
