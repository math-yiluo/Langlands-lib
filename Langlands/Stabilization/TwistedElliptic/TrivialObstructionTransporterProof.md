# Globalizing a transporter with trivial obstruction

`trivialObstructionTransporter` proves `TrivialObstructionTransporterStatement`
from [CriterionReduction](CriterionReduction.md). It implements the
globalization step of Labesse, *Stable twisted trace formula, elliptic terms*
(2004), Theorem IV.2.2, pp. 514–515, with the enlargement and ambient
image of pp. 513–514. The proof works with a given representative of one
class in that image. It needs no uniqueness of the class.

Let \(K=\overline F\), \(B=K\otimes_F\mathbb A_F\) and write \(\Delta\)
for the diagonal map. For a special \(q\) and an adelic \(\delta\), suppose
the given transporter has a factorization representing
`R.ambientToClasses z` for `z : R.AmbientH0`. The conclusion gives
\(x_0\in G^*(K)\) and \(y\in G(\mathbb A_F)\) such that
\[
 j\bigl(\Delta x_0\,\psi(\operatorname{ext}y)^{-1}\bigr)
\]
is a transporter for the same \(\delta,q\), and for each \(\sigma\)
\[
 x_0u_\sigma\sigma(x_0)^{-1}=b_\sigma c_\sigma,\qquad
 b_\sigma\in Z(J_q)(K),\quad c_\sigma\in I_q(K).
\]
The inverse in the product means that \(y\) corresponds to the inverse
of Labesse's adelic factor \(x_2\).

## Exactness on representatives

The proof supplies both hypotheses of
[`trivialObstructionTransporter_of_defect`](CriterionStableCorrection.md).
First, [`innerImageCovers`](InnerImageCoversProof.md) gives an adelic point
of the original group whose inner abelianization has the same relative
image as \(z^{-1}\). Right translation then reduces the factorization to
the identity class. [CriterionCorrection](CriterionCorrection.md) chooses
the identity cycle there by exactness and keeps track of the effect of
translation on the discrepancy. The connected enlargement provides the
cover calculation even when \(I_q\) is disconnected. The class \(z\)
throughout comes from the original ambient complex.

## Lifting the stable discrepancy

The remaining hypothesis concerns a locally constant cochain \(m\) on
the simply connected cover, with diagonal, central defect
\[
 m_\sigma\sigma(m_\tau)m_{\sigma\tau}^{-1}=\Delta z_{\sigma,\tau}.
\]
Here \(z_{\sigma,\tau}\) denotes the geometric defect, independent of
the notation for the ambient class. The proof needs a single \(v\) over
\(B\) making \(v m_\sigma\sigma(v)^{-1}\) diagonal for every \(\sigma\).

1. [`quasiSplitTorusChoice`](CriterionArchimedeanTorus.md) provides the
   maximal torus with the local lattice conditions in a quasi-split group.
   [`Adelic.realization_of_quasiSplitTorusChoice`](CriterionQuasiSplitDefect.md)
   transfers the problem to such a group, solves the torus factor set
   and transfers back. This gives a geometric cochain \(n\) with
   \(dn(\sigma,\tau)=z_{\sigma,\tau}\).
2. [`simplyConnectedDefect_of_realization`](CriterionDefectRealization.md)
   uses the matching defects to make \(m(\Delta n)^{-1}\) a crossed
   cocycle for the action twisted by \(n\). Realization on this inner
   form gives the required change of base point \(v\).
3. [CriterionStableCorrection](CriterionStableCorrection.md) applies this
   change to the adjusted stable cochain and projects the correction to
   the ambient cover. The resulting discrepancy is diagonal on the cover
   itself. [CriterionInnerHasse](CriterionInnerHasse.md) then gives a
   geometric point producing that discrepancy. Descending the remaining
   adelic factor and returning to the initial transporter gives a product
   transporter. Finally [`hasProductTransporter_iff`](CriterionProduct.md)
   gives the displayed factorization with both factors geometric.

These are the lifting and rationality steps needed here from the argument
on p. 515. The conclusion concerns transporters and stops before the
equivalence with existence of a global prenorm.
