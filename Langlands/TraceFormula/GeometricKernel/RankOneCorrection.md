# The correction to geometric conjugation in rank one

Suppose that the action on the simple roots has one orbit $o$. Write
$w$ for its mean fundamental weight, $H$ for the minimal Iwasawa height
and $z$ for the conjugator. At a point $g$ define
$$
  X_z(g)=w(H(g)-H(gz)), \qquad h_t(g)=w(H(g)-t).
$$
`Adelic.rankOneCorrection` is the minimal parabolic coset sum with the
same kernel as in `Adelic.diagonal`, weighted at $g=\delta x$ by
$$
  \boldsymbol{1}_{0<h_t(g)}-\boldsymbol{1}_{X_z(g)<h_t(g)}.
$$
This is the signed interval of `TwistedParabolic.RankOneGamma`. Here
$x$ is the argument of the diagonal and $\delta$ runs through the chosen
representatives of the rational parabolic cosets.

`Adelic.shiftedDiagonal_sub_diagonal` identifies this sum with the shifted
diagonal minus the original. Indeed every nonempty index is full, so
its two cutoffs agree. The empty index has exponent one. Its minus sign
reverses the order of subtraction of the cutoffs, giving the displayed
weight by `RankOne.tauHat_mul`. `CutoffBoundsStatement` for the generic
cocharacter, applied to singleton compact sets, gives pointwise finite
support. `parabolicDiagonal_sub` uses it to justify subtraction inside
the sum even for an arbitrary kernel.

`Ordinary.Truncation.Data.correctionIntegral` integrates the correction on
the canonical quotient. Under `HasExpansion` and the cutoff bounds,
`HasExpansion.correction_integrable` proves descent and integrability
deep in the chamber, uniformly for fixed compact bounds on test support
and on $z$. It applies `shifted_integrable` with $1$ adjoined to the
compact set of conjugators and subtracts the two integrable functions.
The same argument works for the full set and each permitted class.

With $J_t$ denoting polynomial evaluation and $C_t$ the continuation of
this correction integral, `evaluation_conjugation_rankOne` gives
$$
   J_t(f^z)=\omega(z)\bigl(J_t(f)+C_t(f,z)\bigr)
$$
at every $t$. Here $f^z(g)=f(zg\theta(z)^{-1})$. The continuation follows
by subtracting the polynomials for the two integrals on the common deep
chamber. The correction still uses the ambient quotient. Identifying it
with a distribution on a Levi would require a further unfolding and a
comparison of measures.
