# Signed cone volume on coordinates constant along fibres

Let $p:K\to I$ be a surjection of finite sets. `repeatCoord` is the linear
map $r(y)_j=y_{p(j)}$. Use the coordinate projections for the weight forms.
Suppose the root forms on the two spaces satisfy
$A_j(r(y))=a_{p(j)}(y)$. This setup describes the passage from individual
simple roots to their orbits when heights are fixed by an automorphism.

`Langlands.Analysis.ConeIntegral.signedVolume_mem_homPol_of_surjective`
assumes the mixed basis, bounded support and common negative form conditions
of `signedVolume_mem_homPol` on $K$. It proves that the signed volume on $I$
for any additive Haar measure is a homogeneous polynomial of degree $|I|$.

The proof transfers the three hypotheses separately.

* For $S\subset I$, mixing roots and weights on $p^{-1}(S)$ commutes with $r$.
  Both $r$ and the larger mixed map are injective, so the smaller mixed
  endomorphism is injective and hence bijective.
* The product on $K$ repeats each factor at least once. Its nonvanishing is
  equivalent to nonvanishing on $I$, and $r$ preserves the supremum norm.
  Repetition can change the sign. The proof only transfers the support.
* If the smaller mixed coordinates of $y$ give $e_i$, the larger mixed
  coordinates of $r(y)$ give the indicator of $p^{-1}(i)$. Applying the
  common negative form after the inverse larger mixed map gives a sum of
  strictly negative terms over this nonempty fibre. Thus the pullback of
  that form is a common negative form on the smaller space.

These arguments derive the result from the general signed cone volume
criterion, without any measure normalization relating the two spaces.
