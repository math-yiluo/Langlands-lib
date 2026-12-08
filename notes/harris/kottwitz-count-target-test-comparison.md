# The point-count test and the Lefschetz geometric test on the Harris CM tower

The regular point count compares with the regular Lefschetz geometric sum
using spherical matching for the count datum. In the geometric test, use
`B_c.fj` for `B_c` over
`T_c : TestDatum c (θ.comp (starRingEnd ℂ)) C.hodgeFunction jReflex`.
The generic trace uses geometric Frobenius to the power \(j\) at \(v_\theta\).
In split rank three the two original local tests have distinct determinant
valuations at the same place of the centre.

Here \(K\) is the CM centre of the algebra, \(E=K^+\), \(G\) is the
ordinary rational similitude group and \(\nu\) is its multiplier. Write
\(m_i=\operatorname{nfun}(i)=C.\mathrm{hodgeFunction}(i)\) for
\(i:K\hookrightarrow\mathbf C\), and \(\bar i=\mathrm{conj}\circ i\).
The cocharacter is read with the ordinary group convention of
`IsHodgeRepresentative`.

## The trait and the Frobenius extension

Let \(i_0\) be `C.distinguishedEmbedding`, \(\theta_c=\theta\circ\mathrm{conj}\),
\(v_c=v(\theta_c i_0)\), and \(v_\theta=v(\theta i_0)\).
The normalized rational scalar map `harrisTaylorReflexToCM` is the CM
conjugate of `harrisReflexToCM`. Pullback along CM conjugation of the rational
base cancels that extra conjugation. Thus the place on the count trait is
\(v_c=\overline{v_\theta}\), and pullback along the base isomorphism takes
it to the generic place \(v_\theta\). Equivalently, on the reflex field the
embedding induced by the normalized scalar map and \(\theta i_0\) is the
one induced by \(\theta_c i_0\). This is
`harrisPlace_conjugatedBase` and the scalar comparison in
`HarrisKottwitzGenericFibre`.

Put \(f_v=[\kappa(v):\mathbf F_p]\) and
\(d_c=\mathrm{localDegree}(p,\theta_c,\operatorname{nfun})\).
The count exponent for the test datum is \(j_{\rm ref}=f_{v_c}j/d_c\).
Its unramified extension degree is \(r=d_c j_{\rm ref}=f_{v_c}j\) by
`harrisReflexExtensionDegree`. In the common rank range
\(3\le n\) or with another real place of \(E\),
`localDegree_eq_inertiaDegree_harrisCM` gives \(d_c=f_{v_c}\) and
\(\mathrm{localDegree}(p,\theta,\operatorname{nfun})=f_{v_\theta}\).
The conjugate residue fields have the same size, so \(j_{\rm ref}=j\)
and both extensions have degree \(r\). Compare the extensions through
their embeddings in \(\overline{\mathbf Q}_p\), which identify them
with its same unramified subfield of degree \(r\). The isomorphism
commutes with arithmetic Frobenius \(\tau\).

On the trait the residue-field isomorphism commutes with the \(q\)-power
map for \(q=p^{f_{v_c}}=p^{f_{v_\theta}}\). On the unramified generic trace
it transports the geometric Frobenius class, the inverse of the
arithmetic class for that residue field. Thus the trace on the
normalized generic model uses the power \(j\) at \(v_\theta\). The
ordered local norm uses \(\tau\), the arithmetic \(p\)-Frobenius
of the extension. The two Frobenius conventions occur respectively in
[Inv] §1, p. 656 and §5, pp. 661–662.

For \(K\) imaginary quadratic and \(p=w\bar w\) split, take \(w=v_\theta\).
Then \(v_c=\bar w\) and both residue fields are \(\mathbf F_p\).
In rank three at \(j=1\) this gives \(j_{\rm ref}=1\), \(r=1\),
the field \(\mathbf Q_p\), and \(\tau=1\). The generic trace is still
defined using the geometric Frobenius of the residue field at \(w\).

## The two double cosets

In the \(\theta\)-chart use the factor at \(\theta i\) for the label \(i\).
In the \(\theta_c\)-chart the label \(\bar i\) refers to this same
factor since \(\theta_c\bar i=\theta i\).
`GeometricChart.extendsChart` gives this identification on the ground
algebra: it extends the same completed matrix chart along the same
embedding of \(K\). The embeddings of the completion agree by density,
and scalar extension gives the identification over the Frobenius field.
In particular both extension levels are the compact subgroup \(K_L\)
given by the units of the same matrix order.

For \(0\le a\le n\) let \(d_a=\operatorname{diag}(p I_a,I_{n-a})\).
By `IsHodgeRepresentative`, the target representative \(x_t\) has
multiplier \(p\) and matrix \(d_{m_i}\) in the physical factor
\(\theta i\). The count representative \(x_c\) has multiplier \(p\)
and matrix \(d_{m_{\bar i}}=d_{n-m_i}\) there, using
`harrisCharts_hodgeFunction_add_conjugate`. The adjoint map on
similitudes is
\[
a(x)=x^*=\nu(x)x^{-1}.
\]
The matrix of \(a(x_t)\) in this factor is
\(\operatorname{diag}(I_{m_i},p I_{n-m_i})\). Reversal by the
antidiagonal permutation matrix \(J\) gives \(d_{n-m_i}\).
The tuple with matrix \(J\) at every factor descends through the
unramified chart and belongs to \(K_L\). Its entries lie in
\(\mathbf Z_p\) and the pairing of the chart involution gives it
multiplier \(1\). Thus \(K_Lx_cK_L=K_La(x_t)K_L\).

On these two cosets the determinant valuations at \(\theta i\)
are \(n-m_i\) and \(m_i\), respectively. The units of the matrix
order have determinant valuation zero. Hence the cosets agree in
the common extension precisely when \(2m_i=n\) for every \(i\).
In the balanced case this follows directly from equality of the
diagonal families.

In the split rank-three example, use the factors \(w,\bar w\) and
the antidiagonal involution of the chart. The target representative
has matrices \((d_2,d_1)\), and the count representative has
matrices \((d_1,d_2)\). The multiplier is \(p\) in both cases,
and the determinant valuations are \((2,1)\) and \((1,2)\).
For example, choose \(\delta_w=\operatorname{diag}(p,1,1+p)\)
and take \(\delta_{\bar w}=pJ(\delta_w^{-1})^{\mathsf T}J\).
This is a regular element of the count coset with multiplier \(p\).
The count orbital integral at its class is positive for positive
Haar measures because the conjugacy orbit meets the open count
support. The target twisted orbital integral at its norm class
is zero by determinant valuation. At \(r=1\) the twist and norm
are the identity on the coefficients and on the element, respectively.
The determinant valuation is also invariant under geometric
conjugacy, so summing over rational conjugacy classes in that local
stable class gives the same obstruction.

## Transport of the count to ordinary coordinates

In [JAMS] §16, pp. 430–431 the Dieudonné lattice test uses
\(\Lambda\subset\Phi\Lambda\subset p^{-1}\Lambda\) with the
determinant condition on \(\Phi\Lambda/\Lambda\).
The representative of the resulting coset is
\(\mu_h(p^{-1})\), with multiplier of valuation \(-1\).
The relative position first gives the Frobenius translate of this
coset. The shift returns the same twisted orbital integral because
\(\tau^{-1}(\delta)\) is \(\tau\)-conjugate to \(\delta\);
see p. 433. Equations (19.3)–(19.5), pp. 441–442 retain this
test. The correction on p. 442 assigns the integral count to the
canonical datum \((G,h^{-1})\) in the notation of [JAMS].
[Inv] §1, pp. 654–655 likewise defines the Shimura homomorphism
by inversion of the restriction of \(h_0\).

Let \(G_{\rm frame}=G^{\rm op}\) in the right-frame convention.
The inverse-opposite isomorphism \(\iota_G:G_{\rm frame}\to G\) is
\(\operatorname{op}(x)\mapsto x^{-1}\).
Apply it to all three components
\((\gamma_{0,\rm frame},\gamma_{\rm frame},\delta_{\rm frame})\).
It takes rational stable conjugacy to rational stable conjugacy,
away ordinary conjugacy to away ordinary conjugacy, and
\(z^{-1}\delta_{\rm frame}\tau(z)\) to the \(\tau\)-conjugate by
\(\iota_G(z)\) of \(\iota_G(\delta_{\rm frame})\). Since it is
multiplicative and commutes with \(\tau\), it sends the ordered product
\[
N_\tau(\delta)=\delta\,\tau(\delta)\cdots\tau^{r-1}(\delta)
\]
to the ordered norm of the transported element. Its image of the
source lattice coset is the ordinary count coset with representative
\(\mu_h(p)\). The multiplier valuation becomes \(1\), and the
norm multiplier valuation becomes \(r\) since \(\tau\) preserves
valuation. In split rank three at \(j=1\) the determinant valuations
\((-1,-2)\) in the source convention become \((1,2)\) in
ordinary coordinates, and the norm multiplier valuation is \(1\).

For the away label \(g\) use the frame transporter
\(b=\operatorname{op}(g^{-1})\). The level in the Library
correspondence is \(W=U\cap bUb^{-1}\); the first leg forgets
level and the second translates by \(b\). [JAMS] §6, pp. 392–393
uses the translating leg first. The identification of the middle
level by right translation by \(b\) takes it to
\(b^{-1}Wb=U\cap b^{-1}Ub\) with source label \(t=b^{-1}\).
The source away test \(1_{Ut^{-1}U}\) of §16, p. 433
pushes forward as \(1_{K^p g K^p}\), with \(K^p=\iota_G(U)\).
With coefficients embedded by \(\iota_\lambda\), the combination
is \(h^p=\sum_g\iota_\lambda(w_g)1_{K^p g K^p}\), as in
`awayHeckeCombinationTest`. At a prime of spherical support with
\(h=h^p\otimes 1_{K_p}\), normalized convolution with
\(1_{K^p}\otimes B_c.fj\) gives \(h^p\otimes B_c.fj\).

Use the frame representation \(\xi\circ\iota_G\),
where \(\xi\) is the ordinary coefficient representation after
the chosen scalar embedding. Its trace at \(\gamma_{0,\rm frame}\)
is \(\operatorname{tr}\xi(\gamma_0)\). The stalk action in
[JAMS] §16, pp. 433–434 is evaluated at \(k^{-1}t^{-1}\)
and is conjugate at the coefficient prime to the action of the
away component of the triple. Its geometric conjugacy to the
rational component yields the rational trace in (19.2).
`HarrisKottwitzPointCountCoefficients` uses
\(\xi(\iota_G(b)_\ell)=\xi(g_\ell)\) on the coefficient lattice
after clearing denominators. Dividing by the same scalar in the
count gives the indicated character and weight.

The adjoint map \(a\) gives a different transport. It is an
anti-isomorphism of the ordinary group. On the away and rational
classes it sends \((\gamma_0,\gamma)\) to
\((a(\gamma_0),a(\gamma))\), with test \(h^p\circ a^{-1}\)
and character \(\operatorname{tr}\xi\circ a^{-1}\).
For the local entry one has
\[
a(x^{-1}\delta\tau(x))
  =y^{-1}a(\delta)\tau^{-1}(y),\qquad y=\tau(a(x)^{-1}).
\]
The new norm \(N_{\tau^{-1}}(a(\delta))\) is conjugate to
\(a(N_\tau(\delta))\) by \(a(\delta)\). Equivalently the shift
\(\delta'=\tau^{-1}a(\delta)\) gives the latter norm exactly
and shifts the transported test by the same field automorphism.
Thus adjunction realizes the complementary coset with the inverse
twist and reindexes the rational and away data. For \(r>2\)
the inverse twist differs from the specified arithmetic generator
of the same Frobenius field. Even in the split \(r=1\) example
this reindexing interchanges the determinant valuations at \(w,\bar w\).

## Measures and the comparison of regular sums

Use ambient Haar measures giving \(K^p\), \(K_p\) and \(K_L\)
volume one in their respective groups. Inverse-opposite transport
pushes the compact subgroups and these Haar measures forward.
It identifies the ordinary and twisted centralizers by the
conjugacy formulas above. The adjoint calculation, if used to
reindex classes, pushes the centralizer measures by the induced
isomorphisms and the ambient measures by the corresponding
anti-isomorphisms. These are unimodular groups. For instance the
twisted centralizer identification is \(x\mapsto\tau(a(x)^{-1})\).
The maps preserve the associated orbital integrals of the
pushed tests by the quotient integration formula. For adjunction,
the changes of quotient variable are \(x\mapsto a(x)^{-1}\) away
and \(x\mapsto\tau(a(x)^{-1})\) at \(p\). They push the ambient
Haar to the same normalized measure as the test transport.
Under
inverse-opposite transport the positive split central scalars
map by \(z\mapsto z^{-1}\), which preserves the absolute
logarithmic Haar measure. Under the adjoint map these scalars map
by \(z\mapsto z\).

For a regular rational stable class \(s\) with representative
\(\gamma_0\), write \(I_s=G_{\gamma_0}\). This is a torus, so
conjugating a representative over an algebraic closure identifies
the centralizers independently of the conjugator. The same
identification for a twisted class uses the descent of the
centralizer of \(N_\tau(\delta)\) by \(\operatorname{Int}(\delta)\tau\).
Use the same reference Haar measure of \(I_s\) in each local
orbit within \(s\), on ordinary centralizers by conjugacy and
on the twisted centralizers by this norm identification. The
orbital quotients use the Weil formula with these measures
and the specified ambient Haar. In particular this is the
reference measure required on the two sides of local matching.

Let \(v_f(s)=\operatorname{vol}(I_s(\mathbf Q)\backslash
I_s(\mathbf A_f))\) for an elliptic regular \(s\), from the
product of the away and \(p\)-adic reference measures and
counting measure on \(I_s(\mathbf Q)\). This is the finite
covolume of [JAMS] (19.2), p. 441, after the regular
centralizer identifications at \(p\) and away from \(p\);
see also [JAMS] §16, pp. 432–433. The relative Hasse kernel
factor \(\kappa(s)\) is that for \(I_s\to G\); the common
external factor is \(|\ker^1(\mathbf Q,G)|\) as in
(19.3)–(19.5). The geometric side uses product Haar on
\(A_G(\mathbf R)^0\backslash G(\mathbf A)\) and the
disintegrations in (4.1) of [Inv], p. 660. With the reference
measures transported through the torus isomorphisms, the
adelic covolume is constant across the conjugacy classes
within \(s\). In the regular covolume regrouping its adelic
centralizer quotient has mass
\(v_\infty(s)v_f(s)\) at an elliptic class, where
\(v_\infty(s)\) is the mass of the real reference centralizer
modulo \(A_G(\mathbf R)^0\). Lemma 3.1 of [Inv],
pp. 658–659, gives the regular elliptic stable orbital value
\(\operatorname{tr}\xi(\gamma_0)/v_\infty(s)\) of the real test,
and zero for regular nonelliptic classes. The real mass
cancels on regrouping. Likewise rescaling a finite centralizer
Haar rescales its factor in \(v_f(s)\) and inversely rescales
the corresponding orbital integral.

In ordinary coordinates let \(P_c(s_p)\) be the sum of
\(TO_\delta(T_c.\mathrm{phi})\) over twisted classes with
ordered norm in \(s_p\), using the reference Haar just
described. The regular matching identity for \(B_c\) is
\(SO_{s_p}(B_c.fj)=P_c(s_p)\). [Inv] §5, pp. 661–663 passes
from (5.1) to (5.2) with the matching for the test of (5.1).
With regular support at an auxiliary place and the regular
covolume regrouping, the same passage identifies the full
count sum and \(|\ker^1(\mathbf Q,G)|\) times the geometric sum with
\[
|\ker^1(\mathbf Q,G)|
\sum_{s\ {\rm regular,\ elliptic}}
  \kappa(s)\,v_f(s)\,\operatorname{tr}\xi(\gamma_0)
  \left(\sum_{\gamma^p\ {\rm in}\ s^p} O_{\gamma^p}(h^p)\right)
  P_c(s_p).
\]
Here \(s^p\) comprises ordinary away conjugacy classes with
the required stable class at each away place. The regular
covolume regrouping and the real orbital values combine the
real and finite conjugacy classes above \(s\); the matching
combines the \(p\)-adic classes above \(s_p\). This is a sum
comparison, including the fixed rational and away weights
after grouping the \(p\)-adic contributions. The transported
triple for the count and the datum used for matching then
have the same ordinary rational and away components. At \(p\)
their comparison uses the identification of the Frobenius
fields, which preserves twisted conjugacy and the ordered norm.

## Detecting the discrepancy in the regular sum

For rank-three Harris data over \(K=\mathbf Q(i)\) admitting
the split chart at \(p=5\), choose the Gaussian prime
\(\pi\) over \(w\) with \(\pi\bar\pi=5\).
There is a rational similitude \(\gamma_0=\pi u\) with
\(u u^*=1\) in the regular count coset locally at \(5\)
and regular elliptic at infinity. To obtain it, choose
\(u_5\) near \(\pi^{-1}\delta\) with \(\delta\) as above, and
choose \(u_\infty\) in the regular part of a compact Cartan
of the norm-one group. Use points where \(1+u\) is invertible.
The Cayley map \(X\mapsto(1+X)(1-X)^{-1}\) on \(X^*=-X\)
contains these local points in its image. Approximate their
inverse images simultaneously by a rational skew-adjoint
element. The count coset and regular ellipticity are open
conditions, so this gives the desired \(\gamma_0\).

Use the trivial coefficient representation and the away test
\(1_{K^p\gamma_0^p K^p}\).
At a good auxiliary place choose \(K^p\) sufficiently small
to give regular support there. The reduced norm of every
element of the support has the away valuations of
\(\mathrm{Nrd}(\gamma_0)\), since compact subgroups map to
valuation zero. For a rational class \(\eta_0\) contributing
to the original target matching sum, the determinant
valuations at \((w,\bar w)\) would be \((2,1)\).
Thus \(\mathrm{Nrd}(\eta_0)/\mathrm{Nrd}(\gamma_0)\) would
have valuations \((1,-1)\) at these two places, and zero
elsewhere. In \(\mathbf Q(i)\) the possibilities are the
four unit multiples of \(\pi/\bar\pi\). Their images at the
auxiliary place all differ from \(1\). Shrink the level there
so that its reduced norms, and hence the products of two such
reduced norms, avoid these four values. An away orbital
integral at a class matching \(\eta_0\) then has empty support.
The original target regular sum vanishes. The count includes
the triple \((\gamma_0,\gamma_0^p,\gamma_{0,p})\) and has
a positive term with nonnegative remaining terms.

This example concerns the regular sums for a fixed choice of
prime and Hecke data. The comparison for the generic
Frobenius at \(v_\theta\) uses the geometric test from \(B_c\),
with the ordinary away test, trace character and Haar
normalizations of the count.

## Sources

- [JAMS] R. Kottwitz, *Points on some Shimura varieties over finite
  fields*, J. Amer. Math. Soc. **5** (1992), §§5–6, pp. 391–393
  (levels and coefficients), Lemmas 10.6–10.8, pp. 405–407
  (centralizers of Frobenius), §16, pp. 429–434 (lattice, orbital
  measures and stalk trace), and (19.2)–(19.5), pp. 441–442
  (count and canonical-model convention).
  Literature ID `kottwitz-1992-points-shimura-finite-fields`.
- [Inv] R. Kottwitz, *On the λ-adic representations associated to
  some simple Shimura varieties*, Invent. Math. **108** (1992),
  §1, pp. 654–656 (Shimura datum and generic Frobenius), Lemma 3.1,
  pp. 658–659, (4.1) and Lemma 4.1, p. 660 (real orbital values
  and geometric side), §5, pp. 661–663 (matching on the point-count
  test and the comparison). Literature ID
  `kottwitz-1992-lambda-adic-simple-shimura`.
