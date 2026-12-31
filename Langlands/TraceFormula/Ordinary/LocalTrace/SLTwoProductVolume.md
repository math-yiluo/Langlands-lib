# Continuous geometric distributions on two copies of SL₂

Let $G=\mathrm{SL}_2(F)$, let $T$ be its diagonal subgroup and put
$Q=G/T$. Use a Haar measure $dg$, normalize $dt$ by giving the diagonal
units mass one, and take $dq$ satisfying the Weil identity. The height
measure is Lebesgue measure divided by the positive lattice step of the
chosen uniformizer. Write $v$ for `orbitalWeight` of the resulting
`volumeWeight`.

For a test $h$ in `Uniformizer.ProductSchwartz` define
$$
 E(h)=\int_{G_{\rm ell}\times G} h(x,y^{-1}xy)\,dx\,dy,\qquad
 B_a(h)=\int_{T\times Q\times Q}|D(t)|_F
 h(xtx^{-1},yty^{-1})a(t,x,y)\,dt\,d\dot x\,d\dot y.
$$
The discriminant here is `SLTwo.discriminant`. The three continuous
linear maps `productEllipticIntegral`, `productOrbitalIntegral` and
`productVolumeIntegral` are $E$, $B_1$ and $B_v$. Their combinations are
$$
 \texttt{productDistribution}=E-\tfrac12 B_v,\qquad
 \texttt{productConstant}=E+\tfrac12(B_1-B_v).
$$
They extend the two geometric expressions of `SLTwoSchwartzVolume`
from conjugated tensors to arbitrary product tests.

For $E$ the order-five radial estimate gives continuity of the density
in $L^1$. For $B_a$ the lemma `continuousDensity_productSplit_mul`
allows any measurable $a$ with $|a|\le 1+v$. Moving the density of
`splitMass` into the radial integral yields the majorant
$d_4(xtx^{-1})d_4(yty^{-1})|D(t)|_F(1+v)$ on the plain product space.
The product seminorm estimate then applies. In both cases `productIntegral`
gives linearity and continuity of the resulting integral.

On $h=f\otimes\overline g$, Fubini identifies $E(h)$ with `ellipticTerm`.
The two split densities reduce pointwise to the single-pair densities.
The identities `volumeOrbital_integral` and `orbitalProduct_integral`
then give `productDistribution_tensor` and `productConstant_tensor` with
the indicated signs. This argument needs no uniqueness assumption on
asymptotic expansions. It identifies the preliminary functional with the
truncation coefficient on these tensors via `schwartz_hasConstantTerm`.
