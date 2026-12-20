# Frobenius and character weights in Ngô's quotient counts

In [Ngô, §8.1, pp. 136–141](https://doi.org/10.1007/s10240-010-0026-7),
the number that becomes a trace is the weighted groupoid cardinality
**multiplied by the order of the rational neutral group**. The distinction
matters both for a single fibre and for a comparison over extensions.
The names below are in `Langlands.Ngo.Counting` unless qualified. Links to
proofs give the corresponding module paths.

Let $k=\mathbf F_q$, let a commutative $k$-group scheme $G$ act on a
$k$-scheme $X$, both locally of finite type, and write
$P=G(\bar k)$, $B=\pi_0(G_{\bar k})$, $c:P\to B$.
Use geometric Frobenius $\sigma$ on points and arithmetic Frobenius
$F=\sigma^{-1}$. Fix a $\sigma$-invariant character $\chi$ of $P$ over a
field of characteristic zero. When the twist groupoid in degree $n>0$
is finite, [`degreeMass`](../../Langlands/Ngo/Counting/DegreeTwists.md) is

$$
 M_n(\chi)=|(\ker c)^{\sigma^n}|
 \sum_{[(x,p)]}\frac{\chi(p)}{|\operatorname{Aut}(x,p)|},
 \qquad p\sigma^n(x)=x.
$$

Here $|(\ker c)^{\sigma^n}|=|G^0(\mathbf F_{q^n})|$.
The [neutral group calculation](../../Langlands/Ngo/Counting/DegreeNeutralProof.md)
keeps track of this order even when $B$ is infinite.

## Changing the Frobenius convention

In degree one the [twist action](../../Langlands/Ngo/Counting/TwistedPoint.md)
sends $(x,p)$ under $h$ to $(hx,hp\sigma(h)^{-1})$. Thus the automorphisms
are precisely the $\sigma$-fixed elements of the stabilizer of $x$.
To compare with the equation in [Laumon–Ngô, Appendix A.3, pp. 569–571](https://doi.org/10.4007/annals.2008.168.477),
specify the point action before reading the label $g$.

| Point equation | Label $g$ | Label after applying $h$ |
| --- | --- | --- |
| $F(x)=gx$ | $F(p)$ | $F(h)h^{-1}g$ |
| $\sigma(x)=gx$ | $p^{-1}$ | $\sigma(h)h^{-1}g$ |

The first row follows by applying $F$ to $p\sigma(x)=x$ and to the new
label $hp\sigma(h)^{-1}$. In the second row one solves for $\sigma(x)$.
Consequently the weight $\chi(p)$ reads $\chi(g)$ in the first row and
$\chi(g)^{-1}$ in the second. With $\sigma^n$ the same calculation uses
$F^n$. This distinction also affects which character space one selects.

Appendix A.3 assumes $X$ proper, $G$ smooth of finite type and the finite
étale component group split. The section of $c$ in
[`schemeAverage`](../../Langlands/Ngo/Counting/SchemeAverageProof.md)
can instead choose any geometric lift $s(b)$ of each $b\in B$.
For $X,G$ of finite type and $\kappa$ a $\sigma$-invariant character of
$B$ over a characteristic-zero field, the result is

$$
 M_1(\kappa\circ c)=\frac{1}{|B|}\sum_{b\in B}\kappa(b)
 \big|\{x\in X(\bar k):s(b)\sigma(x)=x\}\big|.
$$

In particular the average runs over **all geometric components**.
The [component average](../../Langlands/Ngo/Counting/ComponentAverage.md)
uses Lang surjectivity on $\ker c$. It does not require a rational
representative in each component. For a check on the denominator, take
$X=\operatorname{Spec} k$ and $G=\mathbf G_m$. There is one class with
$q-1$ automorphisms, so its mass is $1/(q-1)$ and $M_1(1)=1$.
See [`classifying`](../../Langlands/Ngo/Counting/ClassifyingProof.md)
for both examples 8.1.7–8.

## From a twist to a trace

For a prime $\ell$ invertible in $k$, write $T_p$ for translation by $p$
and $\Phi$ for the base change of the model's $q$-power Frobenius.
On geometric points $\Phi$ induces $F$. On compactly supported
cohomology its pullback implements **geometric** Frobenius
([`compactFrobenius_comparison`](../../Langlands/Ngo/Counting/CompactFrobeniusProof.md)).
The fixed point equation is $\Phi(T_{p^{-1}}x)=x$. Consequently
[`geometricCount`](../../Langlands/Ngo/Counting/GeometricCountProof.md)
uses the operator $T_{p^{-1}}^*\Phi^*$, in this order, including for
$p$ defined only over an extension.

On $H_c^i(X_{\bar k},\overline{\mathbf Q}_\ell)$ the operators $T_p^*$
factor through $c$ by
[`compactTranslationAction`](../../Langlands/Ngo/Counting/CompactTranslationProof.md).
Write $\rho_i$ for the resulting representation. The average above
inserts the projector
$|B|^{-1}\sum_b\kappa(b)\rho_i(b^{-1})$ into the trace. Its image
consists of vectors satisfying $T_p^*v=\kappa(c(p))v$ for every $p$.
The relation $\Phi^*\rho_i(c(p))=\rho_i(c(\sigma p))\Phi^*$ and
invariance of $\kappa$ make this subspace Frobenius stable.
For $G,X$ of finite type and $X$ separated,
[`schemeTrace`](../../Langlands/Ngo/Counting/SchemeTraceProof.md)
gives 8.1.6 and [`degreeScheme`](../../Langlands/Ngo/Counting/DegreeSchemeProof.md)
gives $M_n(\kappa\circ c)$ as the alternating trace of $(\Phi^*)^n$
on these same subspaces for every $n>0$.

## Which groupoid and which cohomology?

* For a groupoid, `Langlands.GroupoidCardinality.IsFinite` requires finitely many
  isomorphism classes and finite automorphism groups. The object type
  may be infinite. [`basic`](../../Langlands/CategoryTheory/GroupoidCardinality/Basic.md)
  proves equivalence invariance, the product formula and the action
  formula for a finite group acting on a finite set.
* For quasi-compact geometric stabilizers,
  [`quotientTwists`](../../Langlands/Ngo/Counting/QuotientTwistsProof.md)
  gives an equivalence from the groupoid of fppf $G$-torsors over $k$
  equipped with an equivariant map to $X$ to the twist groupoid.
  A geometric section $s$ gives the cocycle
  $z(\gamma)\gamma(s)=s$. Its class in continuous $H^1(k,P)$ is
  independent of $s$. [`componentH1`](../../Langlands/Ngo/Counting/ComponentH1Proof.md)
  identifies this group with $H^1(k,B)$ and identifies the latter with
  the torsion in $B_\sigma$. For finite type $G,X$ with $X$ separated,
  [`quotientTrace`](../../Langlands/Ngo/Counting/QuotientTraceProof.md)
  uses this class on rational quotient objects.
* For a Deligne–Mumford stack with quasi-compact diagonal, a coarse
  **scheme** and `GeometricStackAction` over the coarse action,
  [`dmComparison`](../../Langlands/Ngo/Counting/DMComparisonProof.md)
  transfers finiteness from coarse twists and proves equality of
  masses. The left side includes all inner arrows of the stack fibre.
  Equality of masses does not imply a bijection on twisted classes.
  [`dmTrace`](../../Langlands/Ngo/Counting/DMTraceProof.md) uses the
  cohomology of the separated finite type coarse scheme or of its
  separated finite type lattice quotient. An interpretation using
  the stack's own cohomology needs an equivariant comparison with
  coarse cohomology compatible with Frobenius.
* Without separatedness,
  [`finiteTypeTrace`](../../Langlands/Ngo/Counting/FiniteTypeTraceProof.md),
  [`finiteTypeLattice`](../../Langlands/Ngo/Counting/FiniteTypeLatticeProof.md)
  and [`finiteTypeDM`](../../Langlands/Ngo/Counting/FiniteTypeDMProof.md)
  take a `CompactExtension` satisfying `AgreesOnSeparated` and
  `HasLocalization`. These theorems give the trace identities for
  such data. Constructing that extension is a separate requirement.

## Lattices and field extensions

In 8.1.9–14 take $G,X$ locally of finite type, $B$ finitely generated
and the geometric stabilizers quasi-compact. For
[`HasFiniteTypeLatticeQuotients`](../../Langlands/Ngo/Counting/FiniteQuotientComparison.md)
one needs represented fppf quotients $Q=G/L$ and $Y=X/L$ of finite
type by a discrete torsion-free subgroup. A lattice in the component
group alone does not supply $Y$.

1. [`pointCharacter`](../../Langlands/Ngo/Counting/PointCharacterProof.md)
   gives a finite-order invariant lift of a character of $H^1(k,P)$
   to $B$. Choose a lift and pull it back to a character $\chi$ of
   $P$. [`latticeGroup`](../../Langlands/Ngo/Counting/LatticeGroupProof.md)
   identifies the neutral groups and characterizes finite type of the
   quotient group by the component lattice condition.
   Since $\chi$ is invariant it factors through $P_\sigma$. Applying
   [`latticeChoice`](../../Langlands/Ngo/Counting/LatticeChoiceProof.md)
   to this character and its restriction to the torsion allows
   refinement to $L(\bar k)\cap\ker\chi$.
2. For separated $Y$ and such a character trivial on $L(\bar k)$,
   [`latticeTrace`](../../Langlands/Ngo/Counting/LatticeTraceProof.md)
   and [`degreeLattice`](../../Langlands/Ngo/Counting/DegreeLatticeProof.md)
   compute the normalized masses on $H_c^i(Y_{\bar k})$ with the
   descended character. The scalar comparison takes a specified
   field isomorphism from `PadicAlgCl ℓ`. For a finite-index refinement
   $L'\subset L$, the canonical map of character spaces from the finer
   quotient to the coarser one is **inverse to pullback** along
   $X/L'\to X/L$ by [`latticeTransfer`](../../Langlands/Ngo/Counting/LatticeTransferProof.md).
3. Keep the same invariant $\chi$ for all degrees.
   [`extensionMass`](../../Langlands/Ngo/Counting/ExtensionMassProof.md)
   identifies `IsExtensionMass` over $E/k$ with equality to
   $M_{[E:k]}(\chi)$ when the degree twists are finite. The section
   formula is required for every identification of the algebraic
   closures over $k$.
4. [`finiteQuotientComparison`](../../Langlands/Ngo/Counting/FiniteQuotientComparisonProof.md)
   proves 8.1.14 for two such scheme actions with finite-order invariant
   characters over a common characteristic-zero field. Equality in
   every sufficiently large degree implies equality in every positive
   degree. The [prime congruence argument](../../Langlands/Ngo/Counting/LatticeComparisonProof.md)
   compares degree $n$ with large prime multiples of $n$ and works
   without a separatedness hypothesis on the represented quotients.
