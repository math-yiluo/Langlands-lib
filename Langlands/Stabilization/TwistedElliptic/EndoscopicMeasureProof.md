# The split conorm isomorphism

`endoscopicMeasureStatement` proves `EndoscopicMeasureStatement`. In
J.-P. Labesse, *Stable twisted trace formula: elliptic terms* (2004), V.4,
pp. 528–529, the ratio of Haar measures uses an isomorphism
$n_\theta:A_L\to A_H$ induced by the conorm. Here $A_L$ is the fixed
positive split centre of $G$, and $A_H$ is the positive split centre of
the connected endoscopic group $H$. The proof constructs the topological
group isomorphism and proves that the two equations on geometric adelic
points determine it uniquely.

## Constructing the map

Choose a twisted split component $a:S\to G$ by `exists_isTwistedSplitComponent`.
The group $S$ is a split torus and $a$ is central. Write $\psi$ for the
geometric group isomorphism of the inner form, $i:T\to G^*$ for the marked
maximal torus and $q:T\to H$ for the coinvariant quotient followed by the
endoscopic marking.

`exists_central_marked_lift` constructs $c:S\to T$ over the ground field
with

$$
  i_{\bar F}\circ c_{\bar F}=\psi\circ a_{\bar F}.
$$

Indeed, `MarkedCharacters.conjugate_groupIso` gives the Galois discrepancy
of $\psi$ as an inner automorphism. It fixes the central image of the
right hand side. Thus the composite descends by Galois descent for
morphisms. Faithful base change reflects its centrality, so the descended
map factors through the marked maximal torus.

The centrality condition of the endoscopic realization carries the
geometric points of $c$ to central points under $q$.
`EllipticTransport.isCentral_of_geom` therefore makes $q\circ c$ central.
This map from a split torus factors through a split component of $H$.
Functoriality of the intrinsic positive subgroup shows that the positive
points map into $A_H$.

By `positiveTwistedCentre_eq_imageSubgroup` the positive points of $S$
map onto $A_L$. This parametrization is a homeomorphism onto its image
because the positive point map of the closed immersion $a$ is a closed
embedding. `SplitConorm.exists_hom` uses the inverse parametrization to
define a continuous homomorphism $n:A_L\to A_H$. If $z=a(s)$, take the
geometric adelic point $t=c(s)$ after extension of scalars. Naturality
of extension and the displayed identity give $i(t)=\psi(z)$ and
$q(t)=n(z)$ over the geometric adeles. The translation by the chart
origin cancels in the linear part.

## Fixed characters and logarithms

Put $X=X^*(G)_F$, the group of rational characters, and
$V=\operatorname{Hom}(X,\mathbb R)$. Write $d=\theta^*-1$ on $X$ and
$D(v)=v\circ d$ on $V$. The latter is `splitDifference`. The hypothesis
`SplitRegular` from V.1, pp. 520–521, says that the induced operator on
$V/\ker D$ is invertible. Under this hypothesis restriction gives a bijection

$$
  \ker D \longrightarrow \operatorname{Hom}(\ker d,\mathbb R).
$$

* For injectivity, a functional vanishing on $\ker d$ factors through
  $X/\ker d$. Identify this quotient with its image under $d$ and extend
  the functional to $X$ by divisibility of $\mathbb R$ and Baer's criterion.
  Thus it is $D(u)$ for some $u$. If $D(u)\in\ker D$, injectivity on the
  quotient gives $u\in\ker D$, so $D(u)=0$. This proves `fixed_ext`.
* For surjectivity, first extend a homomorphism on $\ker d$ to $w$ on $X$
  by the same divisibility argument. Surjectivity on the quotient gives
  $v$ with $w-D(v)\in\ker D$. This difference still has the prescribed
  restriction, proving `fixed_extend`.

`markedRangeStatement` and `MarkedCharacters.transport` identify the
rational characters of $H$ with $\ker d$. Call this identification $e$.
Equality of the marked restrictions for $\chi$ and $e(\chi)$, pulled back
by $c$ and reflected by faithful base change, gives equality of characters
on $S$. Applying the adelic character logarithm gives `SplitConorm.log_eq`,

$$
  \log_H(n(z))(\chi)=\log_G(z)(e(\chi)).
$$

The split-centre logarithm is bijective on each ordinary positive centre
and takes $A_L$ precisely onto $\ker D$. Hence the restriction bijection
proves that $n$ is bijective. Both centres are closed subgroups of locally
compact adelic groups. The source is second countable and thus
$\sigma$-compact, and the target is a Hausdorff Baire space. The open
mapping theorem for topological groups gives continuity of the inverse.

## Uniqueness

For each $z$, the equation for $i(t)$ determines $t$ by monicity of the
marked closed immersion. The second equation then determines $n(z)$
because scalar extension is injective on the affine points of $H$. This
proves `EllipticEndoscopy.IsSplitConorm.unique` independently of the
choice of split component.
