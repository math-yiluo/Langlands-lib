# Levi-level finiteness for the class-finiteness theorem

The module `Langlands.TraceFormula.GeometricKernel.ClassFinitenessLevi` holds
the auxiliary results used by
[`ClassFinitenessProof`](ClassFinitenessProof.md) to prove
[`Adelic.ClassFinitenessStatement`](ClassFiniteness.md). All declarations lie
in the namespace `Langlands.TraceFormula.GeometricKernel.Adelic`.

Throughout, $G$ is connected reductive over a number field $F$, $T\to G$ is a
maximal split torus with generic cocharacter $\nu$, $\Delta$ is the set of
simple relative roots, $K$ is an Iwasawa compact subgroup for the minimal
standard parabolic and `C` is a choice of compact factors with compact
subgroup $K$. For a finite set $S\subseteq\Delta$ and $T_1$ in the real
cocharacter space, `siegelSet hi hK hρ C S T₁` is the Siegel set of points
$n\,m\,a\,k$ with $n$, $m$ in the compact factor sets of `C`, $k\in K$ and
$\beta(H_0(a)-T_1)>0$ for $\beta\in S$. Here $H_0$ is the height
`height hi hK hρ`. $\mathfrak A_G$ is the positive split centre
`RestrictionSplitCentre.canonicalSubgroup F G` and $G(\mathbb A)^1$ is
`normOneSubgroup F G`.

These results are internal steps of the proof of the class-finiteness
theorem. They are the Levi-level finiteness for quasi-semisimple classes
behind the finiteness statement of Labesse–Waldspurger, cited with exact
locations on the statement page [`ClassFiniteness`](ClassFiniteness.md).
The Lean route below is self-contained over the Library.

## Compact boxes of norm-one Siegel points

`normCharacter_mem_box_of_abs_le` turns the two-sided bound
$|\log\lVert\chi(a)\rVert|\le c$ into
$e^{-c}\le\lVert\chi(a)\rVert\le e^{c}$ on the positive real torus. The
bound is stated in `ℝ≥0`, with $e^{c}$ written `(Real.exp c).toNNReal`.

`exists_isCompact_siegel_normOne_bounded` states: for every bound $L$ there
is a compact $Y\subseteq G(\mathbb A)$ containing every $y$ in
`siegelSet hi hK hρ C Δ T₁` with $y\in G(\mathbb A)^1$ and
$\beta(H_0(y))\le L$ for all $\beta\in\Delta$.

The proof writes $y=n\,m\,a\,k$ with $H_0(y)=H_0(a)$
(`exists_height_eq_of_mem_siegelSet`). Put
$c=|L|+\sum_{\beta\in\Delta}|\beta(T_1)|$. For $\beta\in\Delta$ the Siegel
condition gives $\beta(H_0(a))>\beta(T_1)\ge -c$, and the hypothesis gives
$\beta(H_0(a))\le c$. For the restriction $\psi|_T$ of a rational character
$\psi$ of $G$, `pair_restrict_height` and `characterLog_eq_zero_iff` give
$\psi|_T(H_0(y))=0$, because $y$ has norm one. The simple roots together with
these restricted characters span the rational character space
(`simpleRelativeRoots_restrictedCharacters_ratSpan_eq_top`). So the
character box
$$
\{a : e^{-c}\le\lVert\chi(a)\rVert\le e^{c}\ \text{for all}\ \chi\in\Delta\cup\{\psi|_T\}\}
$$
is compact by `PositiveRealTorus.isCompact_characterBox`. The required $Y$ is
the product set of the compact factors with this box (`productSet`). It is
compact by `isCompact_productSet`, and $y$ lies in it by
`mem_productSet_iff`.

## Restricting an automorphism to a stable subgroup

Let $j\colon M\to G$ be a monomorphism representing a subgroup functor $H$ of
$G$ with $H=\theta^{-1}(H)$ for an automorphism $\theta$ of $G$. The lemmas
`range_comp_hom_le_of_preserves` and `range_comp_inv_le_of_preserves` show
that the images of $j\circ\theta$ and $j\circ\theta^{-1}$ lie in the image of
$j$ (by `comp_mem_iff` and `inv_hom_comp`). The definition
`restrictIso hj θ hH : M ≅ M` factors both through $j$ with
`SubgroupFunctor.rangeFactor`. The two inverse laws follow from
`IsRepresentedBy.hom_ext`. This is the usual restriction $\theta|_M$ of
$\theta$ to a $\theta$-stable closed subgroup. `restrictIso_hom_comp` records
$\theta|_M\,;j=j\,;\theta$, and `map_adelicPointsIso_restrictIso` gives the
same identity on adelic points:
$j(\theta|_M(x))=\theta(j(x))$ for $x\in M(\mathbb A)$.

## Finiteness on a standard Levi

`exists_finite_familyLeviSupport` works with a standard parabolic family
`fam` and a standard index $J$: Levi $M=M_J$ with inclusion
$j=l_J\,;p_J$, radical $U_J$, parabolic $P_J$. Let $\theta$ be an
automorphism of $G$, let $\theta_M$ be an automorphism of $M$ with
$j\circ\theta_M=\theta\circ j$ on adelic points, and suppose $\theta$
preserves $U_J(\mathbb A)$. Let $S_R$ be a finset with underlying set $J$,
let $\Omega$ be compact and let $L$ be real. The theorem gives a finite set
$S\subseteq G(\mathbb A)$ with the following property. Suppose $y$ lies in
`siegelSet … C S_R T₁` and $\beta(H_0(y))\le L$ for $\beta\in S_R$. If
$\delta\in M(F)$, $v\in U_J(\mathbb A)$ and $z\in\mathfrak A_G$ satisfy
$$
z\,y^{-1}\,j(\delta)\,v\,\theta(y)\in\Omega,
$$
then $j(\delta)\in S$. The theorem needs no norm-one condition and no
bound from below on the heights. The central factor is absorbed by the
positive split centre $\mathfrak A_M$ of the Levi.

The proof runs as follows.

1. `fam.exists_relativeSiegel_decomposition` gives compact factors `CM` for
   $M$. Every $y$ in the Siegel set factors as $y=u\,j(q)\,k$ with
   $u\in U_J(\mathbb A)$, $k\in K$ and $q=a_M\,y_M$. Here $a_M$ is a point of
   the positive split component of $M$ (the image of `positivePointMap`),
   and $y_M$ is a norm-one point of the Siegel set of $M$ for `CM`, $S_R$
   and $T_1$, with $\beta(H_0^M(y_M))=\beta(H_0(y))$ for $\beta\in S_R$.
   Applied to $M$ (simple roots $J$, by `intrinsicStandardRootData`),
   `exists_isCompact_siegel_normOne_bounded` puts $y_M$ in a fixed compact
   $Y\subseteq M(\mathbb A)$.
2. Put $\Omega_2=\{k\,\omega\,\theta(k)^{-1} : k\in K,\ \omega\in\Omega\}$,
   which is compact as a continuous image of $K\times\Omega$. Put
   $\Omega_3=\lambda(p_J^{-1}(\Omega_2))$, where $\lambda$ is the continuous
   homomorphism `fam.leviProjection J` from $P_J(\mathbb A)$ to
   $M(\mathbb A)$. It is compact because $p_J$ is a closed embedding on
   adelic points (`isClosedEmbedding_map`).
3. `CentralAverageProof.finite_indices` for $M$, the automorphism
   $\theta_M$ and $D=E=Y$ gives a finite set $S_M\subseteq M(F)$ with this
   property: if $z_M\,x^{-1}\delta\,\theta_M(x')\in\Omega_3$ with
   $x,x'\in Y$ and $z_M\in\mathfrak A_M$, then $\delta\in S_M$. Put
   $S=j(S_M)$.
4. Given the data, lift $z$ to $z'\in\mathfrak A_M$ with $j(z')=z$
   (`fam.exists_canonical_lift_of_central`). Lift $u$, $v$ and $\theta(u)$
   to $U_J(\mathbb A)$ (`mem_range_map_iff_of_isRepresentedBy`). Writing
   $u$, $v$, $\theta(u)$ also for these lifts, form the product
   $$
   \pi=l(z')\,l(q)^{-1}\,u^{-1}\,l(\delta)\,v\,\theta(u)\,l(\theta_M(q))\in P_J(\mathbb A).
   $$
   Since $z$ is central (`canonicalSubgroup_le_center`),
   $p_J(\pi)=k\,(z\,y^{-1}j(\delta)\,v\,\theta(y))\,\theta(k)^{-1}\in\Omega_2$.
   The projection $\lambda$ is trivial on the radical
   (`leviProjection_radical`) and the identity on the Levi
   (`leviProjection_levi`). Hence
   $$
   \lambda(\pi)=z'\,q^{-1}\delta\,\theta_M(q)=z''\,\bigl(y_M^{-1}\delta\,\theta_M(y_M)\bigr),
   \qquad z''=z'\,a_M^{-1}\,\theta_M(a_M).
   $$
   Here $a_M\in\mathfrak A_M$ by
   `RestrictionSplitCentre.imageSubgroup_eq_canonicalSubgroup`, and
   $\theta_M$ preserves $\mathfrak A_M$
   (`RestrictionSplitCentre.map_mem_canonicalSubgroup`). Both factors are
   central in $M(\mathbb A)$, so $z''\in\mathfrak A_M$ and
   $\lambda(\pi)\in\Omega_3$. Step 3 gives $\delta\in S_M$.

`exists_finite_leviSupport` is the same result for the standard Levi
$M_R$ and radical $N_R$ of a set $R\subseteq\Delta$, stated with the
subgroups `levi i ν R` and `unipotent i ν R` of $G(\mathbb A)$. It assumes
that $\theta$ preserves the subgroup functors `standardLevi i ν R` and
`standardUnipotent i ν R`. It gives a finite $S\subseteq G(\mathbb A)$
containing every $m\in M_R(F)$ with
$z\,y^{-1}m\,v\,\theta(y)\in\Omega$, where $y$ is in
`siegelSet hi hK hρ C S_R T₁` with $\beta(H_0(y))\le L$ for
$\beta\in S_R$, $v\in N_R(\mathbb A)$ and $z\in\mathfrak A_G$. The proof
applies `exists_finite_familyLeviSupport` to the family
`StandardParabolicFamily.ofMaximalSplitTorus` with
$\theta_M=$ `restrictIso` and its compatibility
`map_adelicPointsIso_restrictIso`. The preservation of $N_R(\mathbb A)$ is
`adelicPointsIso_mem_unipotent`. The family's Levi and radical inclusions
agree with the standard ones by `Standard.leviToParabolic_comp` and
`Standard.unipotentToParabolic_comp`.
