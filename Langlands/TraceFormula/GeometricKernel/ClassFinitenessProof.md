# Proof of the class-finiteness theorem

`Langlands.TraceFormula.GeometricKernel.Adelic.classFiniteness` proves
[`Adelic.ClassFinitenessStatement`](ClassFiniteness.md). It assumes the
three hypotheses of the statement: `JordanStatement`
([`Jordan`](Jordan.md)), `Adelic.ClassStabilityStatement`
([`ClassStability`](ClassStability.md)) and `Adelic.SiegelSupportStatement`
([`SiegelSupport`](SiegelSupport.md)). It also uses the Levi-level
finiteness `exists_finite_leviSupport` of
[`ClassFinitenessLevi`](ClassFinitenessLevi.md). The source of the statement
is cited on its page. The proof below is the Lean route.

Notation: $G$, $T$, $\nu$, $\theta$ and the based action `b` are as in the
statement. $\Delta$ is the set of simple relative roots and $\sigma$ is the
permutation `b.perm` of $\Delta$. For an index $I$ (a set of
$\sigma$-orbits), $J=$ `roots b.perm I` is the set of simple roots in those
orbits. $P_J$, $N_J$ and $M_J$ are the standard parabolic, its unipotent
radical and its Levi: `parabolic`, `unipotent` and `levi` in $G(\mathbb A)$.
$\mathfrak A_G$ is the positive split centre and $G(\mathbb A)^1$ is the
norm-one subgroup. The lemma `mem_parabolic_of_mem_parabolicRationalImage`
in the same module says that the image of $P_J(F)$ in $G(\mathbb A)$ lies in
`parabolic i ν J`.

## Choice of the finite set

1. **Siegel data.** `ArthurTruncation.arthurSiegelSets` gives an Iwasawa
   compact subgroup $K$, and `bijective_restrictToTorus_minimal` gives the
   torus-restriction bijection. `iwasawaSiegelCovering` gives compact
   factors `C` with compact subgroup $K$ and a point $T_1$. For every
   $S_1\subseteq\Delta$, $G(\mathbb A)$ is the product of the image of
   $P_{S_1}(F)$ with `siegelSet hi hK hρ C S₁ T₁`. Put
   $r=\sum_{\beta\in\Delta}|\beta(T_1)|$. `SiegelSupportStatement` for $K$,
   `C`, $\Omega$ and $r$ gives a constant $c>0$.
2. **Levi sets.** Let $I'$ be any index and $R=$ `roots b.perm I'`. By
   `b.Transports` and `Adelic.image_roots`, $\theta$ preserves the standard
   Levi and the standard radical of $R$. `exists_finite_leviSupport` with
   the bound $L=c+\operatorname{ord}(\sigma)\,c$ gives a finite set
   $S_{I'}\subseteq G(\mathbb A)$. There are finitely many indices
   (`TwistedParabolic.indices`). So $S_0=\bigcup_{I'}S_{I'}$ is finite.
3. **The set of classes.** Put
   $S=\bigcup_{m\in S_0}\{o : m\in o\}$. `JordanStatement` says that every
   class lies in the rational points and that a rational point lies in
   exactly one class. So each set $\{o : m\in o\}$ has at most one element,
   and $S$ is finite.

## Every active class lies in the set

Fix $I$, $x\in G(\mathbb A)$, $d\in P_J(F)$, $n\in N_J(\mathbb A)$ and
$z\in\mathfrak A_G$ with $z\,x^{-1}d\,\theta(nx)\in\Omega$, and a class $o$
with $d\in o$.

1. **Reduction to a Siegel point.** Write $x=w\,x_1$ with
   $w\in\mathfrak A_G$ and $x_1\in G(\mathbb A)^1$
   (`RestrictionSplitCentre.exists_canonicalSubgroup_mul_projection`,
   `RestrictionSplitCentre.canonicalNormOneProjection`). The covering with
   $S_1=J$ gives $x_1=\pi y$ with $\pi\in P_J(F)$ and $y$ in
   `siegelSet hi hK hρ C J T₁`. Since $\pi$ is rational,
   $y=\pi^{-1}x_1$ has norm one (`rationalSubgroup_le_normOneSubgroup`).
   Put
   $$
   d'=\pi^{-1}d\,\theta(\pi),\qquad n'=\pi^{-1}n\,\pi,\qquad
   z''=z\,w^{-1}\theta(w).
   $$
   Then $d'\in P_J(F)$, because $\theta$ preserves $P_J$
   (`adelicPointsIso_mem_parabolic`). Also $n'\in N_J(\mathbb A)$
   (`parabolic_conj_mem_unipotent`). And $z''\in\mathfrak A_G$, because
   $\theta$ preserves $\mathfrak A_G$
   (`Endoscopy.Truncation.adelicPointsIso_mem_canonicalSubgroup_iff`).
   Since $w$ and $\theta(w)$ are central
   (`canonicalSubgroup_le_center`),
   $$
   z\,x^{-1}d\,\theta(nx)=z''\,y^{-1}d'\,\theta(n'y)\in\Omega .
   $$
   The twisted-conjugation invariance in `JordanStatement` gives $d'\in o$.
2. **Siegel support.** Let $H=H_0(y)$. By
   `exists_height_eq_of_mem_siegelSet`, the Siegel condition gives
   $\alpha(H)>\alpha(T_1)\ge-r$ for $\alpha\in J$. With the empty set of
   roots the chamber condition is vacuous (`mem_siegelSet_iff`). So $y$ also
   lies in `siegelSet hi hK hρ C ∅ 0`, the set used in
   `SiegelSupportStatement`. That statement gives two facts:
   (a) $|a(H)-\sigma(a)(H)|\le c$ for every $a\in\Delta$;
   (b) $d'\in P_R(F)$ whenever $R\subseteq J$ and $\alpha(H)>c$ for all
   $\alpha\in J\setminus R$.
3. **The Levi index.** Let $I'$ be the set of orbits in $I$ that contain a
   simple root $a$ with $a(H)\le c$, and let $R=$ `roots b.perm I'`
   $\subseteq J$. Every $\alpha\in J\setminus R$ has $\alpha(H)>c$, so (b)
   gives $d'\in P_R(F)$. Let $\beta\in R$, and take $a$ in the orbit of
   $\beta$ with $a(H)\le c$. Then $\beta=\sigma^k(a)$ for some natural
   number $k<\operatorname{ord}(\sigma)$
   (`Equiv.Perm.SameCycle.exists_pow_eq'`). Applying (a) $k$ times gives
   $$
   \beta(H)\le a(H)+k\,c\le c+\operatorname{ord}(\sigma)\,c .
   $$
4. **Class stability.** By `exists_leviLatticeEquiv`, $d'=m\,r'$ with
   $m\in M_R(F)$ and $r'$ a rational point of $N_R$. $\theta$ preserves
   $N_R$ (by `b.Transports`). So `exists_unipotentAut` gives $r_0$ in
   `lattice i ν R` with $\theta(r_0)=r'$.
   `ClassStabilityStatement` for $I'$ gives
   $m\,\theta(r_0)\in o\iff m\in o$, hence $m\in o$.
5. **Levi finiteness.** $y$ lies in `siegelSet hi hK hρ C R T₁`
   (`siegelSet_mono`, since $R\subseteq J$). The radicals satisfy
   $N_J(\mathbb A)\subseteq N_R(\mathbb A)$
   (`ArthurTruncation.Idempotence.unipotentRange_le`), and $\theta$
   preserves $N_R(\mathbb A)$ (`adelicPointsIso_mem_unipotent`). So
   $v=\theta(r_0n')\in N_R(\mathbb A)$, and
   $$
   z''\,y^{-1}m\,v\,\theta(y)=z''\,y^{-1}d'\,\theta(n'y)\in\Omega .
   $$
   With the bound of step 3, the defining property of $S_{I'}$ gives
   $m\in S_{I'}\subseteq S_0$. Since $m\in o$, the class $o$ lies in $S$.

Only the standard axioms `propext`, `Classical.choice` and `Quot.sound`
are used.
