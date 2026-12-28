# Rational components from normalizer representatives

`endoscopicIndex_of_inputs` gives a conditional proof of `EndoscopicIndexStatement`, the geometric assertions behind Labesse, *Stable twisted trace formula: elliptic terms* (2004), Proposition IV.3.5 and Corollary IV.3.6, pp. 519–520. It combines the two bijections below with the inclusion and the two component transport theorems of `EndoscopicComponentTransport`.

## The stable centralizer criterion

Let $U$ be an admissible triple over a number field, with connected reductive ambient group, quasi-split twist $\theta^*$, special point $q$, torus $T$, conorm $c$ in the coinvariant torus and endoscopic point $p=\iota(c)$. Write $I_q$ and $I_p$ for the two stable centralizers.

`AdmissibleTriple.CentralWeylCriterionStatement` states the following assertion. Suppose a geometric point $x$ of the quasi-split group satisfies $x^{-1}q\theta^*(x)=q$ and carries $T$ to itself with action $w$ on its coinvariants (`T.Carries T x w`). Then

$$ x\in I_q \quad\Longleftrightarrow\quad w\in U.A.\mathrm{centralWeyl}(c). $$

Membership on the right means that some element of $I_p$ acts on the marked torus by $w$. This formulation isolates the comparison used on p. 520. Lemma II.1.5 (p. 484) describes the component group by normalizers modulo the Weyl group of the stable centralizer, with the fixed torus contained in that centralizer. The proof of Corollary II.4.5 (p. 496) uses Lemma II.4.4 to identify the two stable centralizer Weyl groups. The criterion expresses their comparison on the coinvariants for a representative already in the full twisted centralizer. This module states the criterion and uses it as a hypothesis.

## Passing to cosets

`ComponentCount.quotientEquivClasses` compares the left cosets $W/K$ with the right cosets $Ix$ meeting a predicate $P$. Suppose a relation $R(w,x)$ admits a representative satisfying $P$ for each $w$, every $Iy$ with $P(y)$ contains such a representative, and two representatives satisfy

$$ xy^{-1}\in I \quad\Longleftrightarrow\quad w^{-1}v\in K
   \qquad (R(w,x),\ R(v,y)). $$

Choosing one representative for each $w$ gives a map to `Classes I P`. The equivalence gives descent to the quotient and injectivity. It also identifies the chosen representative with any other for the same $w$, which gives surjectivity by the covering hypothesis. No normality is needed. The inverses in both applications below account for the two coset conventions.

## The character stabilizer

For `AdmissibleTriple.pair_components` take $W=$ `autAt c`, $K=$ `centralAt`, $I=I_q$ and let $P(x)$ mean that $x$ carries the admissible pair to itself, including its character. This gives the target `SpecialData.Fix`. The relation says that $x^{-1}$ carries $T$ to itself by $w$.

* `lift_autAt` forms the subgroup of automorphisms admitting such a simultaneous representative. Products use the representatives in reverse order. For a generator satisfying `Fixes`, `conj_of_conorm` adjusts a torus representative to fix $q$ by twisted conjugation. The reverse implication of `AdmissibleTriple.WeylComparisonStatement` gives the special-point descent condition. `SpecialPairsStatement` supplies the transport and `pair_character` gives character preservation. The subgroup therefore contains the closure defining `autAt`. Conversely the forward comparison gives the discrepancy condition for any such representative. Adjusting the normalizer by a torus element to be twist-fixed shows that its action fixes the conorm (`fixes_conorm`). Thus `fixes_autAt` holds throughout the closure.
* Given $P(y)$, apply `AmbientToriStatement` to $y^{-1}$ and obtain $g\in I_q$ so that $x=(y^{-1}g)^{-1}$ represents a torus action. The trivial transport for $g$ from `SpecialIndexStatement` and the pair transport laws give $P(x)$. The forward Weyl comparison, `centralWeyl_le`, the existence of transport for related tori and `endoscopic_character` give an endoscopic automorphism satisfying `Fixes` (`autAt_of_pair`). Also $xy^{-1}=g^{-1}\in I_q$.
* For two representatives, $xy^{-1}$ carries the pair to itself and acts on the coinvariants by $w^{-1}v$. Apply `CentralWeylCriterionStatement` to this product.

The transport and character arguments use `EndoscopicTransportStatement`, `EndoscopicWeylStatement`, `EndoscopicRestrictionStatement`, `TransportNaturalityStatement` and `PreCharacterStatement` through the comparison lemmas of `AdmissibleTripleReduction`. The descent condition here is the one for the special data, including the cochains.

## The inner subgroup

`AdmissibleTriple.inner_components` takes $W=$ `innerAt`, restricts `centralAt` to $W$, and uses $I=I_p$. Now $P(x)$ says that $x$ centralizes $p$ and that $x\sigma(x)^{-1}\in I_p$ for every $\sigma$. The relation says that $x$ acts on the marked torus by $w^{-1}$.

By `AdmissibleTriple.MarkedTorusStatement`, an element acting trivially on that torus belongs to the torus, which lies in $I_p$. Thus if $x$ acts by $r$, it belongs to $I_p$ exactly when $r$ belongs to `centralWeyl c` (`stable_iff_weyl`). This proves the coset comparison by applying `acts_div` to $xy^{-1}$. It also applies to $x\sigma(x)^{-1}$, whose action is $r\sigma(r)^{-1}$ by `acts_discrepancy`. Injectivity of $\iota$ identifies centralizing $p$ with fixing $c$. Together these give `rational_iff_fixes`.

The endoscopic Weyl group realization provides a representative of the inverse of each inner automorphism. It satisfies $P$ by `fixes_autAt` and `rational_iff_fixes`. Conversely, given $P(y)$, the marked torus comparison gives $h\in I_p$ such that $hy$ acts on the torus by some $r$. Since $\sigma(p)$ differs from $p$ by a central factor, the stable centralizer is Galois invariant (`stable_smul`). Hence $P(hy)$ by `rational_mul`. Realization puts $r$ in the Weyl group, `weyl_le` makes it an automorphism, and `rational_iff_fixes` puts it in the stabilizer. Its inverse together with $hy$ gives the required representative of $I_py$.
