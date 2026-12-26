# Unfolding a rank-one tail pairing

For a morphism $p:P\to G$, `HasDisjointParabolicSupport` requires that for each $x\in G(\mathbb A)^1$ at most one representative of $p(P(F))\backslash G(F)$ gives a nonzero value of $f(\gamma x)$. For a measurable function invariant by $p(P(F))$, `unfold_disjoint_parabolic` proves that integrability of the periodization on the rational quotient implies integrability on the parabolic quotient and equality of the two integrals.

The proof lifts the chosen representatives to the norm-one group and identifies the rational parabolic subgroup there by pulling back the ambient rational image. Rational invariance of the periodization transfers its integrability to the chosen fundamental domain. Disjointness gives the pointwise identity
$$
\left|\sum_\gamma f(\gamma x)\right|=\sum_\gamma |f(\gamma x)|.
$$
Thus the hypothesis of `EisensteinConstantTerm.integral_unfold` holds. The translated copies of the rational fundamental domain form a parabolic fundamental domain. Invariance permits its replacement by the one defining the parabolic quotient Haar measure.

For Arthur truncation at parameter $T$, `minimalTailProduct` multiplies the conjugate of the cutoff minimal constant term of $f$ by the cutoff minimal constant term of $g$. The product is measurable, invariant under the minimal rational parabolic and invariant under the adelic unipotent radical for locally bounded measurable rational-invariant inputs. This follows from the corresponding properties of the constant terms and the cutoff.

Let $S$ realize truncation by orthogonal projection on the canonical $L^2$ space, and take $u,v$ whose pullbacks to the norm-one quotient agree almost everywhere with the restrictions of such $f,g$. Suppose there is one simple relative root and the minimal cutoff is disjoint. Then `IsCanonicalTruncation.unfold_tail_pairing` proves that the product is integrable on $P(F)\backslash G(\mathbb A)^1$ and its integral is
$$
\langle u-\operatorname{pr}_S u, v-\operatorname{pr}_S v\rangle.
$$
Indeed `IsCanonicalTruncation.apply_restriction` identifies both differences on representatives. The pointwise `HasDisjointMinimalCutoff.tail_product` from `RankOneCutoff` identifies their scalar pairing with the periodization above. Its integrability follows from the $L^2$ inner product estimate, so the unfolding lemma applies directly. No growth or decay bounds on the individual constant terms are needed here.
