# The diagonal Levi of split GL₂ in the ordinary discrete term

`Langlands.TraceFormula.Ordinary.GLTwo.levi F` specializes `ProperLevi.LeviDatum`
to the identity twist on the adelic points of the general linear group scheme
of degree two over a number field $F$. The subgroup `diagonal F` is the image
of the **rational** diagonal torus. The radical is the **adelic** upper
unitriangular group, transported by `GeneralLinearGroupPoints.adelicEquiv`.
The real space of the torus has one coordinate per diagonal entry, and the
scalar center gives the diagonal line. The action function on the ambient
group is extended by the coordinate swap off the rational diagonal. Only its
values on the rational normalizer enter the class determinants.

## Rational representatives

`principal` transports the principal embedding along the rational point
identification. `adelicEquiv_principal` identifies its matrix coordinates
with the ordinary principal matrix embedding. Injectivity and the range
calculation allow us to check the rational normalizer in matrices.

In `normalizer_cases`, conjugate $D=\operatorname{diag}(1,-1)$ to a diagonal
matrix $D'$ and use $gD=D'g$. A row with two nonzero entries would force the
same diagonal entry of $D'$ to equal both $1$ and $-1$. Neither column of an
invertible matrix vanishes. Hence $g$ is diagonal or $gw^{-1}$ is diagonal,
where $w$ is the unsigned exchange matrix. Direct conjugation by $w$ switches
the two diagonal units. `class_cases` transports these alternatives to the
quotient used by `ProperLevi.TwistedClass`.

## Weight

This is the ordinary specialization of the Weyl and determinant factors in
Arthur, *The invariant trace formula II. Global theory*, §4, pp. 516–517,
(4.3)–(4.4). For the fixed-radius discrete term with central character see
also *A stable trace formula I. General expansions*, §3, pp. 39–40,
(3.5)–(3.6). The calculation is internal to the `ProperLevi` model.

The determinants of $u-1$ on $\mathfrak a_T/\mathfrak a_G$ are $0$ and $-2$
by `ProperLevi.quotientDet_one_sub_one` and `ProperLevi.quotientDet_swap_sub_one`.
They separate the two classes. `weyl_order` counts them via a bijection with
`Bool` and `ProperLevi.nat_card_twistedClass`. A zero determinant excludes a
zero-dimensional quotient, proving `proper`. There is exactly one regular
class, `regular F`, represented by the exchange. `coefficient_factors`
expresses the coefficient using the trivial subgroup and $S_2$, and
`coefficient` evaluates it as

$$
\frac{|W_0^T|}{|W_0^G|}\,|\det(w-1)|^{-1}
= \frac{1}{2}\cdot\frac{1}{2}=\frac{1}{4}.
$$

`sum_regular` applies this calculation to any complex summand on regular
classes. It leaves the operator trace and all Haar normalizations inside the
summand. The computation does not construct the spectral spaces or prove an
analytic trace formula.
