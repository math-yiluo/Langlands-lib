# Recognizing the special part of an ordinary parameter space

`MW.specialLabel A Y` takes the ordinary parameter of a special pair over the point of $Y$. This construction combines Labesse (2004), III.3.3–6 and III.4.3–4, with Mœglin–Waldspurger (2016), vol. 2, VII.1.1–2. By `LPair.equivalent_of_special` and `MW.parameter_eq`, any special pair over that point gives the same label. Consequently equality of two special labels is equivalent to stable conjugacy of their special points. In `project_eq_cls_iff` this identifies the quotient fibres of `PairExpansion.project` with the corresponding fibres of the ordinary parameter.

## Recovering the prenorm at a specified endpoint

Let $p$ be rational elliptic. Then `MW.ellipticLabel_eq_specialLabel_iff` gives

$$\chi(p)=\operatorname{specialLabel}(Y)\quad\Longleftrightarrow\quad
Y.\mathrm{point}\text{ is a special prenorm of }p.$$

For the forward direction choose an ordinary prenorm $X$ of $p$ and a special pair $B$ over the point of $Y$. Equality of parameters gives equivalence of $B$ and $X$. `TwistedInnerForm.specialPrenorm_of_equivalent` works over any field of characteristic zero. Compose the transporter $y$ in that equivalence with the element $x$ realizing $X$. The product $yx$ puts the point at $B.\mathrm{point}$ and gives the cochain

$$a'_\sigma=y X.a_\sigma\,\sigma(y)^{-1}.$$

The discrepancy $b_\sigma=a'_\sigma B.a_\sigma^{-1}$ belongs to the stable centralizer $I$ by the equivalence condition. Since $I\subseteq J$, the new cochain takes values in $J$. Descent follows from rationality of $p$, and the defect identity holds for any translated cochain. If $B.a_\sigma$ acts on $I$ by conjugation by $c_\sigma\in I$, the new cochain acts by conjugation by $b_\sigma c_\sigma\in I$. This proves speciality at the required point.

Conversely a special prenorm computes both labels. This comparison imposes no existence condition on the special endpoints of other rational classes.
