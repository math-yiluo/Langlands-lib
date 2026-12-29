# Descent and orthogonality on the two sharp quotients

`sharpQuotient` proves `SharpQuotientStatement`. The character argument comes
from Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, II,
X.8.2, pp. 1243–1244. The comparison below explains why the printed quotient
and its further quotient by the diagonal give the same projection.

## The two kernels

Write \(P=G_\sharp(F_V)\), \(I=\operatorname{im}G(F_V)\) in \(P\) and
\(B=G_\sharp(F)K_\sharp^V\), with \(P\) embedded in the adeles by extension
by one. Reading \(G(F_V)\) by its image, the denominator printed on p. 1244
is \(I(B\cap I)=I\). For \(Q=P/I\) (`LocalQuotient`), `coordinates_surjective`
lifts a class in each local factor. The local kernel descriptions give
`coordinates_one` coordinate by coordinate.

The further quotient \(H_V\) (`HV`) divides \(Q\) by the image of the
rational sharp points integral off \(V\). These give the displayed
coordinates of \(B\cap P\). The map `classOf` is onto by composition and
\(H_V\) is finite since \(Q\) is a finite product of finite groups.
By `class_one`, an element \(x\) belongs to the second kernel precisely when
there is **one** such rational point \(d\) for which every
\(x_u d_u^{-1}\) lies in the local image. Indeed the tuple of local classes
of \(x\) must equal the tuple coming from \(d\).

## Character ratios

For \(\chi\in\mathcal C(V)\), write \(\chi_V\) for `evalAt`, the product
of its displayed components. On adeles integral off \(V\), `eval_restrict`
identifies the global evaluation with this product. `integral_induction`
starts with the outside compact, on which both evaluations are trivial,
and inserts one local element at a time. Thus automorphy gives
\(\chi_V(d)=1\) on the integral diagonal. On the local images all such
characters have the same restriction by `extends_omega`. Consequently
\(\rho=\xi_V/\chi_V\) kills the full kernel of `classOf`. Applying this to
\(xy^{-1}\) proves `ratio_class` even when the individual characters do
not descend.

Under `Large V`, equality of displayed evaluations gives equality on each
single factor by `eval_restrict` and then equality of the adelic characters
by `unique_of_large`. Thus if \(\chi\ne\xi\), choose \(a\in P\) with
\(\rho(a)\ne 1\). Translation by the class of \(a\) permutes the sum
\(S=\sum_{h\in H_V}\rho(t(h))\) for any section \(t\). By `ratio_class`
this gives \(S=\rho(a)S\), so \(S=0\). If \(\chi=\xi\), each summand is one.
Dividing by \(|H_V|\) gives `mean_ratio`.

## Comparing the means

Let \(f\) be constant on the fibres of `classOf`. For any sections \(s\)
of `coordinates` and \(t\) of `classOf`, `mean_comparison` proves
\[
 |Q|\sum_{h\in H_V} f(t(h))
 =\sum_{q\in Q}\sum_{h\in H_V} f(s(q)t(h))
 =|H_V|\sum_{q\in Q} f(s(q)).
\]
For fixed \(q\), left translation permutes \(H_V\). For fixed \(h\),
right translation permutes \(Q\), and equal classes in \(Q\) have equal
images in \(H_V\). Both orders are nonzero in \(\mathbb C\), so dividing
by their product equates `printedMean` and `mean`. This comparison needs
no largeness hypothesis.
