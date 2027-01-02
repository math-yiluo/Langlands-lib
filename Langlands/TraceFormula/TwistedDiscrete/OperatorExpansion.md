# Ordered expansion of a finite block

`TwistedOperatorFormulaStatement` states the operator formula at regular spectral parameters for [ordinary chambers](ProjectedWalls.md) with a [simplicial induced fan](CompatibleFan.md). The finite-dimensional complex spaces $E_Q$ may vary with the parabolic $Q$. The operators have target index first. The spectral parameter $z$ is a complex-valued real-linear form on ordinary heights. The parameter approaching zero in the chamber sum is a form on the quotient $V=A/(S+(t-1)A)$ with projection $q:H\to V$. These two arguments serve different purposes.

`OperatorExpansion.Formula` includes existence of a generic displacement and uniqueness of its selector for each such displacement. Let $X(\beta)_i=(Q_i,R_i)$ be the selected pairs. Write $D_i=\Phi'_{\beta_i,Q_i,R_i}(z(v_{\beta_i}))$, the [normalized adjacent derivative](IntertwiningGerms.md). With all unshifted arguments equal to $z$, `term` is
$$\frac{|\det_b(qv_{\beta_i})|}{m!}
 M_{P|Q_1}D_1 M_{R_1|Q_2}D_2\cdots M_{R_{m-1}|Q_m}D_m M_{R_m|P}.$$
The first factor after the scalar is the inverse of $M_{Q_1|P}$ by the functional equations. The [recursive product](OrderedIntertwiners.md) uses $M_{P|P}$ for an empty chain. `orderedSum` adds the terms over all labelled ordered projected bases, using $b$ as the unit of volume. At every `RegularAt` point the assertion gives
$$\lim_{\lambda\to0}\sum_c \frac{|\det_b w_c|}{\prod_i\lambda(w_{ci})}
 M_{P|r(c)}(z)M_{r(c)|P}(z+\lambda\circ q)
 =\operatorname{orderedSum}(z).$$
The limit uses the nontrivial filter off the denominators. The right-hand side is asserted analytic at $z$ in the full basis chart. The value in degree zero is the identity. The statement explicitly specializes to $t=1$, identifies the relations with $S$ and the degree with $\dim(A/S)$, and uses the fan and tuples in that quotient.

For $\ell\in V^*$ the parameter `axis` equals $\mathrm i\ell\circ q$. At a regular point of this form each term equals `axisTerm`, which uses the product of the individually transported derivatives. The arguments in `axisWord` are the real coordinates `TwistedCoroots.coordinates` of $\ell$ for that tuple, so that the $i$th derivative is evaluated at $\mathrm i\ell(qv_{\beta_i})$. The same limit is asserted with this sum as its value. This formulation applies directly at a regular imaginary parameter even if a preliminary computation used a generic complex parameter. It requires the analytic functional equations at the point in question. Regularity of actual standard operators on the imaginary axis and the identification of the actual induced chambers are separate inputs. No value at a pole is asserted.

The source is Müller and Wakatsuki, `muller-wakatsuki-2607-18870-v3`, SHA-256 `4394d09801144080ef2b3fd373731d6f7728082672b7713cbd7a8b56ed317f6a`, §§7–8, pp. 11–13, Theorem 8.1. For the identity twist see Finis, Lapid and Müller, [§§2.3–2.4, pp. 179–181, Theorem 2](https://annals.math.princeton.edu/wp-content/uploads/annals-v174-n1-p05-p.pdf#page=7), `finis-lapid-muller-2011-spectral-absolute`, SHA-256 `86271ace3fa54466817c3e6cc993a5a0b0dc8f287de5b69bda5832c9cb613746`.
