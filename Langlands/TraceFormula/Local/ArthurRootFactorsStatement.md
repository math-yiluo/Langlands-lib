# Root factors in the discriminant of a central perturbation

Let $F$ be a nonarchimedean local field of characteristic zero.
In the setting of `ArthurData` write $j$ for the twisted Levi chart
`X.A.point`, $a(t)$ for the central parameter `X.cen t`, and
$\chi_\alpha(t)$ for `eval (X.χ α) t`. Assume `X.HasAdjointWeights`.
In particular every nonzero restricted root is represented by a nonzero
character, the adjoint action intertwines with that on the Levi, and
the given weight maps detect all directions transverse to the Levi.

For $s$ in the Levi with a `SemisimpleModel` for $j(s)\theta$, put
$$
 K_G=\ker(1-\operatorname{Ad}(j(s)\theta)),\qquad
 K_M=\ker(1-\operatorname{Ad}(s\tau)).
$$
`ArthurRootFactorsStatement` gives a list $\alpha_1,\ldots,\alpha_n$
of nonzero restricted roots, possibly with repetitions, such that
$n+\dim_F K_M=\dim_F K_G$. For all $t$ sufficiently close to $1$
off the root walls,
$$
 d_{G,\theta}(j(a(t)s))=
 \left|\prod_{k=1}^n(1-\chi_{\alpha_k}(t))\right|_F^{1/2}
 \,d_{G,\theta}(j(s)).
$$
Here $d_{G,\theta}$ is `sqrtDiscriminant`, with residue-normalized
absolute value and the nonnegative square root embedded in $\mathbb C$.
The list is chosen before $t$. Its order and the choice among roots
with the same character need not be unique. The product is $1$ when
the two dimensions agree.

This is a derived calculation for the discriminant in the perturbation
terms of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, II.1.2, pp. 185–186. Arthur, *The local behaviour of
weighted orbital integrals* (1988), §6, pp. 251–252, separates the
ambient and centralizer factors in (6.3). In the twisted local setting
the determinant on the quotient by $K_G$ has locally constant absolute
value. The remaining displacement on $K_G$ modulo the image of $K_M$
has a diagonal action on its dual in coordinates supplied by the
weight maps. This accounts for the product and its length. The
differences in this formula come from the displacement $1-\operatorname{Ad}$.
The correction family uses the separate base
$|\chi_\alpha(t)-\chi_\alpha(t)^{-1}|_F$.
