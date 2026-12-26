# Regularity of the weights and the discriminant

`Langlands.TraceFormula.Local.ArthurRegularityStatement` states two facts used
in specializing Arthur's perturbation formula at an equisingular point. The
setting is that of `ArthurData` over a nonarchimedean local field of
characteristic zero, with the Euclidean volume convention of `ArthurWeighted`.

* For any twisted Levi point \(p\), any smooth affine model \(C\) of its Levi
  centralizer and every larger Levi index \(L\) including the original one,
  `X.quotientWeight C L` is continuous and Borel measurable on the left
  quotient by `X.stabilizer C`. This stabilizer is the image in \(G(F)\)
  of the rational points of the neutral component of \(C\).
* Suppose \(M\) is connected reductive. Write \(j\) for the twisted Levi chart
  and \(c(t)\) for the split central perturbation. Let \(s\in M(F)\) admit an
  ambient semisimple model at \(j(s)\), with connected ambient centralizer
  factoring through \(M\). Then for all \(t\) sufficiently near the identity
  in the whole parameter torus,
  \[
     D^{\widetilde G}(j(c(t)s))^{1/2}=D^{\widetilde G}(j(s))^{1/2}.
  \]
  Here `sqrtDiscriminant` uses the residue-normalized absolute value of the
  determinant of one minus the twisted adjoint differential on the quotient
  by its fixed space, followed by the nonnegative square root in \(\mathbb R\)
  and the inclusion into \(\mathbb C\).

Taking \(s\) to be the semisimple part in a Jordan decomposition supplies the
discriminant limit of `ArthurRecoveryStatement` by restriction to the approach
filter. The first assertion supplies its measurable weights. Domination of the
orbital densities is a distinct analytic condition.

## Origin

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.1.2, pp. 185–186 (`moeglin-waldspurger-2016-twisted-stabilization-1`),
define the weighted integral and describe recovery in the equisingular case.
The two assertions are internal regularity facts for these formulas. The
weight is locally constant before descent by invariance under the chosen
compact open subgroup on the right. For the second assertion, centrality of
\(c(t)\) in \(M\) preserves the original fixed space. The induced displacement
on the quotient by that space has nonzero determinant at one by semisimplicity.
Near one this determinant has constant absolute value, which also rules out
any increase of the fixed space.
