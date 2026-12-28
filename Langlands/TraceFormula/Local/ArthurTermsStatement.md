# Equisingular integrals at a central perturbation

In Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, II.1.2, pp. 185–186, the sum for a general $\gamma=u\eta$ uses
$J_{\tilde L}^{\tilde G}(a\gamma,\omega,f)$ with $\tilde L$ ranging over
the Levi spaces containing $\tilde M$. `ArthurTermsStatement` identifies
these integrals with `ArthurData.perturbedJ`, which uses a single quotient
for every term. This identification also gives absolute convergence of
each orbital integral.

The field is a characteristic-zero nonarchimedean local field in `Type`.
The Euclidean space of the root data can be in any universe. The split
coordinates and the restricted roots must satisfy
`ArthurData.HasAdjointWeights`. Thus the nonzero restricted roots give
nontrivial characters, the Levi differential intertwines the perturbed
adjoint action with the original one in the Levi, and the prescribed
weight maps detect every direction transverse to the Levi Lie algebra.

The filter of approach to one off the root walls is nontrivial. At every
rational point $p$ of the twisted Levi there exist Jordan data and a
centralizer model. For any such choices, for all sufficiently close
parameters $t$ off the walls, **simultaneously for all** Levi spaces $L$,
`ArthurData.IsPerturbedTerm` gives the following conclusions.

* The original chart is used for the base space. For the other spaces the
  point in the supplied larger chart is the image of `X.cen t * p`.
* There are Jordan data in that chart. The ambient point and its semisimple
  part agree with the images of `X.cen t * p` and `X.cen t * J.s`,
  respectively. The connected ambient centralizer of the point factors
  through the chart's Levi. Its rational points in the ambient group are
  exactly the original neutral Levi centralizer `X.stabilizer C`.
* For every orbital measure, continuous character $\omega$ and
  Schwartz–Bruhat test $f$, the density on this common quotient is
  integrable. The term equals `equisingularJ` for the Euclidean volume of
  the chart's relative height space. Equality of subgroups transports the
  orbital measure without a scaling factor.

This formulation combines general position for the original Levi with
rational Jordan uniqueness in the ambient group and absolute convergence at
equisingular points. It concerns the individual terms before multiplication
by the correction coefficients. It gives no uniform bound or convergence
of the corrected sum as $t$ tends to one.
