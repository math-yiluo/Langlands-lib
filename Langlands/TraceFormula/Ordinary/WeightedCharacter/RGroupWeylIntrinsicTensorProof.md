# Tensor factorization for intrinsic semistandard Weyl comparisons

`RGroup.weylIntrinsicTensor` proves `RGroup.WeylIntrinsicTensorStatement`.
Fix a family $T$ satisfying `WeylSections.IsActualFamily` and a representative
$A$ of the inducing orbit. Write $A^n$ for `conjugateBase`, the pullback of
$A$ by inverse conjugation along the compact Weyl lift. Let $E_p$ and $E_q$
be the `intrinsicTensor` identifications for $A$ and $A^n$. The conclusion
`MapsTensorFactors` gives complex linear maps $f$ and $g$ such that

$$
(T\,A)\bigl(E_p(v\otimes w)\bigr)=E_q(f(v)\otimes g(w)).
$$

Here $f$ maps the normalized induction of $A$ to that of $A^n$, and $g$
maps the normalized induction of the smooth contragredient of $A$ to that
of the smooth contragredient of $A^n$. The pair may depend on $A$.

## The comparison at the trivial twist

`actualFamily_certified` supplies an actual comparison $U$ for the
cocharacter presentations at the chosen $A$. By `comparisonAtOne`, the
map on this fiber is

$$
T\,A=C_q\circ U(1)\circ C_p^{-1},
$$

where `sourceFiberEquiv` and `targetFiberEquiv` give $C_p$ and $C_q$ from
the presented fibers to the intrinsic ones. The parameter $1$ denotes the
trivial twist of the chosen representative, so this calculation applies
at every representative. For the middle map, `unit_tensor` specializes
`weylTranslatedTensor` to $1$, with the corresponding conjugate parameter
on the target side.

## Changing tensor coordinates

`intrinsic_change` proves a formula for both directions of a change of
presentation. Its forward calculation on a pure tensor has three steps.

1. `leviCoefficientLeftTranslation_tmul` translates the first induced
   vector by `leviLeftTranslation` and the second by `leviDualLeftTranslation`.
2. `productInducedCoefficientLeviEquiv_symm_tensor` and
   `externalInductionLeviEquiv_symm_tmul` convert the Levi normalization
   to the intrinsic normalization separately on the two induced vectors.
3. `productInducedCoefficientTransport_tensor` transports the first vector
   by induction of the inducing equivalence $e$. On the second it uses
   induction of the smooth dual of $e^{-1}$, which has the required
   direction by contravariance.

Each resulting factor is an equivalence. In `tensor_change`, applying the
forward identity to the two inverse images and using injectivity of the
coefficient equivalence gives the inverse identity.

`intrinsic_fiber_change` specializes the translation to the identity
of the group. The parabolic and radical equalities in the cocharacter
presentation and `leviMembership` identify the subgroups, and the compact
factorizations supply compactness of both quotients. This is precisely
the change of presentation in `CoefficientFiber.fiberEquiv` followed by
transport of the inducing representation. `source_tensor` takes its
inverse formula for $C_p^{-1}$, and `target_tensor` takes its forward
formula for $C_q$. Finally `comparison_tensor` uses `tensor_triple` to
apply `MapsTensorFactors.comp` twice, composing the three vector maps and
the three dual maps in the displayed order. Rewriting by the equality
from `actualFamily_certified` gives the formula for the original $T\,A$.
