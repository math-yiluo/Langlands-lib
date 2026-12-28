# The Langlands criterion from two arithmetic assertions

`langlandsCriterion_of_defect` proves a conditional form of the criterion
of Labesse, *Stable twisted trace formula, elliptic terms* (2004), Theorem
IV.2.2, pp. 513–515. The reverse implication comes from
[CriterionComparison](CriterionComparison.md). The forward implication
uses two arithmetic hypotheses. This module does not prove either one.

* `InnerImageCoversStatement` from [SpecialBracketReduction](SpecialBracketReduction.md)
  asks that every ambient class have the same image in the relative
  classes as the inner abelianization of some adelic point of the inner
  form. This permits a reduction to the unit ambient cycle.
* `SimplyConnectedDefectStatement` isolates the change of base point
  needed after that reduction. It concerns an arbitrary simply connected
  semisimple group $C$ over a number field $F$. Let
  $B=\bar F\otimes_F\mathbb A_F$ and $\Delta:C(\bar F)\to C(B)$ be
  the diagonal map. For every locally constant function
  $m:\operatorname{Gal}(\bar F/F)\to C(B)$ assume that
  $m_\sigma\sigma(m_\tau)m_{\sigma\tau}^{-1}$ belongs to both
  $\Delta C(\bar F)$ and $Z(C)(B)$ for every $\sigma,\tau$. The assertion
  asks for one $v\in C(B)$ with
  $v m_\sigma\sigma(v)^{-1}\in\Delta C(\bar F)$ for every $\sigma$.
  The center here is the scheme center. The defect can be nontrivial.

The second assertion is a derived formulation of the lifting problem
in the proof on p. 515. The geometric error in the stable cover equation
leads to precisely this hypothesis, as the following calculation shows.

## Returning from the adjusted cochain

Use the notation of [CriterionStableDefect](CriterionStableDefect.md).
For any cover reduction take the locally constant lifts of `exists_lift_c`.
Then $m_\sigma=\gamma_b(k_\sigma)L_\sigma$ is locally constant and
`adjusted_defect` gives both required memberships. Apply the second
hypothesis to $C_I$ and set $V=\gamma_{b^{-1}}(v)$, so $\gamma_b(V)=v$.
Using `shiftAction_stableAction`, `exists_shifted_correction` computes

$$
Y_\sigma=V k_\sigma\gamma_{S_\sigma}(\sigma V)^{-1},\qquad
\gamma_b(Y_\sigma)=v m_\sigma\sigma(v)^{-1}L_\sigma^{-1}.
$$

Thus $\gamma_b(Y_\sigma)$ is diagonal.

## Passing to the ambient cover

Let $f:C_I\to C_G$ be `R.lift`. At the unit ambient cycle the image
$T$ of `A.t` is $b^{-1}h$ with $h$ diagonal by `C.torus`. Lifted
conjugation is compatible with $f$ by `liftedConjugation_map`.
For a diagonal point of $C_G(B)$ there is a diagonal preimage under
conjugation by $h$. Indeed `exists_geometric_preimage` lifts $h$ modulo
the center to a diagonal cover point and uses its inverse to conjugate
the given point. Applying this to $f(\gamma_b(Y_\sigma))$ and then
undoing the shift gives $f(Y_\sigma)=\gamma_T(\Delta g)$ for some
geometric $g$ (`exists_torus_preimage`). Here $\gamma$ on ambient points
denotes the ambient lifted action.

`residual_on_lift` calculates the action of the residual factor on
$f(\sigma V)$. The image of the center of $J$ fixes the image of $f$,
and the central factor acts trivially. Thus the result is
$f(\gamma_{S_\sigma}(\sigma V))$. Multiplying by $f(Y_\sigma)$ on the
left gives $f(V k_\sigma)$, the equation in `IsStableCorrection`.

Finally `trivialObstructionTransporter_of_defect` uses the first
arithmetic hypothesis in `hasProductTransporter_of_correction` from
[CriterionCorrection](CriterionCorrection.md). The newly proved
correction supplies its remaining input at the unit cycle. The product
transporter yields the required geometric discrepancy and
`langlandsCriterion_of_comparison` gives the conditional equivalence.
