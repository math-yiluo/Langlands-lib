# The inner Hasse principle on the ambient cover

This module isolates the simply connected Hasse argument for a lifted
discrepancy in Labesse (2004), IV.2.2, pp. 514–515. Use the chart
$D:G_{\overline F}\simeq L_{\overline F}$ with inner twisting cochain
$u_\sigma$ and let $\rho:H\to L$ be the simply connected cover of the
derived group followed by its inclusion. Write
$B=\overline F\otimes_F\mathbb A_F$ and $\Delta$ for the diagonal map.
For a lift satisfying $u_\sigma=\rho(U_\sigma)z_\sigma$ with $z_\sigma$
central, `TwistedInnerForm.inner_hasse` proves that
\[
 Y\Delta U_\sigma\,\sigma(Y)^{-1}\in\Delta H(\overline F)
 \quad\text{for all }\sigma,\qquad Y\in H(B),
\]
implies the existence of a single $y_0\in H(\overline F)$ such that
\[
 Y\Delta U_\sigma\,\sigma(Y)^{-1}
 =\Delta(y_0 U_\sigma\,\sigma(y_0)^{-1})
 \quad\text{for all }\sigma.
\]
For a factorization $A$ in `ObstructionClass`, `A.coverDiscrepancy Y σ`
is the left side with $H=R.\mathrm{CG}$ and $U=A.\mathrm U$.
`Enlargement.Factorization.inner_hasse` specializes the theorem to these
data. Diagonality is required on the cover itself.

Choose a simply connected derived cover of $G$ and lift the chart to the
two covers by `HasseChart.lift_iso`. After projecting to $L$, its descent
identity is the one for $D$, since $z_\sigma$ acts trivially by
conjugation. The projection $\rho$ is finite as a composite of a finite
isogeny and a closed immersion. `HasseChart.galConj_eq` therefore gives
descent of the lifted chart, and `HasseChart.wideIso_action` gives it on
$B$-points. The transported geometric adelic Hasse principle in
`CriterionHasse` now applies to the simply connected cover of $G$.

For the application `exists_prenormTransporter_of_diagonal_lift`, let
$h$ lie in the image of the original group in the enlargement, and let
$t\in L(\overline F)$. Assume its discrepancy is
\[
 \Delta t\,\rho(Y\Delta U_\sigma\,\sigma(Y)^{-1})\,
 \Delta(z_\sigma\sigma(t)^{-1})
\]
inside the enlargement, with the same diagonality hypothesis. Substitute
$y_0$ and commute $z_\sigma$ past $\sigma(\rho(y_0))^{-1}$. The result is
the geometric discrepancy of $t\rho(y_0)$. The descent lemma
`exists_prenormTransporter_of_discrepancy` from `CriterionProductCoset`
then supplies the adelic factor of $h$. Constructing a translate with
such a lifted discrepancy from a trivial obstruction is a separate step.
