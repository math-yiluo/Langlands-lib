# Reducing the transfer square to pointwise comparison at zero

`transferSquare_of_expansionComparison` derives `TransferSquareStatement`
from a comparison of the two finite expansions. The hypothesis
`InducingParabolic.ExpansionComparison` is analytic. For each inducing form
it asks for a translate for which the transferred function is again an
inducing form, and equality of the two pointwise answers at zero.

The formula for `transferValue` comes from the geometric transfer of
`ProperLevi.Pointwise` in the section coordinates of `IsSectionModel`.
Write \(s_b(g)=\theta^{-1}(d^{-1}gb)\). In the model, the section \(v\)
is evaluated as \(\xi v\), so its transferred section is
\[
   g\longmapsto \xi(g)^{-1}\omega(s_b(g))\xi(s_b(g))v(s_b(g)).
\]
For a transfer at \(a\), right translation on the target by \(ba^{-1}\)
gives that formula since \(s_a(gba^{-1})=s_b(g)\).
`translated_transfer` proves this by the graph description on both sides
and equivariance of evaluation. It needs no existence theorem for transfers.

`expansion_section` checks continuity, left invariance and split-component
equivariance of the finite sum at zero term by term. The defining property
of `IsStandardAtZero` identifies its Hilbert class. On a represented
inducing form, the two paths around the square therefore have equal
representatives after translation by \(ba^{-1}\). To move the translation
past the standard operator on the target side, `ExpansionComparison.square`
uses `standardAtZeroAction` with the common character twist. The translation
preserves norms, so the original values agree. Finally `ext_on_forms`
extends the identity to the completed space. The choice of \(b\) can
depend on the form since the translation is cancelled before this last step.

The subgroup equalities in `IsSectionModel` put the two hypotheses on
\(\omega\) into the canonical quotient presentations when applying the
analytic comparison.
