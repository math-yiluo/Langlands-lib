# The Weil index of a scaled norm form in every universe

The module `Langlands.Theta.WeilIndex.NormFormShrink` proves `weilIndex_mul_norm_shrink`.
Let `F` be a nonarchimedean local field with `2 ≠ 0`, `E/F` a quadratic extension
presented by a quadratic involution `c` with a generator `δ` (`IsQuadraticInvolution c δ`),
carrying its module topology, and `ψ` a continuous nontrivial unitary character of `F`.
For every `t ∈ Fˣ`,

`γ(z ↦ ψ(t N_{E/F}(z))) = η(t) · γ(z ↦ ψ(N_{E/F}(z)))`,

where `γ` is `weilIndex` and `η(t)` is `1` if `t` is a norm from `E` and `-1` otherwise.
This is the norm-form formula `weilIndex_mul_norm` of `Langlands.Theta.WeilIndex.NormForm`
(GKT Corollary 11.4 for the one-dimensional Hermitian space, with the sources cited on
that module's page), which is stated there for fields in universe `0`. Here `F` and `E`
lie in an arbitrary universe `u`.

## Proof

The local field `F` is small (`LocalFieldTheory.smallLocalField`) and so is `E`, a
two-dimensional `F`-space. The proof transports everything to the models
`Shrink.{0} F` and `Shrink.{0} E` along the ring equivalences `Shrink.ringEquiv`.

- The valuative relation and local field structure of `Shrink.{0} F` are those of
  `Nyll.ValuedFieldTheory.LocalField.NonarchimedeanLocalField.ShrinkTransport`.
- The algebra structure is transported, and the transported topology of `Shrink.{0} E` is
  its module topology by `IsModuleTopology.isoₛₗ`.
- The involution, the generator and a basis `1, δ` are transported, giving
  `IsQuadraticInvolution` on the small model.
- The norm of the small model corresponds to `N_{E/F}` (`Algebra.norm_eq_of_equiv_equiv`).

`weilIndex_mul_norm` applies to the small model. The two Weil indices on each side are
compared through the topological additive equivalence `Shrink.{0} E ≃ₜ+ E` by
`weilIndex_comp_addEquiv`, after checking that the transported functions are characters of
second degree (`isCharacterOfSecondDegree_mul_norm`). Finally the norm-residue sign
`LocalClassField.normSign` of the small model at the transported `t` is `1` exactly when
`t` is a norm from `E`.
