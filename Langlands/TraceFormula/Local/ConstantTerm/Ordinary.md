# The constant term in the untwisted case

When `G̃ = G` and `M̃ = M`, with `G` acting on itself by left and right multiplication, the
normalized constant term of Mœglin–Waldspurger §I.3.1 is the ordinary one,

$$
 f_{M,\omega}(m)=\delta_P(m)^{1/2}\int_{U\times K}\omega(k)\,f(k^{-1}\,m\,u\,k)\,du\,dk .
$$

`IwasawaChart.ordinaryChart I` is the twisted Levi chart of this case, built from an Iwasawa chart
`I` alone: the twisted spaces are `TwistedSpace.ordinary G` and `TwistedSpace.ordinary M`
(`TwistedSpace.ofAut` of the identity, topological by `TwistedSpace.ordinary_isTopological`) and
`j = i`. The remaining fields of `LeviChart` follow from those of `IwasawaChart`:

- `left` and `right` are `i(m y) = i(m) i(y)` and `i(y m) = i(y) i(m)`;
- `product` is the closed embedding `levi` of `M × U` into `G`;
- `stable`: in the ordinary space the twisted adjoint automorphism of a point `δ` is conjugation,
  `ad(δ)(g) = δ g δ⁻¹`, because `δ g = (δ g δ⁻¹) δ`; so `ad(i(y))` preserves `U` in both
  directions by the field `normal` applied to `y` and to `y⁻¹`.

Every statement of the modules `Basic` and `Parabolic` is quantified over all twisted Levi charts,
so it applies to `ordinaryChart I`; in particular `LeviChart.constantTerm` of `ordinaryChart I`
is the displayed formula, `B.conj k x = k⁻¹ x k` being ordinary conjugation, and
`LeviChart.modulus` is `δ_P(m)`, the factor by which `u ↦ i(m) u i(m)⁻¹` multiplies Haar measures on
`U`. The module contains the chart and no statement.
