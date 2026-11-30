# The local actions on the canonical `L²([G])`

Module `Langlands.TraceFormula.L2Factorization.AdelicSetting`.

For a number field `F` and a connected reductive `G` over `F`:

* `commute_ofPlace_ofInfinite`: a point inserted at a finite place commutes with an inserted
  archimedean point (from the Library's `RestrictedTensor.commute_infinite_of_projection_one`
  and `RestrictedTensor.infinite_of_finitePlace`).
* `Rb`: the right regular representation of `G(𝔸_F)` on the canonical `L²([G])` as bounded
  operators (`canonicalL2BoundedRightAction`); `αinf` and `αq q`: its restrictions to `G(F_∞)`
  and to `G(F_q)` at a finite place `q`.
* `inner_Rb`, `norm_Rb`: the action preserves inner products and norms;
  `continuous_Rb`, `continuous_αinf`, `continuous_αq`: the orbit maps are continuous (Library
  `continuous_canonicalL2RightAction_orbit`).
* `commute_αq_αinf`, `commute_αq_αq`: the local actions at different places commute (the
  latter from the Library's `ofPlace_commute`).
* `canonicalIntegratedAction_apply`: `R(f) x = ∫ f(g) • Rb g x d(haar)`.
