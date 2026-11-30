# Unramified lines and Hecke characters of an irreducible summand of `L²([G])`

Module `Langlands.TraceFormula.L2Factorization.HeckeClauses`.

Let `P` be an irreducible summand of the canonical `L²([G])`, `p` a finite place, `ρ` an
irreducible admissible representation of `G(F_p)` with a nonzero equivariant `j : V → P`, `ν` a
Haar measure on `G(F_p)` and `K` a compact open subgroup.

* `summand_integral_eq_smul`: if a Schwartz–Bruhat function acts on the `K`-fixed vectors of `ρ`
  by a scalar `c`, it acts by `c` on every `K`-fixed vector of `P` (`integral_eq_smul_of_fixed`
  for the restricted action on `P`).
* `finrank_fixedVectors_eq_one`: if the Hecke corner of `K` is commutative and `P` has a nonzero
  `K`-fixed vector, the `K`-fixed vectors of `ρ` form a line. They are nonzero by
  `fixedVectors_ne_bot_of_fixed`, and the Library's
  `Hecke.finrank_fixedVectors_eq_one_of_corner_comm` applies.
* `Rloc`: the representation `R ∘ ofPlace` of `G(F_p)` on `L²([G])`.

When the `K`-fixed vectors of `ρ` form a line (`hL`), with `χ = cornerCharacter`:

* `integratedAction_eq_cornerCharacter_smul`: the corner element `h`, as a Schwartz–Bruhat
  function, acts on the line by `χ h`.
* `cornerAction_smoothPart_eq`: `h` acts by `χ h` on the `K`-fixed smooth vectors of `Rloc` lying
  in `P` (`summand_integral_eq_smul`).
* `exists_fixed_image`: `P` contains a nonzero `K`-fixed vector `j v` with `v` in the line.
* `norm_cornerCharacter_le`: `‖χ h‖ ≤ ∫ ‖h‖ dν`, from `χ h • x = ∫ h(y) R_p(y) x dν(y)` at such
  a vector `x` and `‖R_p(y) x‖ = ‖x‖`.
* `cornerCharacter_star`: `χ (star h) = conj (χ h)` for `(star h)(y) = conj (h y⁻¹)`. With `x` as
  above, `⟪x, R_p(y⁻¹) x⟫ = ⟪R_p(y) x, x⟫ = conj ⟪x, R_p(y) x⟫` (the Library's
  `RestrictedTensor.inner_act_left` for the norm-preserving `R_p`), and `ν` is inversion invariant
  (`placeHaar_isMulRightInvariant` and the Library's
  `Langlands.Global.ConstantTermAverage.isInvInvariant_of_isMulRightInvariant`), so
  `⟪x, (star h) x⟫ = conj ⟪x, h x⟫`; dividing by `‖x‖²` gives the claim.
