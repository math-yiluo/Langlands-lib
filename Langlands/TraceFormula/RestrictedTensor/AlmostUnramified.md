# Almost all local factors have a fixed line

Let `F` be a number field and `G` an affine group scheme over `F` of locally finite type. Let
`π` be an action of `G(𝔸_F)` by isometries on a complex Hilbert space `E`, with continuous
orbit maps. Let `U = (U_v)` be a family of compact open subgroups `U_v ⊆ G(F_v)` at the finite
places that is uniformly integral (`IsUniformlyIntegral`) and such that every adelic point lies
in `U_v` at almost all places. For a finite set `Σ` of finite places, `E_Σ`
(`tailProjection U π Σ`) is the orthogonal projection onto the vectors fixed by the compact
tail `{g | g_v ∈ U_v for v ∉ Σ, g_∞ = 1, g_p = 1 for p ∈ Σ}` (`compactTail`), and `P_q`
(`placeProjection U π q`) is the projection onto the vectors fixed by `U_q` placed at `q`.

## Auxiliary statements

The first statement concerns arbitrary complex inner product spaces. `isCompact_box` assumes
that `G` is affine, that the `U_v` are compact and that the family is uniformly integral.
`exists_tailProjection_ne_zero` assumes moreover that `G` is locally of finite type and that
`π` acts by isometries with continuous orbit maps.

* `isSymmetric_comp_of_commute`: the composition of two commuting symmetric operators on an
  inner product space is symmetric.
* `isCompact_box`: for a compact set `C ⊆ G(F_∞)`, compact sets `K_p ⊆ G(F_p)` for `p` in a
  finite set `Σ`, and `U` as above with every `U_v` compact, the set of adelic points `g` with
  `g_∞ ∈ C`, `g_p ∈ K_p` for `p ∈ Σ` and `g_v ∈ U_v` for `v ∉ Σ` is compact. It is a closed
  subset of the image of the compact set `C × ∏_{p ∈ Σ} K_p × compactTail U Σ` under the
  continuous map `(x, k) ↦ (product of the inserted factors of x) · k`: a point `g` of the box
  is the product of the insertion of its own coordinates at `∞` and at `Σ` with an element of
  the compact tail.
* `exists_tailProjection_ne_zero`: if `E ≠ 0`, some `E_Σ` is nonzero. Take `x ≠ 0`; the set
  `N` of adelic points `a` with `‖π(a)x − x‖ < ‖x‖/2` is a neighbourhood of `1`, so it contains
  some compact tail `K_Σ` (`exists_compactTail_subset`). The average `z` of `π(k)x` over `K_Σ`
  for its probability Haar measure (`compactIsometricAverage`) is `K_Σ`-fixed and satisfies
  `‖z − x‖ ≤ ‖x‖/2`, so `z ≠ 0` and `E_Σ z = z`.

## The finiteness theorem

`finite_finrank_fixedVectors_ne_one`. Assume in addition: the groups `G(F_v)` at the finite
places are locally compact and totally disconnected and carry their Borel measurable
structures; all `U_v` are compact; `E ≠ 0`; the
operators `∫ f(g) π(g) dg` of compactly supported continuous functions `f` on `G(𝔸_F)`, for the
Haar measure `Measure.haar`, are compact operators; at every finite place `p`, `ρ_p` is an
irreducible admissible representation of `G(F_p)` whose occurrences in `E` (through the
embedding of `G(F_p)` into `G(𝔸_F)`) separate operators (`OccurrencesSeparate`). Then the set
of finite places `q` with `dim ρ_q^{U_q} ≠ 1` is finite.

For each finite place `p`, `Y_p(y)` denotes the local operator of a Hecke endomorphism `y` of
`ρ_p` (`localOperator`, for the Haar measure of `G(F_p)`), and `localProd` the product of local
operators over a list of places.

Proof.

1. **A nonzero starting operator.** By `exists_tailProjection_ne_zero` fix `S0` with
   `E_{S0} ≠ 0`. At every place `p` choose (`exists_rankOne_of_ne_zero`) a compact open
   subgroup `K_p`, a right `K_p`-invariant functional `ψ_p` and a `K_p`-fixed vector `w_p` with
   `ψ_p(w_p) = 1` (`IsRankOneAt`). Let `e_p` be the Hecke action of the normalized indicator of
   `K_p`; then `Y_p(e_p) = P^{K}_p` is the projection onto the `K_p`-fixed vectors at `p`
   (`localOperator_unit`). The product over `S0` of the rank-one operators
   `Y_p(ψ_p ⊗ w_p)` does not kill `E_{S0}` (`localProd_comp_ne_zero`); since
   `(ψ_p ⊗ w_p) · e_p = ψ_p ⊗ w_p` (`smulRight_mul_heckeAction`), this product factors through
   `L := ∏_{p ∈ S0} Y_p(e_p)`, so `L E_{S0} ≠ 0`. Fix `y` with `L E_{S0} y ≠ 0`.
2. **An archimedean approximate identity.** Let `σ` be the restriction of `π` to `G(F_∞)`. The
   Library theorem `rightHaarHermitianApproximation` gives continuous compactly supported
   functions `f_n ≥ 0` on `G(F_∞)` whose operators `T_n = ∫ f_n(g) σ(g) d(μ_∞⁻¹)(g)` are
   symmetric and converge strongly to the identity; hence `T_n(L E_{S0} y) ≠ 0` for some `n`.
   With `b(g) = Δ(g) f_n(g)` (`Δ` the modular character), the operator
   `X = ∫ b(g) σ(g) dμ_∞(g)` equals `T_n`, because the inverse Haar measure has density `Δ`
   with respect to `μ_∞` (`Langlands.Haar.haarInversionDensity`).
3. **A compact symmetric operator.** Let `w(g) = b(g_∞) · ∏_{p ∈ S0} 1_{K_p}(g_p)/vol(K_p) ·
   1[g_v ∈ U_v for all v ∉ S0]`. It is continuous (the tail condition defines an open and
   closed set, `isClosed_tail`, `isOpen_tail`) and supported in a compact box
   (`isCompact_box`), so its operator `T` is compact. By `exists_tailSplit`, with the Hecke
   operators of the normalized indicators identified with the projections
   `P^{K}_p` (`placeProjection_eq_heckeOperator`), `T = L ∘ X ∘ (κ E_{S0})` for some `κ > 0`.
   The three factors commute pairwise: `L` and `E_{S0}` commute with each other and with `X`
   because `π` of points at finite places commutes with `π` of archimedean points, and local
   operators commute with operators commuting with the action at their place
   (`localProd_commute_of_commute`). Each factor is symmetric (orthogonal projections;
   `X = T_n`), so `T` is symmetric (`isSymmetric_comp_of_commute`), and
   `T y = κ T_n(L E_{S0} y) ≠ 0`.
4. **A finite-dimensional eigenspace.** By `exists_eigenspace`, `T` has an eigenvalue `c ≠ 0`
   whose eigenspace `W` is nonzero and finite-dimensional.
5. **Stability outside `S0`.** Let `q ∉ S0`. Then `W` satisfies `IsRankOneStable` at `q` for
   the subgroups `U`:
   * `P_q` fixes `W` pointwise: `P_q E_{S0} = E_{S0}`
     (`tailProjection_eq_placeProjection_comp`, idempotence of `P_q`), so `P_q T = T`, and
     `v = c⁻¹ T v` for `v ∈ W`; moreover `P_q` is the local operator of the Hecke action of
     the normalized indicator of `U_q` (`localOperator_unit`).
   * For `U_q`-rank-one `φ ⊗ u`, the operator `Y = Y_q(φ ⊗ u)` commutes with `T`, hence maps
     `W` into `W`. Indeed `Y` commutes with `L` (local operators at distinct places,
     `localOperator_comp_localProd`), with `X` (`localOperator_commute`), and with `E_{S0}`:
     writing `E_{S0} = P_q E_{S0 ∪ {q}}` and using `Y P_q = Y = P_q Y` (from
     `(φ ⊗ u) e_{U_q} = φ ⊗ u = e_{U_q} (φ ⊗ u)`) and that `Y` commutes with
     `E_{S0 ∪ {q}}` (the tail of `S0 ∪ {q}` has trivial component at `q`).
6. **Counting.** By `finite_of_finiteDimensional`, the set of places `q ∉ S0` with
   `dim ρ_q^{U_q} ≥ 2` is finite. At a place `q ∉ S0` the dimension is not `0`: otherwise the
   Hecke action of the normalized indicator of `U_q`, whose image lies in `ρ_q^{U_q}`
   (`Hecke.heckeAction_normalizedIndicator_mem`), vanishes, so `P_q = 0` and
   `E_{S0} = P_q E_{S0 ∪ {q}} = 0`. Hence every place with `dim ρ_q^{U_q} ≠ 1` lies in `S0` or
   in that finite set.
