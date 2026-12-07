# Transfer of an irreducible unitary subrepresentation along an intertwiner

Let `G` be a group and let `α` and `β` be actions of `G` by bounded operators on complex Hilbert
spaces `V` and `V'` that preserve inner products. Let `W` be a closed subspace of `V` that is
invariant under `α` and has no closed `α`-invariant subspaces other than `⊥` and `W`. Write
`α_W = restrictAction α W hW` for the action on `W`.

The module shows that an irreducible `W` reaches `V'` isometrically as soon as some intertwiner
`V → V'` does not vanish on it, and that trace-class integrated operators move along the
resulting unitary equivalence. This is Schur's lemma in the form used for multiplicities of
irreducible unitary representations: for an intertwiner `B` out of an irreducible unitary
representation, `B† B` commutes with the action, so it is a scalar `c ≥ 0`, and `c^{-1/2} B` is
isometric when `B ≠ 0`.

## Definitions and results

* `exists_linearIsometry_intertwining`: let `A : V → V'` be a bounded operator with
  `A ∘ α(g) = β(g) ∘ A` for all `g`, and suppose `A w ≠ 0` for some `w ∈ W`. Then there is a
  linear isometry `U : W → V'` with `U ∘ α_W(g) = β(g) ∘ U` for all `g`.
* `exists_linearIsometry_intertwining_of_inner_ne_zero`: let `E : V' → V` be a bounded operator
  with `E ∘ β(g) = α(g) ∘ E`, and suppose `⟪E φ, w⟫ ≠ 0` for some `φ ∈ V'` and `w ∈ W`. Then the
  same conclusion holds. The adjoint `E†` intertwines `α` with `β` (the Library's
  `Archimedean.adjoint_mem_boundedIntertwiners`), and `⟪φ, E† w⟫ = ⟪E φ, w⟫ ≠ 0`, so
  `E† w ≠ 0` and the previous result applies to `A = E†`.

For the remaining results `U : W → V'` is a linear isometry with `U ∘ α_W(g) = β(g) ∘ U`.

* `isClosed_range_linearIsometry`: the range of `U` is closed, since `W` is complete and `U` is
  an isometry.
* `range_linearIsometry_invariant`: the range of `U` is `β`-invariant, since
  `β(g) (U x) = U (α_W(g) x)`.
* `range_linearIsometry_irreducible`: every closed `β`-invariant subspace `T` of the range of `U`
  is `⊥` or the whole range. Indeed the image in `V` of `U⁻¹(T) ⊆ W` is a closed `α`-invariant
  subspace of `W`. It is closed because `U` is continuous and `W` is closed in `V`. By the
  irreducibility of `W` it is `⊥` or `W`, and then `T` is `⊥` or the whole range.
* `range_linearIsometry_ne_bot`: if `W ≠ ⊥`, the range of `U` is not `⊥`, since `U` is
  injective.
* `linearIsometryRangeEquiv U`: `U` as a linear isometric equivalence from `W` onto its range.
  `coe_linearIsometryRangeEquiv_apply`: its value at `x` is `U x`.
* `exists_integral_traceClass_of_linearIsometryEquiv`: let `μ` be a measure on a measurable space
  `G`, `e : X₁ → X₂` a linear isometric equivalence of Hilbert spaces (in one universe), and
  `a(g)`, `b(g)` bounded operators on `X₁`, `X₂` with `e ∘ a(g) = b(g) ∘ e` for all `g`. Let
  `f : G → ℂ` and `c ∈ ℂ`. Suppose some trace-class `T` on `X₂` has `operatorTrace T = c` and,
  for every `y`, the function `g ↦ f(g) b(g) y` is integrable with integral `T y`. Then some
  trace-class operator on `X₁` has trace `c` and, for every `x`, the function
  `g ↦ f(g) a(g) x` is integrable with integral equal to the operator applied to `x`.

## Proof of `exists_linearIsometry_intertwining`

Let `B = A|_W : W → V'`. It intertwines `α_W` with `β`, and `α_W` preserves inner products
(`restrictAction_inner`). By `Archimedean.adjoint_mem_boundedIntertwiners`, `B†` intertwines `β`
with `α_W`, so `Z = B† B` is a bounded operator on `W` commuting with `α_W`. Put
`w₀ = w / ‖w‖`, a unit vector of `W`. Schur's lemma in the Library
(`boundedIntertwiners_self_eq_smul`, which uses the irreducibility of `W`) gives `Z = c · id`
for some `c ∈ ℂ`. Hence `⟪B x, B y⟫ = ⟪x, Z y⟫ = c ⟪x, y⟫` for all `x, y ∈ W`. Taking norms with
`x = y` gives `‖B x‖² = |c| ‖x‖²`. At `x = w₀` this reads `r² = |c|` with `r = ‖B w₀‖`, so
`‖B x‖ = r ‖x‖` for all `x`. Moreover `B w₀ = ‖w‖⁻¹ A w ≠ 0`, so `r > 0`. Then `U = r⁻¹ B` is a
linear isometry, and it intertwines `α_W` with `β` because `B` does.

## Proof of `exists_integral_traceClass_of_linearIsometryEquiv`

Take `e⁻¹ ∘ T ∘ e`. The Library's `operatorTrace_conj` shows that it is trace class with the
same trace as `T`. For `x ∈ X₁`, `f(g) a(g) x = e⁻¹ (f(g) b(g) (e x))`. This is integrable as
the image of an integrable function under the bounded operator `e⁻¹`. A bounded operator
commutes with the Bochner integral, so its integral is `e⁻¹ (T (e x))`.
