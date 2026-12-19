import Langlands.TraceFormula.TwistedDiscrete.SelectionCharacterShift

/-! # Twist stability of the selection when `θ(ν) = ν + dω`

The twisted unitary `U` of the twisted comparison carries selected subrepresentations to selected
subrepresentations also when the character `ω` (written `χ`) is not trivial on the archimedean
group; the condition on `ν` is then the source's `θ(ν) = ν + dω`.
-/

noncomputable section

set_option autoImplicit false

open Langlands.Analysis Langlands.Archimedean
open scoped Manifold ContDiff TensorProduct

namespace Langlands.TraceFormula.TwistedDiscrete

universe uG uH uA uM uL

section TwistShift

attribute [local instance 100] LieRing.ofAssociativeRing

variable {G : Type uG} [Group G]
  {A : Type uA} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  {HM : Type uM} [TopologicalSpace HM] (I : ModelWithCorners ℝ A HM) [I.Boundaryless]
  {L : Type uL} [Group L] [TopologicalSpace L] [ChartedSpace HM L] [LieGroup I ∞ L]
  [LieGroup I (minSmoothness ℝ 3) L]
  {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The central element `(X ↦ X + dχ(X))(φ z)` attached to a central `z`, for an algebra
endomorphism `φ` preserving the centre. -/
def shiftedCentral {χ : G →* Circle} {ι : L →* G}
    (hχ : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun y => (χ (ι y) : ℂ)))
    (φ : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L) →ₐ[ℂ]
      UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L))
    (hφc : ∀ z ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)),
      φ z ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)))
    (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L))) :
    Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)) :=
  centerShift (twistDifferential I χ ι) (twistDifferential_lie I hχ) ⟨φ z, hφc z z.2⟩

theorem coe_shiftedCentral {χ : G →* Circle} {ι : L →* G}
    (hχ : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun y => (χ (ι y) : ℂ)))
    (φ : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L) →ₐ[ℂ]
      UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L))
    (hφc : ∀ z ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)),
      φ z ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)))
    (z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L))) :
    (shiftedCentral I hχ φ hφc z : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)) =
      characterShift (twistDifferential I χ ι) (twistDifferential_lie I hχ) (φ z) :=
  rfl

/-- **Twist stability of the selection for `θ(ν) = ν + dω`** (Mœglin–Waldspurger X.5.1,
p. 1205; the character `ω` of the source is written `χ` here). Let `U` be a twisted unitary with
`ρ(θ g) U = χ(g) U ρ(g)`, where `θ` preserves `K` and `GV`, `χ` is trivial on `K`,
`y ↦ χ(ι y)` is smooth and `c(θ g) = χ(g) c(g)` on `GV`. Let `θL` be a diffeomorphic automorphism
of `L` lifting `θ`, `φ` the algebra endomorphism of the enveloping algebra induced by `dθL⁻¹`,
preserving the centre, and suppose `ν((X ↦ X + dχ(X))(φ z)) = ν(z)` for central `z`. Then the
twist `U V` of a selected irreducible `V` is selected. -/
theorem IsSelectedIrreducible.map_twist_of_contMDiff {ρ : Representation ℂ G H}
    {hρ : ∀ g x, ‖ρ g x‖ = ‖x‖} {ι : L →* G}
    {ν : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)) →ₐ[ℂ] ℂ}
    {K GV : Subgroup G} {c : G → ℂ} {θ : G ≃* G} {χ : G →* Circle} {U : H ≃ₗᵢ[ℂ] H}
    (hU : TwistCovariant ρ θ χ U) (hθK : ∀ g, θ g ∈ K ↔ g ∈ K)
    (hθGV : ∀ g, θ g ∈ GV ↔ g ∈ GV) (hχK : ∀ k ∈ K, χ k = 1)
    (hc : ∀ g ∈ GV, c (θ g) = χ g * c g) (θL : L ≃* L) (hθL : ContMDiff I I ∞ θL)
    (hθL' : ContMDiff I I ∞ θL.symm) (hι : ∀ g, ι (θL g) = θ (ι g))
    (hχ : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun y => (χ (ι y) : ℂ)))
    (φ : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L) →ₐ[ℂ]
      UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L))
    (hφ : ∀ (a : ℂ) (X : GroupLieAlgebra I L),
      φ (UniversalEnvelopingAlgebra.ι ℂ (a ⊗ₜ[ℝ] X)) =
        UniversalEnvelopingAlgebra.ι ℂ (a ⊗ₜ[ℝ] inverseDifferential I θL X))
    (hφc : ∀ z ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)),
      φ z ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)))
    (hν : ∀ z, ν (shiftedCentral I hχ φ hφc z) = ν z)
    {V : Submodule ℂ H} (h : IsSelectedIrreducible I ρ hρ ι ν K GV c V) :
    IsSelectedIrreducible I ρ hρ ι ν K GV c (twistImage U V) := by
  obtain ⟨hVirr, ⟨v, hvV, hv0, hvK, hvs⟩, hinf, hsph⟩ := h
  have hsK : ∀ x, θ.symm x ∈ K ↔ x ∈ K := fun x => by rw [← hθK, MulEquiv.apply_symm_apply]
  have hsGV : ∀ x, θ.symm x ∈ GV ↔ x ∈ GV := fun x => by
    rw [← hθGV, MulEquiv.apply_symm_apply]
  have key : ∀ g x, ρ g (U x) = (χ (θ.symm g) : ℂ) • U (ρ (θ.symm g) x) := fun g x => by
    rw [← hU (θ.symm g) x, MulEquiv.apply_symm_apply]
  have hfixK : ∀ x, (∀ k ∈ K, ρ k (U x) = U x) → ∀ k ∈ K, ρ k x = x := by
    intro x hx k hk
    have h1 := hU k x
    rw [hx (θ k) ((hθK k).2 hk), hχK k hk, Circle.coe_one, one_smul] at h1
    exact (U.injective h1).symm
  let Uc : H →L[ℂ] H := U.toContinuousLinearEquiv.toContinuousLinearMap
  let Uc' : H →L[ℂ] H := U.symm.toContinuousLinearEquiv.toContinuousLinearMap
  -- `U` intertwines the archimedean action of `ρ ⊗ χ` with that of `ρ` composed with `θL`.
  have hUπ : ∀ g x, Uc (archimedeanAction (characterTwist ρ χ) (norm_characterTwist hρ χ) ι g x) =
      archimedeanAction ρ hρ ι (θL g) (Uc x) := fun g x => by
    change U ((χ (ι g) : ℂ) • ρ (ι g) x) = ρ (ι (θL g)) (U x)
    rw [hι, hU, LinearIsometryEquiv.map_smul]
  have hUπ' : ∀ g y, Uc' (archimedeanAction ρ hρ ι g y) =
      archimedeanAction (characterTwist ρ χ) (norm_characterTwist hρ χ) ι (θL.symm g) (Uc' y) :=
    fun g y => by
    have h1 := hUπ (θL.symm g) (Uc' y)
    rw [MulEquiv.apply_symm_apply] at h1
    change U.symm (archimedeanAction ρ hρ ι g y) =
      archimedeanAction (characterTwist ρ χ) (norm_characterTwist hρ χ) ι (θL.symm g) (U.symm y)
    change U (archimedeanAction (characterTwist ρ χ) (norm_characterTwist hρ χ) ι (θL.symm g)
      (U.symm y)) = archimedeanAction ρ hρ ι g (U (U.symm y)) at h1
    rw [LinearIsometryEquiv.apply_symm_apply] at h1
    rw [← h1, LinearIsometryEquiv.symm_apply_apply]
  have hθL'' : ContMDiff I I ∞ θL.symm.symm := by rw [MulEquiv.symm_symm]; exact hθL
  have hvs' := (isSmoothVector_characterTwist_iff I hρ hχ v).2 hvs
  refine ⟨hU.irreducible_twistImage hVirr, ⟨U v, Submodule.mem_map_of_mem hvV,
    fun h0 => hv0 (by simpa using congrArg U.symm h0), fun k hk => ?_,
    isSmoothVector_of_twistedIntertwining I _ _ θL hθL' Uc hUπ hvs'⟩, ?_, ?_⟩
  · rw [key, hvK _ ((hsK k).2 hk), hχK _ ((hsK k).2 hk), Circle.coe_one, one_smul]
  · intro z w hw
    obtain ⟨x, hx, hxw⟩ := hw
    have hxs' : Archimedean.IsSmoothVector I
        (archimedeanAction (characterTwist ρ χ) (norm_characterTwist hρ χ) ι) (Uc' w) :=
      isSmoothVector_of_twistedIntertwining I _ _ θL.symm hθL'' Uc' hUπ' w.2
    have hxs : Archimedean.IsSmoothVector I (archimedeanAction ρ hρ ι) (Uc' w) :=
      (isSmoothVector_characterTwist_iff I hρ hχ _).1 hxs'
    have hxe : Uc' w = x := by
      change U.symm w = x
      rw [← hxw]
      exact U.symm_apply_apply x
    have hw' : twistedSmoothMap I _ _ θL hθL' Uc hUπ ⟨Uc' w, hxs'⟩ = w :=
      Subtype.ext (U.apply_symm_apply (w : H))
    conv_lhs => rw [← hw']
    rw [envelopingAction_twistedSmoothMap I _ _ θL hθL' Uc hUπ φ hφ, coe_twistedSmoothMap,
      envelopingAction_characterTwist I hρ hχ _ _ hxs hxs']
    have hz := hinf (shiftedCentral I hχ φ hφc z) ⟨Uc' w, hxs⟩
      (by show Uc' (w : H) ∈ V; rw [hxe]; exact hx)
    rw [coe_shiftedCentral] at hz
    change Uc ((SmoothVectorManifold.envelopingAction I (archimedeanAction ρ hρ ι)
      (characterShift (twistDifferential I χ ι) (twistDifferential_lie I hχ) (φ z))
        ⟨Uc' w, hxs⟩ : H)) = _
    rw [hz, hν z, map_smul]
    change ν z • U (U.symm w) = ν z • (w : H)
    rw [U.apply_symm_apply]
  · intro g hg s hs y hy hyK
    obtain ⟨x, hx, rfl⟩ := hy
    have hxK := hfixK x hyK
    have hs' := hs.map θ.symm hsK
    have hgs : θ.symm g ∈ GV := (hsGV g).2 hg
    have hsum := hsph (θ.symm g) hgs _ hs' x hx hxK
    rw [Finset.sum_map] at hsum
    have hχs : ∀ y ∈ s, (χ (θ.symm y) : ℂ) = χ (θ.symm g) := by
      intro y hy
      obtain ⟨k₁, hk₁, k₂, hk₂, rfl⟩ := hs.1 y hy
      simp only [map_mul, hχK _ ((hsK k₁).2 hk₁), hχK _ ((hsK k₂).2 hk₂), one_mul, mul_one]
    have hcg : c g = χ (θ.symm g) * c (θ.symm g) := by
      rw [← hc _ hgs, MulEquiv.apply_symm_apply]
    change ∑ y ∈ s, ρ y (U x) = c g • U x
    calc ∑ y ∈ s, ρ y (U x) = ∑ y ∈ s, (χ (θ.symm g) : ℂ) • U (ρ (θ.symm y) x) :=
          Finset.sum_congr rfl fun y hy => by rw [key, hχs y hy]
      _ = (χ (θ.symm g) : ℂ) • U (∑ y ∈ s, ρ (θ.symm.toEquiv.toEmbedding y) x) := by
          rw [← Finset.smul_sum, map_sum]
          rfl
      _ = c g • U x := by rw [hsum, map_smul, smul_smul, hcg]

/-- **Twist stability of the selected subspace for `θ(ν) = ν + dω`**: under the hypotheses of
`IsSelectedIrreducible.map_twist_of_contMDiff`, the twisted unitary carries the selected
subspace into itself. -/
theorem selectedSubspace_map_twist_le_of_contMDiff [CompleteSpace H] {ρ : Representation ℂ G H}
    {hρ : ∀ g x, ‖ρ g x‖ = ‖x‖} {ι : L →* G}
    {ν : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)) →ₐ[ℂ] ℂ}
    {K GV : Subgroup G} {c : G → ℂ} {θ : G ≃* G} {χ : G →* Circle} {U : H ≃ₗᵢ[ℂ] H}
    (hU : TwistCovariant ρ θ χ U) (hθK : ∀ g, θ g ∈ K ↔ g ∈ K)
    (hθGV : ∀ g, θ g ∈ GV ↔ g ∈ GV) (hχK : ∀ k ∈ K, χ k = 1)
    (hc : ∀ g ∈ GV, c (θ g) = χ g * c g) (θL : L ≃* L) (hθL : ContMDiff I I ∞ θL)
    (hθL' : ContMDiff I I ∞ θL.symm) (hι : ∀ g, ι (θL g) = θ (ι g))
    (hχ : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun y => (χ (ι y) : ℂ)))
    (φ : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L) →ₐ[ℂ]
      UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L))
    (hφ : ∀ (a : ℂ) (X : GroupLieAlgebra I L),
      φ (UniversalEnvelopingAlgebra.ι ℂ (a ⊗ₜ[ℝ] X)) =
        UniversalEnvelopingAlgebra.ι ℂ (a ⊗ₜ[ℝ] inverseDifferential I θL X))
    (hφc : ∀ z ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)),
      φ z ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)))
    (hν : ∀ z, ν (shiftedCentral I hχ φ hφc z) = ν z) :
    (selectedSubspace I ρ hρ ι ν K GV c).map U.toLinearEquiv.toLinearMap ≤
      selectedSubspace I ρ hρ ι ν K GV c := by
  rw [selectedSubspace_eq]
  exact map_topologicalClosure_sSup_le U.continuous fun V hV =>
    IsSelectedIrreducible.map_twist_of_contMDiff I hU hθK hθGV hχK hc θL hθL hθL' hι hχ φ hφ
      hφc hν hV

/-- **The twist maps selected isotypic parts to selected isotypic parts for `θ(ν) = ν + dω`**:
under the hypotheses of `IsSelectedIrreducible.map_twist_of_contMDiff`, the twist `U E` of a
selected isotypic part `E` is selected. -/
theorem twistImage_mem_selectedParts_of_contMDiff {ρ : Representation ℂ G H}
    {hρ : ∀ g x, ‖ρ g x‖ = ‖x‖} {ι : L →* G}
    {ν : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)) →ₐ[ℂ] ℂ}
    {K GV : Subgroup G} {c : G → ℂ} {θ : G ≃* G} {χ : G →* Circle} {U : H ≃ₗᵢ[ℂ] H}
    (hU : TwistCovariant ρ θ χ U) (hθK : ∀ g, θ g ∈ K ↔ g ∈ K)
    (hθGV : ∀ g, θ g ∈ GV ↔ g ∈ GV) (hχK : ∀ k ∈ K, χ k = 1)
    (hc : ∀ g ∈ GV, c (θ g) = χ g * c g) (θL : L ≃* L) (hθL : ContMDiff I I ∞ θL)
    (hθL' : ContMDiff I I ∞ θL.symm) (hι : ∀ g, ι (θL g) = θ (ι g))
    (hχ : ContMDiff I 𝓘(ℝ, ℂ) ∞ (fun y => (χ (ι y) : ℂ)))
    (φ : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L) →ₐ[ℂ]
      UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L))
    (hφ : ∀ (a : ℂ) (X : GroupLieAlgebra I L),
      φ (UniversalEnvelopingAlgebra.ι ℂ (a ⊗ₜ[ℝ] X)) =
        UniversalEnvelopingAlgebra.ι ℂ (a ⊗ₜ[ℝ] inverseDifferential I θL X))
    (hφc : ∀ z ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)),
      φ z ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)))
    (hν : ∀ z, ν (shiftedCentral I hχ φ hφc z) = ν z)
    {E : isotypicParts ρ hρ} (hE : E ∈ selectedParts I ρ hρ ι ν K GV c) :
    (⟨twistImage U E.1, (hU.mem_isotypicParts_iff hρ E.1).1 E.2⟩ : isotypicParts ρ hρ) ∈
      selectedParts I ρ hρ ι ν K GV c := by
  obtain ⟨V, hV, hVE⟩ := hE
  refine ⟨twistImage U V, IsSelectedIrreducible.map_twist_of_contMDiff I hU hθK hθGV hχK hc θL
    hθL hθL' hι hχ φ hφ hφc hν hV, ?_⟩
  change isotypicPart ρ hρ (twistImage U V) = twistImage U E.1
  rw [← hU.twistImage_isotypicPart hρ V, hVE]

end TwistShift

end Langlands.TraceFormula.TwistedDiscrete
