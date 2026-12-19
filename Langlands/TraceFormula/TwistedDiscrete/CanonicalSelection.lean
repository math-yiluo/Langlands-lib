import Langlands.TraceFormula.TwistedDiscrete.Selection
import Langlands.TraceFormula.CanonicalTwistedIsotypicTrace
import Langlands.Global.InfiniteAdelicGroupManifold
import Langlands.Global.AdelicGroupDiscreteSpectrumReduction

/-! # The selection by infinitesimal and spherical characters on the canonical `L²`

Specialization of `Langlands.TraceFormula.TwistedDiscrete.Selection` to the right regular
representation on `L²` of the canonical automorphic quotient, with the archimedean points
`G(F_∞)` as Lie group, and the two kinds of twists checked against it: twists commuting with
the representation (the ordinary comparison, `θ = id`) and the inner twists `ρ(γ)` for `γ`
commuting with `G(F_∞)` and with the points outside `V`.
-/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.Analysis Langlands.Archimedean
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open scoped Manifold ContDiff TensorProduct

namespace Langlands.TraceFormula.TwistedDiscrete

universe uG uH uA uM uL

section General

variable {G : Type uG} [Group G]
  {A : Type uA} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  {HM : Type uM} [TopologicalSpace HM] {I : ModelWithCorners ℝ A HM} [I.Boundaryless]
  {L : Type uL} [Group L] [TopologicalSpace L] [ChartedSpace HM L] [LieGroup I ∞ L]
  [LieGroup I (minSmoothness ℝ 3) L]
  {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

omit [CompleteSpace A] [I.Boundaryless] [TopologicalSpace L] [LieGroup I ∞ L]
  [LieGroup I (minSmoothness ℝ 3) L] in
/-- A twist for `θ = id` with trivial character is a unitary operator commuting with `ρ`. -/
theorem twistCovariant_refl_iff {ρ : Representation ℂ G H} {U : H ≃ₗᵢ[ℂ] H} :
    TwistCovariant ρ (MulEquiv.refl G) 1 U ↔ ∀ g x, ρ g (U x) = U (ρ g x) := by
  simp only [TwistCovariant, MulEquiv.refl_apply, MonoidHom.one_apply, Circle.coe_one, one_smul]

/-- **The ordinary specialization of the twist theorem.** For `θ = id`, trivial character,
`θL = id` and `φ = id`, every hypothesis of `twistImage_mem_selectedParts` holds; so a unitary
operator commuting with `ρ` maps selected isotypic parts to selected isotypic parts. -/
theorem twistImage_mem_selectedParts_of_commute {ρ : Representation ℂ G H}
    {hρ : ∀ g x, ‖ρ g x‖ = ‖x‖} {ι : L →* G}
    {ν : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)) →ₐ[ℂ] ℂ}
    {K GV : Subgroup G} {c : G → ℂ} {U : H ≃ₗᵢ[ℂ] H} (hU : ∀ g x, ρ g (U x) = U (ρ g x))
    {E : isotypicParts ρ hρ} (hE : E ∈ selectedParts I ρ hρ ι ν K GV c) :
    (⟨twistImage U E.1, ((twistCovariant_refl_iff.2 hU).mem_isotypicParts_iff hρ E.1).1 E.2⟩ :
      isotypicParts ρ hρ) ∈ selectedParts I ρ hρ ι ν K GV c := by
  refine twistImage_mem_selectedParts (twistCovariant_refl_iff.2 hU) (fun _ => Iff.rfl)
    (fun _ => Iff.rfl) (fun _ _ => rfl) (fun g _ => ?_) (MulEquiv.refl L) ?_ ?_ (fun _ => rfl)
    (fun _ => rfl) (AlgHom.id ℂ _) (fun a X => ?_) (fun z hz => hz) (fun _ _ => rfl) hE
  · simp only [MulEquiv.refl_apply, MonoidHom.one_apply, Circle.coe_one, one_mul]
  · rw [MulEquiv.coe_refl]
    exact contMDiff_id
  · rw [MulEquiv.refl_symm, MulEquiv.coe_refl]
    exact contMDiff_id
  · rw [inverseDifferential_refl]
    rfl

omit [CompleteSpace A] [I.Boundaryless] [TopologicalSpace L] [LieGroup I ∞ L]
  [LieGroup I (minSmoothness ℝ 3) L] in
/-- The identity is a twist for `θ = id`, and it fixes every isotypic part. -/
theorem twistImage_refl (P : Submodule ℂ H) :
    twistImage (LinearIsometryEquiv.refl ℂ H) P = P :=
  Submodule.map_id P

/-- The unitary operator `ρ(γ)` of a norm-preserving representation. -/
def representationIsometry (ρ : Representation ℂ G H) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) (γ : G) :
    H ≃ₗᵢ[ℂ] H where
  toFun := ρ γ
  invFun := ρ γ⁻¹
  map_add' := map_add (ρ γ)
  map_smul' := map_smul (ρ γ)
  left_inv x := by
    change (ρ γ⁻¹ * ρ γ) x = x
    rw [← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]
  right_inv x := by
    change (ρ γ * ρ γ⁻¹) x = x
    rw [← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]
  norm_map' := hρ γ

omit [TopologicalSpace L] in
@[simp]
theorem representationIsometry_apply (ρ : Representation ℂ G H) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (γ : G) (x : H) : representationIsometry ρ hρ γ x = ρ γ x :=
  rfl

omit [TopologicalSpace L] in
/-- **Inner twists.** `ρ(γ)` is a twist for the inner automorphism `g ↦ γ g γ⁻¹` with trivial
character. -/
theorem twistCovariant_representationIsometry (ρ : Representation ℂ G H)
    (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) (γ : G) :
    TwistCovariant ρ (MulAut.conj γ) 1 (representationIsometry ρ hρ γ) := by
  intro g x
  simp only [MulAut.conj_apply, representationIsometry_apply, MonoidHom.one_apply,
    Circle.coe_one, one_smul]
  change (ρ (γ * g * γ⁻¹) * ρ γ) x = (ρ γ * ρ g) x
  rw [← map_mul, ← map_mul, inv_mul_cancel_right]

omit [TopologicalSpace L] in
/-- An inner twist fixes every isotypic part. -/
theorem twistImage_representationIsometry (ρ : Representation ℂ G H)
    (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖) (γ : G) (E : isotypicParts ρ hρ) :
    twistImage (representationIsometry ρ hρ γ) E.1 = E.1 := by
  obtain ⟨V, -, hV⟩ := E.2
  have hinv := isotypicPart_invariant hρ V
  rw [← hV]
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    exact hinv γ x hx
  · intro x hx
    refine ⟨ρ γ⁻¹ x, hinv γ⁻¹ x hx, ?_⟩
    change (ρ γ * ρ γ⁻¹) x = x
    rw [← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

/-- **A nonidentity twist satisfying the hypotheses of the twist theorem.** Let `γ` commute
with `ι(L)` and with `GV ≥ K`. Then for `θ = Ad γ`, trivial character, `θL = id` and `φ = id`
every hypothesis of `twistImage_mem_selectedParts` holds, so `ρ(γ)` maps selected isotypic
parts to selected isotypic parts. -/
theorem twistImage_representationIsometry_mem_selectedParts {ρ : Representation ℂ G H}
    {hρ : ∀ g x, ‖ρ g x‖ = ‖x‖} {ι : L →* G}
    {ν : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)) →ₐ[ℂ] ℂ}
    {K GV : Subgroup G} {c : G → ℂ} (hKGV : K ≤ GV) (γ : G)
    (hγGV : ∀ g ∈ GV, Commute γ g) (hγι : ∀ y, Commute γ (ι y))
    {E : isotypicParts ρ hρ} (hE : E ∈ selectedParts I ρ hρ ι ν K GV c) :
    (⟨twistImage (representationIsometry ρ hρ γ) E.1,
        ((twistCovariant_representationIsometry ρ hρ γ).mem_isotypicParts_iff hρ E.1).1 E.2⟩ :
      isotypicParts ρ hρ) ∈ selectedParts I ρ hρ ι ν K GV c := by
  have hconj : ∀ g ∈ GV, MulAut.conj γ g = g := fun g hg => by
    rw [MulAut.conj_apply, (hγGV g hg).eq, mul_inv_cancel_right]
  have hconjS : ∀ S : Subgroup G, S ≤ GV → ∀ g, MulAut.conj γ g ∈ S ↔ g ∈ S := by
    intro S hS g
    constructor
    · intro h
      have hc := (hγGV _ (hS h)).eq
      rw [MulAut.conj_apply, inv_mul_cancel_right] at hc
      have hg : γ * g * γ⁻¹ = g := mul_left_cancel hc
      rw [MulAut.conj_apply, hg] at h
      exact h
    · intro h
      rw [hconj g (hS h)]
      exact h
  refine twistImage_mem_selectedParts (twistCovariant_representationIsometry ρ hρ γ)
    (hconjS K hKGV) (hconjS GV le_rfl) (fun _ _ => rfl) (fun g hg => ?_) (MulEquiv.refl L) ?_ ?_
    (fun y => ?_) (fun _ => rfl) (AlgHom.id ℂ _) (fun a X => ?_) (fun z hz => hz)
    (fun _ _ => rfl) hE
  · rw [hconj g hg, MonoidHom.one_apply, Circle.coe_one, one_mul]
  · rw [MulEquiv.coe_refl]
    exact contMDiff_id
  · rw [MulEquiv.refl_symm, MulEquiv.coe_refl]
    exact contMDiff_id
  · rw [MulEquiv.refl_apply, MulAut.conj_apply, (hγι y).eq, mul_inv_cancel_right]
  · rw [inverseDifferential_refl]
    rfl

end General

section Canonical

open scoped CategoryTheory.MonObj

variable (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G) {d : ℕ}
  (hsmooth : SmoothOfRelativeDimension d G.X.hom)

/-- Characters `ν` of the centre of the complexified enveloping algebra of the Lie algebra of
`G(F_∞)` = `InfiniteAdelicGroupPoints F G`, for its Lie group structure
`InfiniteAdelicGroupPoints.smoothLieGroup`. -/
abbrev CanonicalInfinitesimalCharacter : Type :=
  letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  letI := InfiniteAdelicGroupPoints.smoothChartedSpace F G hsmooth
  letI := InfiniteAdelicGroupPoints.smoothLieGroup F G hsmooth
  letI : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra
    𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) (InfiniteAdelicGroupPoints F G))) →ₐ[ℂ] ℂ

/-- **The selected isotypic parts of the canonical `L²`**: `selectedParts` for the right regular
representation on `L²` of the canonical automorphic quotient, the archimedean points
`G(F_∞)` with their Lie group structure, and their inclusion `ofInfinite` into `G(𝔸)`. -/
def canonicalSelectedParts (ν : CanonicalInfinitesimalCharacter F G hsmooth)
    (K GV : Subgroup (AdelicGroupPoints F G)) (c : AdelicGroupPoints F G → ℂ) :
    Set (isotypicParts (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG)
      (norm_canonicalL2RightAction hG)) :=
  letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  letI := InfiniteAdelicGroupPoints.smoothChartedSpace F G hsmooth
  letI := InfiniteAdelicGroupPoints.smoothLieGroup F G hsmooth
  letI : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  selectedParts 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d)
    (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG)
    (norm_canonicalL2RightAction hG) (ofInfinite F G).toMonoidHom ν K GV c

/-- **The selected closed subspace of the canonical `L²`**: the closure of the sum of the
selected isotypic parts. -/
def canonicalSelectedSubspace (ν : CanonicalInfinitesimalCharacter F G hsmooth)
    (K GV : Subgroup (AdelicGroupPoints F G)) (c : AdelicGroupPoints F G → ℂ) :
    Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G)) :=
  (⨆ E : canonicalSelectedParts F G hG hsmooth ν K GV c,
    (E.1 : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G)))).topologicalClosure

/-- The selected subspace of the canonical `L²` lies in its discrete part. -/
theorem canonicalSelectedSubspace_le_discretePart (ν : CanonicalInfinitesimalCharacter F G hsmooth)
    (K GV : Subgroup (AdelicGroupPoints F G)) (c : AdelicGroupPoints F G → ℂ) :
    canonicalSelectedSubspace F G hG hsmooth ν K GV c ≤
      discretePart (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := InfiniteAdelicGroupPoints.smoothChartedSpace F G hsmooth
  let := InfiniteAdelicGroupPoints.smoothLieGroup F G hsmooth
  let : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  exact selectedSubspace_le_discretePart (I := 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d)) (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG)
    (norm_canonicalL2RightAction hG) (ofInfinite F G).toMonoidHom ν K GV c

/-- The selected subspace of the canonical `L²` is invariant under right translations. -/
theorem canonicalSelectedSubspace_invariant (ν : CanonicalInfinitesimalCharacter F G hsmooth)
    (K GV : Subgroup (AdelicGroupPoints F G)) (c : AdelicGroupPoints F G → ℂ) :
    ∀ g, ∀ x ∈ canonicalSelectedSubspace F G hG hsmooth ν K GV c,
      canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG g x ∈ canonicalSelectedSubspace F G hG hsmooth ν K GV c := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := InfiniteAdelicGroupPoints.smoothChartedSpace F G hsmooth
  let := InfiniteAdelicGroupPoints.smoothLieGroup F G hsmooth
  let : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  exact selectedSubspace_invariant (I := 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d)) (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG)
    (norm_canonicalL2RightAction hG) (ofInfinite F G).toMonoidHom ν K GV c

section Twist

variable (θ : AdelicGroupPoints F G ≃ₜ* AdelicGroupPoints F G)
  (hN : ∀ x : AdelicGroupPoints F G, θ x ∈ normOneSubgroup F G ↔ x ∈ normOneSubgroup F G)
  (hC : ∀ x : AdelicGroupPoints F G,
    θ x ∈ canonicalRationalSubgroup F G ↔ x ∈ canonicalRationalSubgroup F G)
  (hR : ∀ x : normOneSubgroup F G,
    subgroupAutomorphism (normOneSubgroup F G) θ hN x ∈ rationalNormOneSubgroup F G ↔
      x ∈ rationalNormOneSubgroup F G)
  (hθν : MeasurePreserving
    (quotientAutomorphism (rationalNormOneSubgroup F G)
      (subgroupAutomorphism (normOneSubgroup F G) θ hN) hR).symm
    (normOneRationalQuotientHaarMeasure F G) (normOneRationalQuotientHaarMeasure F G))

/-- The twist `I_θ φ = φ ∘ θ⁻¹` of the canonical `L²` is covariant for the right regular
representation with trivial character: `R(θ g) I_θ = I_θ R(g)`. -/
theorem twistCovariant_canonicalTwistIsometry :
    TwistCovariant (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG) θ.toMulEquiv 1
      (canonicalTwistIsometry F G hG θ hN hC hR hθν) := by
  intro g x
  rw [MonoidHom.one_apply, Circle.coe_one, one_smul]
  exact (canonicalTwistIsometry_rightAction F G hG θ hN hC hR hθν g x).symm

/-- **Twist stability on the canonical `L²`.** Let `θ` be an automorphism of `G(𝔸)` with the
hypotheses of `canonicalTwistIsometry`, preserving `K` and `GV`, with `c ∘ θ = c` on `GV`; let
`θL` be an automorphism of `G(F_∞)`, smooth with smooth inverse, with
`ofInfinite ∘ θL = θ ∘ ofInfinite`, and `φ` the endomorphism of the enveloping algebra given
by `dθL⁻¹` on generators, preserving the centre and fixing `ν`. Then `I_θ` maps selected
isotypic parts of the canonical `L²` to selected isotypic parts. -/
theorem canonicalTwistIsometry_mem_canonicalSelectedParts :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := InfiniteAdelicGroupPoints.smoothChartedSpace F G hsmooth
    letI := InfiniteAdelicGroupPoints.smoothLieGroup F G hsmooth
    letI : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
    ∀ (ν : CanonicalInfinitesimalCharacter F G hsmooth)
      (K GV : Subgroup (AdelicGroupPoints F G)) (c : AdelicGroupPoints F G → ℂ),
      (∀ g, θ g ∈ K ↔ g ∈ K) → (∀ g, θ g ∈ GV ↔ g ∈ GV) → (∀ g ∈ GV, c (θ g) = c g) →
      ∀ (θL : InfiniteAdelicGroupPoints F G ≃* InfiniteAdelicGroupPoints F G),
      ContMDiff 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d)
        𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) ∞ θL →
      ContMDiff 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d)
        𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) ∞ θL.symm →
      (∀ y, ofInfinite F G (θL y) = θ (ofInfinite F G y)) →
      ∀ (φ : UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra
          𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) (InfiniteAdelicGroupPoints F G)) →ₐ[ℂ]
        UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra
          𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) (InfiniteAdelicGroupPoints F G))),
      (∀ (a : ℂ) (X : GroupLieAlgebra 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d)
          (InfiniteAdelicGroupPoints F G)),
        φ (UniversalEnvelopingAlgebra.ι ℂ (a ⊗ₜ[ℝ] X)) = UniversalEnvelopingAlgebra.ι ℂ
          (a ⊗ₜ[ℝ] inverseDifferential 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) θL X)) →
      ∀ (hφc : ∀ z ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra
          𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) (InfiniteAdelicGroupPoints F G))),
        φ z ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra
          𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) (InfiniteAdelicGroupPoints F G)))),
      (∀ z (hz : z ∈ Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra
          𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) (InfiniteAdelicGroupPoints F G)))),
        ν ⟨φ z, hφc z hz⟩ = ν ⟨z, hz⟩) →
      ∀ E ∈ canonicalSelectedParts F G hG hsmooth ν K GV c,
        (⟨twistImage (canonicalTwistIsometry F G hG θ hN hC hR hθν) E.1,
          ((twistCovariant_canonicalTwistIsometry F G hG θ hN hC hR hθν).mem_isotypicParts_iff
            (norm_canonicalL2RightAction hG) E.1).1 E.2⟩ :
          isotypicParts (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG) (norm_canonicalL2RightAction hG)) ∈
          canonicalSelectedParts F G hG hsmooth ν K GV c := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := InfiniteAdelicGroupPoints.smoothChartedSpace F G hsmooth
  let := InfiniteAdelicGroupPoints.smoothLieGroup F G hsmooth
  let : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  intro ν K GV c hθK hθGV hc θL hθL hθL' hι φ hφ hφc hν E hE
  exact twistImage_mem_selectedParts (twistCovariant_canonicalTwistIsometry F G hG θ hN hC hR hθν)
    hθK hθGV (fun _ _ => rfl)
    (fun g hg => by rw [MonoidHom.one_apply, Circle.coe_one, one_mul]; exact hc g hg)
    θL hθL hθL' hι (fun _ => rfl) φ hφ hφc hν hE

end Twist

/-- **The ordinary comparison on the canonical `L²`.** For `θ = id` the twist `I_θ` commutes
with right translations, so it maps selected isotypic parts to selected isotypic parts; no
archimedean hypothesis is needed. -/
theorem canonicalTwistIsometry_refl_mem_canonicalSelectedParts
    (hN : ∀ x : AdelicGroupPoints F G,
      ContinuousMulEquiv.refl (AdelicGroupPoints F G) x ∈ normOneSubgroup F G ↔
        x ∈ normOneSubgroup F G)
    (hC : ∀ x : AdelicGroupPoints F G,
      ContinuousMulEquiv.refl (AdelicGroupPoints F G) x ∈ canonicalRationalSubgroup F G ↔
        x ∈ canonicalRationalSubgroup F G)
    (hR : ∀ x : normOneSubgroup F G,
      subgroupAutomorphism (normOneSubgroup F G) (ContinuousMulEquiv.refl _) hN x ∈
          rationalNormOneSubgroup F G ↔ x ∈ rationalNormOneSubgroup F G)
    (hθν : MeasurePreserving
      (quotientAutomorphism (rationalNormOneSubgroup F G)
        (subgroupAutomorphism (normOneSubgroup F G) (ContinuousMulEquiv.refl _) hN) hR).symm
      (normOneRationalQuotientHaarMeasure F G) (normOneRationalQuotientHaarMeasure F G))
    (ν : CanonicalInfinitesimalCharacter F G hsmooth)
    (K GV : Subgroup (AdelicGroupPoints F G)) (c : AdelicGroupPoints F G → ℂ)
    (E : isotypicParts (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG) (norm_canonicalL2RightAction hG))
    (hE : E ∈ canonicalSelectedParts F G hG hsmooth ν K GV c) :
    (⟨twistImage (canonicalTwistIsometry F G hG (ContinuousMulEquiv.refl _) hN hC hR hθν) E.1,
      ((twistCovariant_canonicalTwistIsometry F G hG _ hN hC hR hθν).mem_isotypicParts_iff
        (norm_canonicalL2RightAction hG) E.1).1 E.2⟩ :
      isotypicParts (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG) (norm_canonicalL2RightAction hG)) ∈
      canonicalSelectedParts F G hG hsmooth ν K GV c := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := InfiniteAdelicGroupPoints.smoothChartedSpace F G hsmooth
  let := InfiniteAdelicGroupPoints.smoothLieGroup F G hsmooth
  let : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  exact twistImage_mem_selectedParts_of_commute
    (fun g x => (canonicalTwistIsometry_rightAction F G hG _ hN hC hR hθν g x).symm) hE

/-- **A nonidentity inner twist on the canonical `L²`.** For a finite adelic point `b` whose
image commutes with `GV ≥ K` (for instance `b` supported at finite places of `V` and `GV` the
points outside `V`), the right translation `R(b)` is a twist for `Ad b`; it maps selected
isotypic parts to selected isotypic parts, and fixes every isotypic part. -/
theorem canonicalRepresentationIsometry_ofFinite_mem_canonicalSelectedParts
    (ν : CanonicalInfinitesimalCharacter F G hsmooth)
    (K GV : Subgroup (AdelicGroupPoints F G)) (c : AdelicGroupPoints F G → ℂ) (hKGV : K ≤ GV)
    (b : FiniteAdelicGroupPoints F G) (hb : ∀ g ∈ GV, Commute (ofFinite F G b) g)
    (E : isotypicParts (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG) (norm_canonicalL2RightAction hG))
    (hE : E ∈ canonicalSelectedParts F G hG hsmooth ν K GV c) :
    (⟨twistImage (representationIsometry (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG)
          (norm_canonicalL2RightAction hG) (ofFinite F G b)) E.1,
        ((twistCovariant_representationIsometry _ (norm_canonicalL2RightAction hG)
          (ofFinite F G b)).mem_isotypicParts_iff (norm_canonicalL2RightAction hG) E.1).1 E.2⟩ :
      isotypicParts (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG) (norm_canonicalL2RightAction hG)) ∈
      canonicalSelectedParts F G hG hsmooth ν K GV c ∧
    twistImage (representationIsometry (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG)
      (norm_canonicalL2RightAction hG) (ofFinite F G b)) E.1 = E.1 := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := InfiniteAdelicGroupPoints.smoothChartedSpace F G hsmooth
  let := InfiniteAdelicGroupPoints.smoothLieGroup F G hsmooth
  let : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  exact ⟨twistImage_representationIsometry_mem_selectedParts hKGV (ofFinite F G b) hb
    (fun y => (factors_commute F G y b).symm) hE,
    twistImage_representationIsometry _ _ _ E⟩

end Canonical

end Langlands.TraceFormula.TwistedDiscrete
