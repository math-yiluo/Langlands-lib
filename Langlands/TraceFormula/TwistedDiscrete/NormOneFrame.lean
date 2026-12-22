import Langlands.TraceFormula.TwistedDiscrete.AdaptedFrame
import Langlands.TraceFormula.GeometricKernel.SmoothLift

/-! # Projecting the adapted directions to the norm-one subgroup -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj InnerProductSpace Manifold ContDiff
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.Archimedean Langlands.Archimedean.FormalAdjointCommutant

namespace Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

section Central

variable {H V : Type*} [Group H] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]

/-- Precomposition with an endomorphism changing every element by a central
factor preserves topological irreducibility of a unitary action. -/
theorem irreducible_of_central_factor (π : H →* (V →L[ℂ] V))
    (hu : ∀ g x y, ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ) (hirr : IsTopologicallyIrreducible π)
    (q : H →* H) (hq : ∀ g, ∃ a ∈ Subgroup.center H, g = a * q g) :
    IsTopologicallyIrreducible (π.comp q) := by
  have : Nontrivial V := hirr.1
  refine ⟨hirr.1, fun W hW hw => hirr.2 W hW ?_⟩
  intro g w h
  obtain ⟨a, ha, hg⟩ := hq g
  let T : Submodule ℂ V := ⊤
  let D (b : H) : T →ₗ[ℂ] T := (π b).toLinearMap.restrict (fun _ _ => Submodule.mem_top)
  have hadj (x y : T) : ⟪(D a x : V), y.val⟫_ℂ = ⟪x.val, (D a⁻¹ y : V)⟫_ℂ := by
    change ⟪π a x, y.val⟫_ℂ = ⟪x.val, π a⁻¹ y⟫_ℂ
    rw [inner_map_right π hu, inv_inv]
  have ht : ∀ g, ∀ w ∈ T, π g w ∈ T := fun _ _ _ => Submodule.mem_top
  obtain ⟨c, hc⟩ := exists_eq_smul_of_formalAdjoint_commute π hu hirr T ht top_ne_bot
    (D a) (D a⁻¹) hadj (fun b x => by
      change π a (π b x.val) = π b (π a x.val)
      rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul,
        Subgroup.mem_center_iff.mp ha b])
  have he (x : V) : π a x = c • x := hc ⟨x, Submodule.mem_top⟩
  rw [hg, map_mul, mul_apply_eq_comp, he]
  exact W.smul_mem c (hw g w h)

end Central

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d n : ℕ}
  (hs : SmoothOfRelativeDimension d G.X.hom) (hG : IsConnectedReductive G)
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
local notation "A" => AdelicGroupPoints F G
local notation "M" => InfiniteAdelicGroupPoints F G
local notation "ιi" => ContinuousMonoidHom.toMonoidHom (ofInfinite F G)
local notation "I∞" => 𝓘(ℝ, smoothModel F d)
local notation "q₁" => RestrictionSplitCentre.canonicalNormOneProjection hG

/-- The canonical removal of the positive centre as an adelic endomorphism. -/
def normOneEnd : A →* A :=
  (normOneSubgroup F G).subtype.comp (RestrictionSplitCentre.canonicalNormOneProjection hG)

/-- Its restriction to the infinite factor. -/
def normOneInf : M →* M := (infinite F G).toMonoidHom.comp ((normOneEnd hG).comp ιi)

theorem normOneInf_smooth :
    let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    let := smoothChartedSpace F G hs
    ContMDiff I∞ I∞ ∞ (normOneInf hG) ∧ ∀ a : M, normOneEnd hG (ιi a) = ιi (normOneInf hG a) := by
  intro _ _
  obtain ⟨p, hp, he⟩ := GeometricKernel.Adelic.canonicalProjection_pair hG hs 1
  have he' (a : M) : normOneEnd hG (ιi a) = ιi (p a) := by
    change (RestrictionSplitCentre.canonicalNormOneProjection hG (pair F G a 1)).val =
      pair F G (p a) 1
    exact he a
  have heq : (normOneInf hG : M → M) = p := by
    funext a
    change infinite F G (normOneEnd hG (ιi a)) = p a
    rw [he']
    exact infinite_ofInfinite F G _
  rw [heq]
  exact ⟨hp, he'⟩

/-- Projection of tangent directions at the identity. -/
def normOneTangent (hs : SmoothOfRelativeDimension d G.X.hom) (hG : IsConnectedReductive G)
    (X : smoothModel F d) : smoothModel F d :=
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  mfderiv I∞ I∞ (normOneInf hG) 1 X

theorem normOneTangent_direction (Y : smoothModel F d) :
    NormOneDirection hs (normOneTangent hs hG Y) := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  intro χ
  let f := fun a : M => characterLog F G (ofInfinite F G a) χ
  have hf : ContMDiff I∞ 𝓘(ℝ) ∞ f := contMDiff_infiniteCharacterLog F G hs χ
  have hp := normOneInf_smooth hs hG
  have he : f ∘ normOneInf hG = fun _ => (0 : ℝ) := by
    funext a
    change characterLog F G (ιi (normOneInf hG a)) χ = 0
    rw [← hp.2]
    change characterLog F G (q₁ (ιi a)).val χ = 0
    rw [(characterLog_eq_zero_iff F G _).mpr (q₁ (ιi a)).property]
    rfl
  change mvfderiv I∞ f 1 (mfderiv I∞ I∞ (normOneInf hG) 1 Y) = 0
  refine (mvfderiv_comp_apply_of_eq (1 : M) (hf.mdifferentiableAt (by simp))
    (hp.1.mdifferentiableAt (by simp)) (map_one _) Y).symm.trans ?_
  simp only [he, mvfderiv_const]
  rfl

/-- The strong sum of squares on projected directions agrees with that on
the representation pulled back along the projection. -/
theorem ellipticVector_normOne (X : Fin n → smoothModel F d) (π : A →* (V →L[ℂ] V))
    (w : V) (hw : w ∈ smoothDomain hs (π.comp ιi)) :
    ellipticVector hs (normOneTangent hs hG ∘ X) (π.comp ιi) w =
      ellipticVector hs X ((π.comp (normOneEnd hG)).comp ιi) w := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let := smoothLieGroup F G hs
  let R := π.comp ιi
  let S := (π.comp (normOneEnd hG)).comp ιi
  have hp := normOneInf_smooth hs hG
  have step (Y : smoothModel F d) (x : V) (hx : Langlands.Archimedean.IsSmoothVector I∞ R x) :
      lieDerivative I∞ R (normOneTangent hs hG Y) x = lieDerivative I∞ S Y x := by
    have he : orbitMap S x = orbitMap R x ∘ normOneInf hG := by
      funext a
      change π (normOneEnd hG (ιi a)) x = π (ιi (normOneInf hG a)) x
      rw [hp.2]
    unfold lieDerivative
    rw [he]
    exact (mvfderiv_comp_apply_of_eq (1 : M) (hx.mdifferentiableAt (by simp))
      (hp.1.mdifferentiableAt (by simp)) (map_one _) Y).symm
  change Langlands.Archimedean.IsSmoothVector I∞ R w at hw
  unfold ellipticVector
  apply congrArg (fun v : V => w - v)
  apply Finset.sum_congr rfl
  intro i _
  exact (step (X i) _ (isSmoothVector_lieDerivative I∞ R _ hw)).trans
    (congrArg (lieDerivative I∞ S (X i)) (step (X i) w hw))

variable {hs} {K : Subgroup (InfiniteAdelicGroupPoints F G)} {X : Fin n → smoothModel F d}
  {J : Finset (Fin n)}

/-- Removing the full positive centre preserves the compact-orbit stability
argument, including for representations with nontrivial central character. -/
theorem AdaptedFrame.normOne_stable [CompleteSpace V] (hX : AdaptedFrame hs K X J)
    (hK : IsCompact (K : Set M)) (π : A →* (V →L[ℂ] V))
    (hu : ∀ g x y, ⟪π g x, π g y⟫_ℂ = ⟪x, y⟫_ℂ) (hirr : IsTopologicallyIrreducible π)
    (W : Submodule ℂ V) [FiniteDimensional ℂ W] (hw : W ≤ smoothDomain hs (π.comp ιi))
    (hk : ∀ k ∈ K, ∀ w ∈ W, π (ιi k) w ∈ W) (w : V) (hw' : w ∈ W) :
    ellipticVector hs (normOneTangent hs hG ∘ X) (π.comp ιi) w ∈ W := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hs
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let σ := π.comp (normOneEnd hG)
  have hi : IsTopologicallyIrreducible σ := by
    apply irreducible_of_central_factor π hu hirr
    intro g
    obtain ⟨a, ha⟩ := exists_canonicalSubgroup_mul_projection hG g
    exact ⟨a, canonicalSubgroup_le_center F G a.property, ha⟩
  have hwσ : W ≤ smoothDomain hs (σ.comp ιi) := by
    intro x hx
    have h : Langlands.Archimedean.IsSmoothVector I∞ (π.comp ιi) x := hw hx
    have he : orbitMap (σ.comp ιi) x = orbitMap (π.comp ιi) x ∘ normOneInf hG := by
      funext a
      change π (normOneEnd hG (ιi a)) x = π (ιi (normOneInf hG a)) x
      rw [(normOneInf_smooth hs hG).2]
    change ContMDiff I∞ 𝓘(ℝ, V) ∞ (orbitMap (σ.comp ιi) x)
    rw [he]
    exact h.comp (normOneInf_smooth hs hG).1
  have hkσ : ∀ k ∈ K, ∀ x ∈ W, σ (ιi k) x ∈ W := by
    intro k hk' x hx
    have hn : ιi k ∈ normOneSubgroup F G := compactSubgroup_le_normOneSubgroup F G (K.map ιi)
      (hK.image (ofInfinite F G).continuous) ⟨k, hk', rfl⟩
    have he : normOneEnd hG (ιi k) = ιi k :=
      congrArg Subtype.val (canonicalNormOneProjection_coe hG ⟨_, hn⟩)
    change π (normOneEnd hG (ιi k)) x ∈ W
    rw [he]
    exact hk k hk' x hx
  rw [ellipticVector_normOne hs hG X π w (hw hw')]
  exact hX.stable hG σ (fun g => hu (normOneEnd hG g)) hi W hwσ hkσ w hw'

end Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
