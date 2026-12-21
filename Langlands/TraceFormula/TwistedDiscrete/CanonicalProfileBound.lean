import Langlands.TraceFormula.TwistedDiscrete.ComponentProfiles
import Langlands.TraceFormula.TwistedDiscrete.InfiniteRealReductive
import Langlands.TraceFormula.TwistedDiscrete.InfiniteHomSmooth
import Langlands.TraceFormula.TwistedDiscrete.TranslateProfileEstimate
import Langlands.Representation.RealReductive.MaximalCompactProof
import Langlands.Global.AdelicHilbertReproduction
import Langlands.Global.AdelicGoodPositionIwasawaCompactProof
import Langlands.Global.AdelicEisensteinFamilyCompacts
import Langlands.GroupScheme.Rational.IdentityParabolic

/-! # A uniform compact profile bound for the canonical selected subspace -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 3500000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Manifold ContDiff TensorProduct
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.GroupScheme Langlands.Analysis
open Langlands.RealReductive Langlands.RealReductive.RealReductiveGroup Langlands.Archimedean

namespace Langlands.TraceFormula.TwistedDiscrete.SelectedTrace

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (hG : IsConnectedReductive G) {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)

local notation "A" => AdelicGroupPoints F G
local notation "Af" => FiniteAdelicGroupPoints F G
local notation "G∞" => InfiniteAdelicGroupPoints F G
local notation "H" => Lp ℂ 2 (canonicalMeasure F G)
local notation "ρ" => canonicalL2RightAction F G centralSplitTorusCharacter hG
local notation "hρ" => norm_canonicalL2RightAction hG
local notation "jInf" => ContinuousMonoidHom.toMonoidHom (ofInfinite F G)

include hG in
private theorem extend_maximalCompact (K : Subgroup G∞) (hK : Langlands.CompactIwasawa.IsMaximalCompact K) :
    ∃ C : Subgroup A, IsMaximalCompactSubgroup F G C ∧ C.comap jInf = K := by
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : IsClosedImmersion (𝟙 G : G ⟶ G).hom.hom.left :=
    inferInstanceAs (IsClosedImmersion (𝟙 G.X.left))
  obtain ⟨_,K₀,hK₀,_⟩ := goodPositionIwasawaCompact F G G (𝟙 G) hG hG.isParabolicSubgroup_id
  obtain ⟨a,ha⟩ := infiniteAdelicMaximalCompactConjugacy F G (K₀.comap jInf) K hG
    hK₀.isMaximalCompact_comap_ofInfinite hK
  refine ⟨_,AdelicGroupPoints.IsMaximalCompactSubgroup.map_conj hK₀ (ofInfinite F G a⁻¹)⁻¹,?_⟩
  have h := comap_ofInfinite_map_conj K₀ a⁻¹
  have hid : (MulAut.conj a).toMonoidHom.comp (MulAut.conj a⁻¹).toMonoidHom = MonoidHom.id _ := by
    ext x
    simp [mul_assoc]
  rw [← ha, ← h, Subgroup.map_map, hid, Subgroup.map_id]

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸

section Uniform

attribute [local instance 100] LieRing.ofAssociativeRing

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [FiniteDimensional ℝ P] [ChartedSpace P (InfiniteAdelicGroupPoints F G)]
  [LieGroup 𝓘(ℝ,P) ∞ (InfiniteAdelicGroupPoints F G)]
  [LieGroup 𝓘(ℝ,P) (minSmoothness ℝ 3) (InfiniteAdelicGroupPoints F G)]
  {B : Type*} [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]

local notation "Z" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ
  (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ,P) G∞))

private theorem profile_bound_of_cut (R : RealReductiveGroup 𝔸 G∞)
    (hj : letI := R.identityComponent.expChartedSpace
          ContMDiff 𝓘(ℝ,R.identityComponent.lieAlgebra) 𝓘(ℝ,P) ∞
            (Subgroup.connectedComponentOfOne G∞).subtype)
    (π : Representation ℂ A B) (hπ : ∀ g x, ‖π g x‖ = ‖x‖)
    (hc : IsContinuousRepresentation (archimedeanAction π hπ jInf))
    (D : Submodule ℂ B) (hd : IsClosed (D : Set B)) (hi : ∀ g, ∀ x ∈ D, π g x ∈ D)
    (ν : Z →ₐ[ℂ] ℂ)
    (hcut : ∀ (J : OpenSubgroup Af) (E : Submodule ℂ (R.maximalCompact → ℂ)), FiniteDimensional ℂ E →
      let W := D ⊓ profileAtLevel π hπ R.maximalCompact J E
      FiniteDimensional ℂ W ∧ W ≤ smoothCharacterSpace P (archimedeanAction π hπ jInf) ν) :
    HasPolynomialProfileBound π hπ D R.maximalCompact := by
  let σ := archimedeanAction π hπ jInf
  intro J
  let S := D ⊓ ⨅ b : J, LinearMap.ker (π (ofFinite F G b.val) - LinearMap.id)
  have hmem (x : B) : x ∈ S ↔ x ∈ D ∧ ∀ b ∈ J, π (ofFinite F G b) x = x := by
    simp only [S, Submodule.mem_inf, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply,
      LinearMap.id_apply, sub_eq_zero, Subtype.forall]
  have hS : IsClosed (S : Set B) := by
    rw [show (S : Set B) = (D : Set B) ∩ ⋂ b : J, {x | π (ofFinite F G b.val) x = x} by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, SetLike.mem_coe, hmem,
        Subtype.forall]]
    exact hd.inter (isClosed_iInter fun b => isClosed_eq
      (boundedAction π hπ (ofFinite F G b.val)).continuous continuous_id)
  have hs (g : G∞) (x : B) (hx : x ∈ S) : σ g x ∈ S := by
    obtain ⟨hd,hf⟩ := (hmem x).mp hx
    refine (hmem _).mpr ⟨hi
      (ofInfinite F G g) x hd,fun b hb => ?_⟩
    change π (ofFinite F G b) (π (ofInfinite F G g) x) = π (ofInfinite F G g) x
    have h := congrArg (fun f : Module.End ℂ B => f x) ((factors_commute F G g b).map π).eq
    exact h.symm.trans (congrArg (π (ofInfinite F G g)) (hf b hb))
  obtain ⟨C,hC,hbound⟩ := linear_profile_bound (P := P) R σ hj hc
    (fun g => boundedAction_inner hπ (ofInfinite F G g)) S hS hs ν (by
      intro E hE
      have h := hcut J E hE
      refine ⟨D ⊓ profileAtLevel π hπ R.maximalCompact J E,h.1,h.2,fun x hx hp => ?_⟩
      exact ⟨hx.1,(mem_profileAtLevel π hπ _ J E x).mpr ⟨((hmem x).mp hx).2,hp⟩⟩)
  refine ⟨1,C,hC,fun E hE X hXD hf hp => ?_⟩
  rw [pow_one]
  exact hbound E hE X (fun x hx => (hmem x).mpr ⟨hXD hx,hf x hx⟩)
    (fun x hx => (mem_hilbertCompactProfileSubspace (boundedAction π hπ) R.maximalCompact E x).mp (hp hx))

end Uniform

/-- At each finite level the dimensions of the selected subspaces cut out by compact
profiles grow at most linearly in the dimension of the allowed profile space. -/
theorem canonical_profile_bound (ν : CanonicalInfinitesimalCharacter F G hsmooth)
    (U T : Subgroup A) (c : A → ℂ) (R : RealReductiveGroup 𝔸 G∞) :
    HasPolynomialProfileBound ρ hρ (canonicalSelectedSubspace F G hG hsmooth ν U T c)
      R.maximalCompact := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let I := 𝓘(ℝ, smoothModel F d)
  let : LieGroup I (minSmoothness ℝ 3) G∞ := LieGroup.of_le (n := ∞) (by simp)
  let G₀ := Subgroup.connectedComponentOfOne G∞
  let : ChartedSpace R.identityComponent.lieAlgebra G₀ := R.identityComponent.expChartedSpace
  let : LieGroup 𝓘(ℝ,R.identityComponent.lieAlgebra) ∞ G₀ := R.identityComponent.lieGroup ∞
  let : LocallyCompactSpace G₀ := R.isOpen_connectedComponentOfOne.locallyCompactSpace
  have hj : ContMDiff 𝓘(ℝ,R.identityComponent.lieAlgebra) I ∞ G₀.subtype :=
    MatrixRealization.contMDiff_toInfinite hG hsmooth (P := R.identityComponent.lieAlgebra)
    G₀.subtype continuous_subtype_val
  let σ := archimedeanAction ρ hρ jInf
  have hc : IsContinuousRepresentation σ := continuous_action_of_isometric_orbits σ
    (fun g => hρ (ofInfinite F G g)) (fun x =>
      (continuous_canonicalL2RightAction_orbit hG x).comp (ofInfinite F G).continuous)
  obtain ⟨K,hK,he⟩ := extend_maximalCompact hG R.maximalCompact R.isMaximalCompact
  refine profile_bound_of_cut (P := smoothModel F d) R hj ρ hρ hc _ ?_
    (canonicalSelectedSubspace_invariant F G hG hsmooth ν U T c) ν ?_
  · unfold canonicalSelectedSubspace
    exact Submodule.isClosed_topologicalClosure _
  · rw [← he]
    exact canonicalSelectedProfile_finite hG hsmooth ν U T c K hK

end Langlands.TraceFormula.TwistedDiscrete.SelectedTrace
