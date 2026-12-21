import Langlands.TraceFormula.TwistedDiscrete.SelectedProfileSpan
import Langlands.Automorphic.GroupSchemeArchimedeanHarishChandraFinitenessProof
import Langlands.Global.AdelicL2FiniteVectorRealizationProof
import Langlands.Global.AdelicFiniteProjectionReduction
import Langlands.GroupScheme.AffineLinearEmbeddingProof

/-! # Fixed-profile finiteness on the selected canonical Hilbert space -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Manifold ContDiff TensorProduct
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.GroupScheme Langlands.Analysis
open Langlands.Archimedean Langlands.Automorphic.GroupSchemeFunctions

namespace Langlands.TraceFormula.TwistedDiscrete.SelectedTrace

section Smooth

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {M : Type*} [Group M] [TopologicalSpace M] [ChartedSpace P M]
    [LieGroup 𝓘(ℝ,P) ∞ M] [LieGroup 𝓘(ℝ,P) (minSmoothness ℝ 3) M]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

local notation "Z" => Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ
    (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ,P) M))

/-- The image in the Hilbert space of the joint eigenspace on smooth vectors. -/
def smoothCharacterSpace (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {M : Type*} [Group M] [TopologicalSpace M] [ChartedSpace P M] [LieGroup 𝓘(ℝ,P) ∞ M]
    [LieGroup 𝓘(ℝ,P) (minSmoothness ℝ 3) M] (π : M →* H →L[ℂ] H)
    (ν : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ,P) M)) →ₐ[ℂ] ℂ) :
    Submodule ℂ H :=
  (⨅ z : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ,P) M)),
    LinearMap.ker (SmoothVectorManifold.envelopingAction 𝓘(ℝ,P) π z.val -
      ν z • LinearMap.id)).map (Langlands.Archimedean.smoothVectors 𝓘(ℝ,P) π).subtype

theorem mem_smoothCharacterSpace (π : M →* H →L[ℂ] H) (ν : Z →ₐ[ℂ] ℂ) (x : H) :
    x ∈ smoothCharacterSpace P π ν ↔ ∃ v : Langlands.Archimedean.smoothVectors 𝓘(ℝ,P) π, v.val = x ∧
      ∀ z : Z, (SmoothVectorManifold.envelopingAction 𝓘(ℝ,P) π z.val v : H) = ν z • v.val := by
  simp only [smoothCharacterSpace, Submodule.mem_map, Submodule.mem_iInf, LinearMap.mem_ker,
    LinearMap.sub_apply, sub_eq_zero, LinearMap.smul_apply, LinearMap.id_apply,
    Submodule.subtype_apply, Subtype.ext_iff, Submodule.coe_smul]
  exact exists_congr fun _ => and_comm

end Smooth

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

set_option maxHeartbeats 3000000 in
/-- Fixed open level and a fixed finite-dimensional space of compact profiles cut out a
finite-dimensional subspace of the selected closed span. Its vectors are smooth at infinity
and carry the prescribed infinitesimal character. -/
theorem canonicalSelectedProfile_finite (ν : CanonicalInfinitesimalCharacter F G hsmooth)
    (U T : Subgroup A) (c : A → ℂ) (K : Subgroup A) (hK : IsMaximalCompactSubgroup F G K)
    (J : OpenSubgroup Af) (E : Submodule ℂ (K.comap jInf → ℂ)) (hE : FiniteDimensional ℂ E) :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := smoothChartedSpace F G hsmooth
    letI := smoothLieGroup F G hsmooth
    letI : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3) G∞ := LieGroup.of_le (n := ∞) (by simp)
    let X := canonicalSelectedSubspace F G hG hsmooth ν U T c ⊓ profileAtLevel ρ hρ (K.comap jInf) J E
    FiniteDimensional ℂ X ∧ X ≤ smoothCharacterSpace (smoothModel F d) (archimedeanAction ρ hρ jInf) ν := by
  classical
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let I := 𝓘(ℝ, smoothModel F d)
  let : LieGroup I (minSmoothness ℝ 3) G∞ := LieGroup.of_le (n := ∞) (by simp)
  let Kinf := K.comap jInf
  let σ := archimedeanAction ρ hρ jInf
  let hcalc := adelicDifferentialCommutator_of_smooth F G hsmooth
  let P : Ideal (AdelicEnvelopingCenter F G hsmooth) := RingHom.ker ν
  have hP : Module.Finite ℂ (AdelicEnvelopingCenter F G hsmooth ⧸ P.restrictScalars ℂ) := by
    have hker : P.restrictScalars ℂ = LinearMap.ker ν.toLinearMap := rfl
    rw [hker]
    exact Module.Finite.equiv ν.toLinearMap.quotKerEquivRange.symm
  obtain ⟨N, r, hr⟩ := affineLinearEmbeddingStatement F G hG.isAffineHom inferInstance
  have hHC := rationalHarishChandraFiniteness_of_arithmetic arithmeticHarishChandraFiniteness
    F G hG r hr hsmooth hcalc J Kinf hK.isMaximalCompact_comap_ofInfinite P hP E hE
  obtain ⟨W,hW,hmem⟩ := exists_finiteDimensional_of_ae_eq (canonicalMeasure F G)
    (fun q : CanonicalQuotient F G => q.out) hHC
  let S := selectedIrreducibles I ρ hρ jInf ν U T c
  let X := profileAtLevel ρ hρ Kinf J E
  let Y := smoothCharacterSpace (smoothModel F d) σ ν
  have hpart : ∀ V ∈ S, V ⊓ X ≤ W ⊓ Y := by
    intro V hV x hx
    have hsel : IsSelectedIrreducible I ρ hρ jInf ν U T c V := hV
    have hxp := (mem_profileAtLevel ρ hρ Kinf J E x).mp hx.2
    obtain ⟨m,t,u,hu,he⟩ := exists_orbit_interpolation E
      (fun k : Kinf => ρ (ofInfinite F G k.val) x) hxp.2
    have hfin : IsCanonicalL2FiniteVector hG K x :=
      ⟨finiteDimensional_of_orbit_interpolation _ t u he, J.toSubgroup, J.isOpen, hxp.1⟩
    let D := V ⊓ canonicalL2FiniteSubmodule hG K
    let w : D := ⟨x,hx.1,(mem_canonicalL2FiniteSubmodule hG K x).mpr hfin⟩
    obtain ⟨j,-,hj,hjK,hjB,hjD⟩ := adelicL2FiniteVectorRealization F G hG K hK r hr hsmooth V hsel.1
    constructor
    · obtain ⟨hauto,-,hae⟩ := hj w
      let ev := finitePlotSmoothEvaluation F G
      refine hmem x (ev (j w)) (Submodule.subset_span
        ⟨hauto.1,hauto.2.1,hauto.2.2.2.2,?_,?_,?_⟩) hae
      · intro b hb g
        obtain ⟨y,hy,hjy⟩ := hjB b w
        have hyw : y = w := Subtype.ext (hy.trans (hxp.1 b hb))
        rw [hyw] at hjy
        exact (congrArg (fun a => ev a g) hjy).symm
      · intro z hz b hb
        obtain ⟨w',hw',y,hy,hjy⟩ := hjD z.val w
        have hv : (w' : H) ∈ V := hw'.symm ▸ w.property.1
        have hzero := hsel.2.2.1 z w' hv
        rw [show ν z = 0 from hz, zero_smul] at hzero
        have hy0 : y = 0 := Subtype.ext (hy.trans hzero)
        have hs := finitePlotSmoothSlice_actualEnvelopingAction F G hsmooth z.val b (j w)
        rw [← hjy, hy0, map_zero, map_zero] at hs
        exact hs.symm
      · intro g
        choose y hy hjy using fun k => hjK k w
        have hh (k : Kinf) : y k = ∑ i, u i k • y (t i) := by
          apply Subtype.ext
          rw [hy, Submodule.coe_sum]
          simp only [Submodule.coe_smul, hy]
          exact he k
        have hfun : (fun k : Kinf => ev (j w) (g * ofInfinite F G k.val)) =
            ∑ i, ev (j (y (t i))) g • u i := by
          funext k
          change ev (finitePlotSmoothRightAction F G (ofInfinite F G k.val) (j w)) g = _
          rw [← hjy, hh, map_sum, map_sum, Finset.sum_apply, Finset.sum_apply]
          exact Finset.sum_congr rfl fun i _ => by simp only [map_smul, Pi.smul_apply, smul_eq_mul]; exact mul_comm _ _
        rw [hfun]
        exact E.sum_mem fun i _ => E.smul_mem _ (hu i)
    · obtain ⟨w',hw',-⟩ := hjD 1 w
      exact (mem_smoothCharacterSpace σ ν x).mpr ⟨w',hw',fun z =>
        hsel.2.2.1 z w' (hw'.symm ▸ w.property.1)⟩
  have hsum := inf_closure_sSup_of_finite S (fun _ hV => hV.1.1) X W
    (fun V hV => (hpart V hV).trans inf_le_left)
    (fun V hV _ => starProjection_mem_profileAtLevel ρ hρ Kinf J E V hV.1.2.2.1)
  have hle : canonicalSelectedSubspace F G hG hsmooth ν U T c ⊓ X ≤ W ⊓ Y := by
    change selectedSubspace I ρ hρ jInf ν U T c ⊓ X ≤ _
    rw [selectedSubspace_eq, hsum]
    exact iSup_le fun V => hpart V.val V.property
  exact ⟨Submodule.finiteDimensional_of_le (hle.trans inf_le_left), hle.trans inf_le_right⟩

end Langlands.TraceFormula.TwistedDiscrete.SelectedTrace
