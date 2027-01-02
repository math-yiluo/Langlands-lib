import Langlands.Stabilization.Spectral.TruncatedBoundary
import Langlands.Global.AdelicRelativeTruncationSliceBounds
import Langlands.Global.AdelicRelativeTruncationGammaTermUnfolding
import Langlands.Global.AdelicStandardConstantTerm
import Langlands.Global.AdelicInducedInnerProductIntegrable
import Langlands.Global.ArthurCuspidalRepresentativeBounds
import Langlands.Global.ArthurTruncationFixedPoint
import Langlands.Global.ArthurSiegelCoveringProof
import Langlands.Global.AdelicFiniteVolumeProof
import Langlands.GroupScheme.Rational.RootReflectionExistenceProof
import Langlands.Global.LeftCosetSemidirectFiniteVolume

/-! # Boundedness and square integrability of the truncated Levi boundary -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical Pointwise
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GroupScheme.RealTorusSpace Langlands.Global.ArthurTruncation
open Langlands.Global.ArthurParabolicSpaces

namespace Langlands.Stabilization.Spectral

section
variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)
  (D : RelativeRootReflectionData fam.i)
  {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (Standard.parabolicHom fam.i fam.ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F fam.i fam.ν ∅))
  {SR : Finset (characterLattice fam.T)} (hSR : (SR : Set _) = J.val)
  {N d : ℕ} {rho : MatrixRepresentation G (Fin N)}
  {hs : SmoothOfRelativeDimension d G.X.hom}
  {φ : AdelicGroupPoints F G → ℂ}

local notation "M" => fam.M J
local notation "tL" => fam.torus J
local notation "hL" => (fam.isCompatible J).levi.isConnectedReductive
local notation "hiL" => (fam.intrinsicStandardRootData J).1
local notation "hνL" => (fam.intrinsicStandardRootData J).2.1
local notation "AG" => AdelicGroupPoints F G
local notation "AM" => AdelicGroupPoints F M
local notation "jA" => AdelicGroupPoints.map F M G (fam.l J ≫ fam.p J)
local notation "Λ" => relativeTruncation fam.connectedReductive fam.maximalSplit D hK hρ
local notation "p[" S "]" => Standard.parabolicHom fam.i fam.ν S
local notation "Roots" => characterLattice fam.T

include hSR in
private theorem below_invariant
    (hφ : fam.IsAutomorphicOn hs (K.comap (ofInfinite F G).toMonoidHom) rho J φ)
    {S : Finset Roots} (hS : S ⊆ SR) :
    ∀ a ∈ rationalImage F p[(S : Set Roots)], ∀ g, φ (a * g) = φ g := by
  have hSJ : (S : Set Roots) ⊆ J.val := hSR ▸ Finset.coe_subset.mpr hS
  let I : StandardIndex F G fam.i fam.ν := ⟨S, hSJ.trans J.property⟩
  have he : rationalImage F p[(S : Set Roots)] = rationalImage F (fam.p I) := by
    apply rationalImage_eq_of_range_eq
    rw [(fam.isCompatible I).parabolic_eq, (Standard.isRepresentedBy_parabolicHom fam.i fam.ν _).2]
  rw [he]
  exact fun a ha => hφ.1 a (fam.rationalImage_le_parabolicQuotientSubgroup_of_le hSJ ha)

include hSR in
/-- The upper index contributes the original form, and every strictly lower
index contributes zero. This does not require any positivity of the parameter. -/
theorem relativeTruncation_eq_of_isCuspidalAlong (Tp : V fam.T)
    (hφ : fam.IsAutomorphicOn hs (K.comap (ofInfinite F G).toMonoidHom) rho J φ)
    (hc : fam.IsCuspidalAlong J φ) : Λ SR Tp φ = φ := by
  have hCT (S : Finset Roots) (hS : S ⊆ SR) :
      constantTerm F fam.i fam.ν (S : Set Roots) φ =
        fam.constantTerm ⟨S, (show (S : Set Roots) ⊆ J.val from
          hSR ▸ Finset.coe_subset.mpr hS).trans J.property⟩ φ := by
    have hSJ : (S : Set Roots) ⊆ J.val := hSR ▸ Finset.coe_subset.mpr hS
    exact congrFun (fam.subgroupConstantTerm_eq_constantTerm _ ⟨S, hSJ.trans J.property⟩
      (Standard.isRepresentedBy_unipotentHom fam.i fam.ν (S : Set Roots)).2) φ
  funext x
  unfold relativeTruncation
  rw [Finset.sum_eq_single_of_mem SR (Finset.mem_powerset.mpr (Finset.Subset.refl _))]
  · have htop : constantTerm F fam.i fam.ν (SR : Set Roots) φ = φ := by
      rw [hSR]
      exact (congrFun (fam.subgroupConstantTerm_eq_constantTerm _ J
        (Standard.isRepresentedBy_unipotentHom fam.i fam.ν J.val).2) φ).trans
          (fam.constantTerm_eq_self_of_automorphicOn J hφ)
    have hτ (H : V fam.T) : ArthurRelative.tauHat fam.connectedReductive fam.maximalSplit
        fam.ν D SR SR H = 1 := by
      have h : (SR : Set Roots) ⊆ simpleRelativeRoots fam.i fam.ν := hSR.symm ▸ J.property
      rw [ArthurRelative.tauHat_eq fam.connectedReductive fam.maximalSplit D _ h]
      simp
    let P := parabolicRationalSubgroup F p[(SR : Set Roots)]
    let C := RelativeCosets (F := F) (i := fam.i) (ν := fam.ν) SR SR
    let q : C := Quotient.mk _ 1
    simp only [Nat.sub_self, pow_zero, one_mul, hτ, Int.cast_one, mul_one]
    rw [tsum_eq_single q]
    · refine (congrFun htop _).trans ?_
      exact below_invariant fam J hSR hφ (Finset.Subset.refl SR) _
        ((mem_parabolicRationalSubgroup_iff (q.out : P).val).mp (q.out : P).property) x
    · intro a ha
      exfalso
      apply ha
      induction a using Quotient.inductionOn with
      | h a =>
        apply Quotient.sound
        change QuotientGroup.rightRel (P.subgroupOf P) a 1
        rw [QuotientGroup.rightRel_apply, Subgroup.subgroupOf_self]
        trivial
  · intro S hS hne
    have hsub := Finset.mem_powerset.mp hS
    have hSJ : (S : Set Roots) ⊆ J.val := hSR ▸ Finset.coe_subset.mpr hsub
    have hlt : (⟨S, hSJ.trans J.property⟩ : StandardIndex F G fam.i fam.ν) < J := by
      exact lt_of_le_of_ne hSJ (fun e => hne (Finset.coe_injective
        ((congrArg Subtype.val e).trans hSR.symm)))
    have hz := (hCT S hsub).trans (hc _ hlt)
    refine (congrArg (((-1 : ℂ) ^ (SR.card - S.card)) * ·) ?_).trans (mul_zero _)
    refine (tsum_congr (g := fun _ => (0 : ℂ)) ?_).trans tsum_zero
    intro q
    exact (congrArg (· * _) (congrFun hz _)).trans (zero_mul _)

include hSR in
private theorem boundary_measurable (Tp : V fam.T)
    (hφ : fam.IsAutomorphicOn hs (K.comap (ofInfinite F G).toMonoidHom) rho J φ) :
    Measurable (fun y : normOneSubgroup F M × K => Λ SR Tp φ (jA y.1.val * y.2.val)) := by
  have hsub : SR ⊆ simpleFinset fam.ν fam.connectedReductive fam.maximalSplit := by
    intro β hβ
    exact (mem_simpleFinset _ _).mpr (J.property (hSR ▸ (show β ∈ (SR : Set Roots) from hβ)))
  have hm : Measurable (Λ SR Tp φ) := by
    refine measurable_relativeTruncation fam.connectedReductive fam.maximalSplit fam.generic
      D hK hρ hsub Tp hφ.2.1.1.measurable ?_
    intro S hS r hr
    refine below_invariant fam J hSR hφ hS r (rationalImage_le_of_range_le _ _ ?_ hr)
    rw [(Standard.isRepresentedBy_unipotentHom fam.i fam.ν _).2,
      (Standard.isRepresentedBy_parabolicHom fam.i fam.ν _).2]
    exact standardUnipotent_le_standardParabolic _ _ _
  exact hm.comp (((jA).continuous.comp (continuous_subtype_val.comp continuous_fst)).mul
    (continuous_subtype_val.comp continuous_snd)).measurable

omit [NumberField F] in
local instance : IsAffineHom (M).X.hom := (hL).isAffineHom
omit [NumberField F] in
local instance : Mono (tL).hom.hom.left := (hiL).isSplitSubtorus.mono

open Langlands.Global.RepresentationGrowth

private theorem exists_boundary_bound (hmax : IsMaximalCompactSubgroup F G K)
    (hKP : IsIwasawaCompact (fam.p J) K) (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom) (hrho : IsClosedSubgroup rho) :
    ∃ c : ℝ, ∀ (SR : Finset Roots), (SR : Set _) = J.val →
      ∀ Tp : V fam.T, (∀ β ∈ J.val, c < eval fam.T β Tp) →
      ∀ φ : AG → ℂ,
        fam.IsAutomorphicOn hsmooth (K.comap (ofInfinite F G).toMonoidHom) rho J φ →
        ∃ B : ℝ, ∀ y : normOneSubgroup F M × K, ‖Λ SR Tp φ (jA y.1.val * y.2.val)‖ ≤ B := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have hsub : Subsingleton AG := by
      let : IsClosedImmersion rho.hom.hom.left := hrho
      let : Mono rho.hom.hom := Over.mono_of_mono_left _
      exact ⟨fun x y => rho.pointMatrix_injective _ (Subsingleton.elim _ _)⟩
    refine ⟨0, fun SR _ Tp _ φ _ => ⟨‖Λ SR Tp φ 1‖, fun y => ?_⟩⟩
    rw [hsub.elim (jA y.1.val * y.2.val) 1]
  obtain ⟨DL, -⟩ := relativeRootReflectionExistence F M hL fam.T tL hiL
  have hρL := bijective_restrictToTorus_minimal F M fam.T tL fam.ν hL hiL hνL
  have hKL := fam.projectedLevi_isIwasawaCompact J hK
  obtain ⟨C, T₀, hC, hcover⟩ := iwasawaSiegelCovering F M fam.T tL fam.ν hL hiL hνL _ hKL hρL
  obtain ⟨c, hc⟩ := fam.exists_threshold_centralSlice_bound J hmax hK hKP DL hρL rho
    hsmooth hN hrho
  refine ⟨c, fun SR hSR Tp hTp φ hφ => ?_⟩
  have hTpM : ∀ β ∈ simpleRelativeRoots tL fam.ν, c < eval fam.T β Tp := by
    rw [(fam.intrinsicStandardRootData J).2.2.1]
    exact hTp
  obtain ⟨r, -, h⟩ := hc Tp hTpM φ hφ C hC T₀ (fun _ : Unit => 1) (fun _ => by
    rw [map_one]
    exact Subgroup.one_mem _)
  obtain ⟨B, hB⟩ := h 0
  refine ⟨B * adelicHeightAtLeastOne rho 1 ^ r, ?_⟩
  rintro ⟨m,k⟩
  let S := simpleFinset fam.ν hL hiL
  have hm : m.val ∈ (parabolicRationalImage (Standard.parabolicHom tL fam.ν (S : Set Roots)) :
      Set AM) * siegelSet hiL hKL hρL C S T₀ := by
    rw [hcover S (Finset.mem_powerset.mpr (Finset.Subset.refl _))]
    exact Set.mem_univ _
  obtain ⟨_, ⟨a, _, rfl⟩, y, hy, he⟩ := Set.mem_mul.mp hm
  change a.val * y = m.val at he
  have hyN : y ∈ normOneSubgroup F M := by
    rw [show y = a.val⁻¹ * m.val by rw [← he, inv_mul_cancel_left]]
    exact (normOneSubgroup F M).mul_mem
      ((normOneSubgroup F M).inv_mem (rationalSubgroup_le_normOneSubgroup F M a.2)) m.2
  have hinv : ∀ u ∈ rationalSubgroup F M, ∀ v, φ (jA (u * v) * k.val) = φ (jA v * k.val) := by
    intro u hu v
    rw [map_comp_apply_of_hom, map_comp_apply_of_hom]
    exact InducedInnerProductIntegrable.form_rational_mul hφ.1 hu v k.val
  change ‖Λ SR Tp φ (jA m.val * k.val)‖ ≤ _
  rw [fam.relativeTruncation_eq_truncation_leviSlice J D hK hρ hSR Tp hφ.2.1.1 hφ.1 DL hρL,
    ← he, Idempotence.truncation_rational_mul hL hiL hνL DL hKL hρL Tp _ hinv a.2]
  simpa only [map_one, one_mul, Nat.cast_zero, neg_zero, Real.rpow_zero, mul_one] using
    hB () k y hy hyN

end

/-- Relative truncation gives a bounded square integrable boundary on every standard Levi. -/
theorem truncatedBoundary : TruncatedBoundaryStatement := by
  intro F _ _ G _ _ _ fam J D K hmax hK hKP hρ N d rho hsmooth hrho
  obtain ⟨c, hc⟩ := exists_boundary_bound fam J D hK hρ hmax hKP rho hsmooth hrho
  refine ⟨c, fun SR hSR Tp hTp φ hφ => ?_⟩
  have hm := boundary_measurable fam J D hK hρ hSR Tp hφ
  obtain ⟨B, hB⟩ := hc SR hSR Tp hTp φ hφ
  refine ⟨hm, ⟨B, hB⟩, ?_, relativeTruncation_eq_of_isCuspidalAlong fam J D hK hρ hSR Tp hφ⟩
  let Γ := rationalNormOneSubgroup F (fam.M J)
  have hΓ := isDiscrete_rationalNormOneSubgroup F (fam.M J)
  let : IsFiniteMeasure (LeftCosetSpace.haarQuotientMeasure Γ hΓ) :=
    AdelicSiegelFactors.isFiniteMeasure_normOneRationalQuotientHaarMeasure_of_connectedReductive
      F (fam.M J) (fam.isCompatible J).levi.isConnectedReductive
  let : IsFiniteMeasure ((Measure.haar : Measure (normOneSubgroup F (fam.M J))).restrict
      (LeftCosetSpace.fundamentalDomain Γ hΓ)) := isFiniteMeasure_restrict.mpr
    (LeftCosetSpace.haar_fundamentalDomain_ne_top Γ hΓ)
  exact MemLp.of_bound hm.aestronglyMeasurable B (Filter.Eventually.of_forall hB)

end Langlands.Stabilization.Spectral
