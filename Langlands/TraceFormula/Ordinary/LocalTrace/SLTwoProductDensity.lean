import Langlands.TraceFormula.Ordinary.LocalTrace.HeckeTensorSpan
import Langlands.TraceFormula.Ordinary.LocalTrace.SLTwoProductVolume

/-! # Density of central Hecke tensors on two copies of SL₂ -/

noncomputable section

open Matrix MeasureTheory Langlands.HarishChandraSchwartz
open scoped Pointwise

namespace Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer

attribute [local instance] locallyCompact_group totallyDisconnected_group

variable {F : Type*} [NontriviallyNormedField F] [IsUltrametricDist F] [LocallyCompactSpace F]
  (π : Uniformizer F) {ω : Hecke.SmoothUnitaryCharacter (Subgroup.center (SpecialLinearGroup (Fin 2) F))}
local notation "G" => SpecialLinearGroup (Fin 2) F
local notation "Z" => Subgroup.center G
local notation "H" => NonarchimedeanHecke Z ω
local notation "P" => π.ProductSchwartz (Hecke.SmoothUnitaryCharacter.toMonoidHom ω)
local notation "W" => smoothProdCharacter ω (smoothInvCharacter ω)

omit [LocallyCompactSpace F] in
private theorem cartanLevel_central_mul {z : G} (hz : z ∈ Z) (x : G) :
    π.cartanLevel (z * x) = π.cartanLevel x := by
  simpa using π.cartanLevel_integral (center_le_integral hz) (integral F).one_mem x

/-- Inclusion of central product Hecke functions in the two-copy Cartan model. -/
def productHeckeInclusion : NonarchimedeanHecke ((Z).prod Z) W →ₗ[ℂ] P :=
  NonarchimedeanHecke.toCentralSchwartz (ω := W) (by rw [Subgroup.center_prod])
    ((π.continuous_cartanWeight.comp continuous_fst).mul
      (π.continuous_cartanWeight.comp continuous_snd)) π.productWeight_pos
    ((π.continuous_cartanLength.comp continuous_fst).add
      (π.continuous_cartanLength.comp continuous_snd)) π.productLength_nonneg
    (fun z x => by
      simp only [productWeight, cartanWeight, Prod.fst_mul, Prod.snd_mul,
        π.cartanLevel_central_mul z.property.1, π.cartanLevel_central_mul z.property.2])
    (fun z x => by
      simp only [productLength, cartanLength, Prod.fst_mul, Prod.snd_mul,
        π.cartanLevel_central_mul z.property.1, π.cartanLevel_central_mul z.property.2])

theorem productHeckeInclusion_apply (f : NonarchimedeanHecke ((Z).prod Z) W) (x : G × G) :
    π.productHeckeInclusion f x = f x := rfl

theorem continuous_productHeckeInclusion : Continuous (π.productHeckeInclusion (ω := ω)) :=
  NonarchimedeanHecke.continuous_toCentralSchwartz _ _ _ _ _ _ _

theorem productHecke_dense : DenseRange (π.productHeckeInclusion (ω := ω)) := by
  apply NonarchimedeanHecke.denseRange_toCentralSchwartz _ _ _ _ _ _ _
    (compactOpenProd compactIntegral compactIntegral)
  · intro u hu v hv x
    change u.1 ∈ integral F ∧ u.2 ∈ integral F at hu
    change v.1 ∈ integral F ∧ v.2 ∈ integral F at hv
    simp only [productLength, cartanLength, Prod.fst_mul, Prod.snd_mul,
      π.cartanLevel_integral hu.1 hv.1, π.cartanLevel_integral hu.2 hv.2]
  · intro N
    refine ⟨π.cartanBall ⌈N⌉₊ ×ˢ π.cartanBall ⌈N⌉₊,
      (π.isCompact_cartanBall _).prod (π.isCompact_cartanBall _), ?_⟩
    intro x hx
    have hl : π.cartanLength x.1 + π.cartanLength x.2 ≤ (⌈N⌉₊ : ℝ) := le_trans hx (Nat.le_ceil N)
    have h₁ : (π.cartanLevel x.1 : ℝ) ≤ (⌈N⌉₊ : ℝ) :=
      le_trans (le_add_of_nonneg_right (π.cartanLength_nonneg x.2)) hl
    have h₂ : (π.cartanLevel x.2 : ℝ) ≤ (⌈N⌉₊ : ℝ) :=
      le_trans (le_add_of_nonneg_left (π.cartanLength_nonneg x.1)) hl
    exact ⟨1, ((Z).prod Z).one_mem, x, ⟨π.cartanLevel_le.mp (by exact_mod_cast h₁),
      π.cartanLevel_le.mp (by exact_mod_cast h₂)⟩, one_mul _⟩

/-- The two-copy test associated to a pair of single-copy central Hecke tests. -/
def heckePair (f g : H) : P :=
  π.schwartzTensor (π.groupHeckeInclusion f) (π.groupHeckeInclusion g)

theorem dense_of_heckePair (S : Submodule ℂ P) (hs : ∀ f g : H, π.heckePair f g ∈ S) :
    Dense (S : Set P) := by
  refine Dense.mono ?_ (π.productHecke_dense (ω := ω))
  rintro _ ⟨h,rfl⟩
  let L := π.productHeckeInclusion (ω := ω) ∘ₗ
    NonarchimedeanHecke.equivCentralCharacterTest.symm.toLinearMap
  exact mem_of_heckeTensorConj_mem le_rfl (S.comap L) (fun f g => hs f g) h

/-- The linear span of conjugated Hecke tensors is dense in the full product space. -/
theorem dense_span_heckePair :
    Dense (Submodule.span ℂ (Set.range (fun p : H × H => π.heckePair p.1 p.2)) : Set P) := by
  apply π.dense_of_heckePair
  intro f g
  apply Submodule.subset_span
  exact ⟨(f,g),rfl⟩

theorem eq_of_heckePair {J K : P →L[ℂ] ℂ} (he : ∀ f g : H, J (π.heckePair f g) = K (π.heckePair f g)) :
    J = K := by
  let S := LinearMap.ker (J - K).toLinearMap
  have hd := π.dense_of_heckePair S (fun f g => show J _ - K _ = 0 from sub_eq_zero.mpr (he f g))
  have hs : IsClosed (S : Set P) := (J - K).isClosed_ker
  apply ContinuousLinearMap.ext
  intro h
  have hz := hd h
  rw [hs.closure_eq] at hz
  exact sub_eq_zero.mp (show J h - K h = 0 from hz)

variable [MeasurableSpace (SpecialLinearGroup (Fin 2) F)] [BorelSpace (SpecialLinearGroup (Fin 2) F)]
  (dg : Measure (SpecialLinearGroup (Fin 2) F)) [dg.IsHaarMeasure]
  (dt : Measure (diagonal F)) [dt.IsHaarMeasure] (ht : dt {t | ‖t.val.val 0 0‖ = 1} = 1)
  (dq : Measure (SpecialLinearGroup (Fin 2) F ⧸ diagonal F)) (hw : IsWeilQuotient F dg dt dq)
local notation "da" => (ENNReal.ofReal (π.step)⁻¹ • (volume : Measure ℝ))
local notation "ν" => dg.map (QuotientGroup.mk (s := Z))

/-- The corrected volume formula on Hecke pairs determines the full distribution. -/
theorem productDistribution_of_heckePair {J : P →L[ℂ] ℂ}
    (he : ∀ a b : H, J (π.heckePair a b) = volumeGeometricSide F da dg dt dq a b) :
    J = π.productDistribution dg dt ht dq hw := by
  apply π.eq_of_heckePair
  intro a b
  rw [he, heckePair, productDistribution_tensor,
    π.schwartzDistribution_eq_volumeGeometricSide dg dt ht dq hw]
  rfl

include ht hw in
theorem existsUnique_productDistribution :
    ∃! J : P →L[ℂ] ℂ, ∀ a b : H, J (π.heckePair a b) = volumeGeometricSide F da dg dt dq a b := by
  refine ⟨π.productDistribution dg dt ht dq hw, ?_, fun _ he =>
    π.productDistribution_of_heckePair dg dt ht dq hw he⟩
  intro a b
  rw [heckePair, productDistribution_tensor,
    π.schwartzDistribution_eq_volumeGeometricSide dg dt ht dq hw]
  rfl

/-- On Hecke pairs, a prescribed choice of the kernel constant determines the
preliminary functional when the lattice constant is unique. -/
theorem productConstant_of_heckePair
    (hU : UniqueConstantTerm (lattice F) (regionFilter (lattice F) root 1))
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 2) {J : P →L[ℂ] ℂ}
    (he : ∀ a b : H, J (π.heckePair a b) =
      localDistribution ν ν (SLTwo.truncationData F) (lattice F) root δ a b) :
    J = π.productConstant dg dt ht dq hw := by
  apply π.eq_of_heckePair
  intro a b
  rw [he, heckePair, productConstant_tensor]
  exact π.localDistribution_eq dg dt ht dq hw hU
    (π.groupHeckeInclusion a,π.groupHeckeInclusion b) hδ hδ'

end Langlands.TraceFormula.Ordinary.LocalTrace.SLTwo.Uniformizer
