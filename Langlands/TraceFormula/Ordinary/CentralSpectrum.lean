import Langlands.TraceFormula.Ordinary.RadiusDistribution

/-! # Selecting cuspidal labels by their central character -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2500

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.QuotientIntegration

namespace Langlands.TraceFormula.Ordinary

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] (D : TestCompacts F G) (Z₀ : Subgroup (AdelicGroupPoints F G))
  (Γ : Subgroup (CentralFibre.kernel Z₀)) (dz : Measure (CentralFibre.kernel Z₀))
  (X : Type*)

/-- A family of terms on norm-one Hecke functions, each factoring through
the projection for its own central character on the height kernel. -/
structure CentralSeries where
  J : X → D.normOne →ₗ[ℂ] ℂ
  χ : X → CentralFibre.kernel Z₀ →* Circle
  continuous : ∀ i, Continuous (χ i)
  trivial : ∀ i, ∀ b : Γ, χ i b.val = 1
  descends : ∀ i, ∀ f g : D.normOne, CentralLift.project dz (χ i) f.val =
    CentralLift.project dz (χ i) g.val → J i f = J i g

namespace CentralSeries

variable {D Z₀ Γ dz X} (P : CentralSeries D Z₀ Γ dz X) (ζ : Z₀ →* Circle)

/-- Kill the labels having the wrong central character. -/
def selected : X → D.normOne →ₗ[ℂ] ℂ :=
  {i | P.χ i = ζ.comp (CentralFibre.inclusion Z₀)}.indicator P.J

theorem selected_apply (f : D.normOne) :
    (fun i => P.selected ζ i f) =
      {i | P.χ i = ζ.comp (CentralFibre.inclusion Z₀)}.indicator (fun i => P.J i f) := by
  funext i
  by_cases hi : P.χ i = ζ.comp (CentralFibre.inclusion Z₀) <;> simp [selected, Set.indicator, hi]

theorem summable_selected (f : D.normOne) (h : Summable (fun i => P.J i f)) :
    Summable (fun i => P.selected ζ i f) := by
  rw [selected_apply, ← summable_subtype_iff_indicator]
  exact h.subtype _

variable [Measure.IsMulRightInvariant dz]

theorem selected_congr {f g : D.normOne}
    (he : CentralFibre.project Z₀ dz ζ f.val = CentralFibre.project Z₀ dz ζ g.val) (i : X) :
    P.selected ζ i f = P.selected ζ i g := by
  by_cases hi : P.χ i = ζ.comp (CentralFibre.inclusion Z₀)
  · simp only [selected, Set.indicator, Set.mem_ofPred_eq, hi, ite_true]
    apply P.descends
    rw [hi]
    exact (CentralFibre.project_eq_iff Z₀ dz ζ _ _).mp he
  · simp [selected, Set.indicator, hi]

variable {d : ℕ} (hd : SmoothOfRelativeDimension d G.X.hom) (hZ : Z₀ ≤ Subgroup.center _)

/-- Covariance follows from fibre factorization and the character law for
the integral over the central kernel. -/
theorem translate (i : X) (z : CentralFibre.kernel Z₀) (f : D.normOne) :
    P.J i (D.centralTranslate hd Z₀ hZ z f) = (P.χ i z : ℂ)⁻¹ * P.J i f := by
  rw [← smul_eq_mul, ← map_smul]
  apply P.descends
  funext x
  have hc (u : CentralFibre.kernel Z₀) : Commute z.val u.val :=
    Subtype.ext ((Subgroup.mem_center_iff.mp (hZ z.property) u.val.val).symm)
  calc
    _ = CentralLift.project dz (P.χ i) f.val (z.val * x) := by
      unfold CentralLift.project
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      change f.val (z.val * (u.val * x)) * _ = f.val (u.val * (z.val * x)) * _
      rw [← mul_assoc, (hc u).eq, mul_assoc]
    _ = _ := by
      rw [CentralLift.project_mul]
      unfold CentralLift.project
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      change _ = ((P.χ i z : ℂ)⁻¹ * f.val (u.val * x)) * _
      rw [mul_assoc]

variable [MeasurableSpace (LeftQuotient Γ)] [BorelSpace (LeftQuotient Γ)]
  (dq : Measure (LeftQuotient Γ)) [IsProbabilityMeasure dq]
  (hμ : ∀ z, MeasurePreserving (rightTranslate Γ z) dq dq)
  (cζ : Continuous ζ) (hζ : ∀ b : Γ, ζ (CentralFibre.inclusion Z₀ b.val) = 1)

include hμ cζ hζ in
theorem average_sum (s : Set X) (f : D.normOne) (h : Summable fun i : s => P.J i.val f) :
    CentralProjection.average Γ dq (ζ.comp (CentralFibre.inclusion Z₀))
      (fun z => ∑' i : s, P.J i.val (D.centralTranslate hd Z₀ hZ z f)) =
    ∑' i : s, P.selected ζ i.val f := by
  have hc : Continuous (ζ.comp (CentralFibre.inclusion Z₀)) :=
    cζ.comp (show Continuous fun z : CentralFibre.kernel Z₀ =>
      (⟨z.val.val, z.property⟩ : Z₀) from by fun_prop)
  have he := (CentralProjection.average_eq_tsum Γ dq _ (fun i : s => P.χ i.val)
    (fun i : s => P.J i.val f) hμ hc hζ (fun i => P.continuous i.val)
    (fun i => P.trivial i.val) h.norm
    (fun z => ∑' i : s, P.J i.val (D.centralTranslate hd Z₀ hZ z f))
    (fun z => tsum_congr fun i => P.translate hd hZ i.val z f)).2
  refine he.trans ?_
  refine (tsum_subtype {i : s | P.χ i.val = ζ.comp (CentralFibre.inclusion Z₀)}
    (fun i : s => P.J i.val f)).trans ?_
  refine tsum_congr fun i => ?_
  by_cases hi : P.χ i.val = ζ.comp (CentralFibre.inclusion Z₀) <;>
    simp [selected, Set.indicator, hi]

variable (C : ArchCartanFrame F G hd)
  (ν : X → TwistedDiscrete.CanonicalInfinitesimalCharacter F G hd)

include hμ cζ hζ in
theorem projectedJAt_eq (t : ℝ) (f : D.normOne)
    (h : Summable fun i : TestCompacts.radiusFibre hd C ν t => P.J i.val f) :
    D.projectedJAt hd C ν P.J Z₀ hZ Γ dq ζ t f =
      D.radiusJ hd C ν (P.selected ζ) t f :=
  P.average_sum ζ hd hZ dq hμ cζ hζ _ f h

include hμ cζ hζ in
theorem projectedJAt_congr (t : ℝ) {f g : D.normOne}
    (hf : Summable fun i : TestCompacts.radiusFibre hd C ν t => P.J i.val f)
    (hg : Summable fun i : TestCompacts.radiusFibre hd C ν t => P.J i.val g)
    (he : CentralFibre.project Z₀ dz ζ f.val = CentralFibre.project Z₀ dz ζ g.val) :
    D.projectedJAt hd C ν P.J Z₀ hZ Γ dq ζ t f =
      D.projectedJAt hd C ν P.J Z₀ hZ Γ dq ζ t g := by
  rw [P.projectedJAt_eq ζ hd hZ dq hμ cζ hζ C ν t f hf,
    P.projectedJAt_eq ζ hd hZ dq hμ cζ hζ C ν t g hg]
  exact D.radiusJ_congr hd C ν _ (P.selected_congr ζ he) t

variable [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (T : Truncation.Data F G)
  (hJ : ∀ f : D.normOne, HasSum (fun i => P.J i f) (T.normOneJ f.val))

include hd hZ hμ cζ hζ hJ in
theorem projectedJ_eq (f : D.normOne) :
    T.projectedJ Z₀ Γ dq ζ f.val = ∑' i, P.selected ζ i f := by
  rw [T.projectedJ_translate D Z₀ Γ dq ζ hd hZ]
  have he (z : CentralFibre.kernel Z₀) :
      T.normOneJ (D.centralTranslate hd Z₀ hZ z f).val =
      ∑' i : (Set.univ : Set X), P.J i.val (D.centralTranslate hd Z₀ hZ z f) := by
    rw [tsum_subtype Set.univ (fun i => P.J i (D.centralTranslate hd Z₀ hZ z f)),
      Set.indicator_univ]
    exact (hJ _).tsum_eq.symm
  change CentralProjection.average Γ dq _ (fun z => T.normOneJ
    (D.centralTranslate hd Z₀ hZ z f).val) = _
  simp only [he]
  rw [P.average_sum ζ hd hZ dq hμ cζ hζ Set.univ f ((hJ f).summable.subtype _),
    tsum_subtype Set.univ (fun i => P.selected ζ i f), Set.indicator_univ]

include hd hZ hμ cζ hζ hJ in
theorem projectedJ_congr {f g : D.normOne}
    (he : CentralFibre.project Z₀ dz ζ f.val = CentralFibre.project Z₀ dz ζ g.val) :
    T.projectedJ Z₀ Γ dq ζ f.val = T.projectedJ Z₀ Γ dq ζ g.val := by
  rw [P.projectedJ_eq ζ hd hZ dq hμ cζ hζ T hJ,
    P.projectedJ_eq ζ hd hZ dq hμ cζ hζ T hJ]
  exact tsum_congr (P.selected_congr ζ he)

include hμ cζ hζ hJ in
theorem hasSum_projectedJAt (f : D.normOne) :
    HasSum (fun t => D.projectedJAt hd C ν P.J Z₀ hZ Γ dq ζ t f)
      (T.projectedJ Z₀ Γ dq ζ f.val) := by
  have he (t : ℝ) := P.projectedJAt_eq ζ hd hZ dq hμ cζ hζ C ν t f ((hJ f).summable.subtype _)
  simp only [he, P.projectedJ_eq ζ hd hZ dq hμ cζ hζ T hJ]
  exact (P.summable_selected ζ f (hJ f).summable).hasSum.tsum_fiberwise
    (fun i => infinitesimalRadius F G hd C (ν i))

end CentralSeries
end Langlands.TraceFormula.Ordinary
