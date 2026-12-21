import Langlands.TraceFormula.Ordinary.BasicDistribution
import Langlands.TraceFormula.Ordinary.RadiusAverage
import Langlands.TraceFormula.Ordinary.Radius

/-! # Radii on the norm-one Hecke space and central projection -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2500

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj CompactlySupported
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.QuotientIntegration

namespace Langlands.TraceFormula.Ordinary.TestCompacts

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] (D : TestCompacts F G) {d : ℕ}
  (hd : SmoothOfRelativeDimension d G.X.hom) (C : ArchCartanFrame F G hd)
  {X : Type*} (ν : X → TwistedDiscrete.CanonicalInfinitesimalCharacter F G hd)
  (J : X → D.normOne →ₗ[ℂ] ℂ)

/-- The radius fibre of the cuspidal labels, with the norm fixed by `C`. -/
abbrev radiusFibre (t : ℝ) :=
  (fun χ => infinitesimalRadius F G hd C (ν χ)) ⁻¹' ({t} : Set ℝ)

/-- The sum over a single radius fibre in (3.1), before central projection. -/
def radiusJ (t : ℝ) (f : D.normOne) : ℂ :=
  ∑' χ : radiusFibre hd C ν t, J χ.val f

theorem radiusJ_neg {t : ℝ} (ht : t < 0) (f : D.normOne) : D.radiusJ hd C ν J t f = 0 := by
  have : IsEmpty (radiusFibre hd C ν t) := ⟨fun χ => by
    have he : infinitesimalRadius F G hd C (ν χ.val) = t := χ.property
    exact (not_lt_of_ge (infinitesimalRadius_nonneg F G hd C (ν χ.val))) (he.trans_lt ht)⟩
  exact tsum_empty

/-- Bundling one radius only requires summability at this radius. -/
def radiusJLinear (t : ℝ) (h : ∀ f : D.normOne, Summable fun χ : radiusFibre hd C ν t =>
    J χ.val f) : D.normOne →ₗ[ℂ] ℂ where
  toFun := D.radiusJ hd C ν J t
  map_add' f g := by
    simp only [radiusJ, map_add]
    exact (h f).tsum_add (h g)
  map_smul' c f := by simp only [radiusJ, map_smul, smul_eq_mul, tsum_mul_left, RingHom.id_apply]

/-- Rational periodicity of the individual terms passes to each fibre. -/
theorem radiusJ_congr {f g : D.normOne} (he : ∀ χ, J χ f = J χ g) (t : ℝ) :
    D.radiusJ hd C ν J t f = D.radiusJ hd C ν J t g := by
  unfold radiusJ
  exact tsum_congr fun χ => he χ.val

variable [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (T : Truncation.Data F G)

/-- Regroup the original cuspidal sum, with no expansion of its terms into integrals. -/
theorem hasSum_radiusJ (f : D.normOne) (h : HasSum (fun χ => J χ f) (T.normOneJ f.val)) :
    HasSum (fun t => D.radiusJ hd C ν J t f) (T.normOneJ f.val) :=
  h.tsum_fiberwise (fun χ => infinitesimalRadius F G hd C (ν χ))

variable (Z₀ : Subgroup (AdelicGroupPoints F G)) (hZ : Z₀ ≤ Subgroup.center _)
  (Γ : Subgroup (CentralFibre.kernel Z₀)) [MeasurableSpace (LeftQuotient Γ)]
  (dq : Measure (LeftQuotient Γ)) (ζ : Z₀ →* Circle)

/-- The orbit in the range of restriction of ambient Hecke functions. -/
def centralTranslate (z : CentralFibre.kernel Z₀) : D.normOne →ₗ[ℂ] D.normOne :=
  D.translate hd z.val (fun x => (Subgroup.mem_center_iff.mp (hZ z.property) x).symm)

/-- Central projection of the radius sum, evaluated on a chosen lift. -/
def projectedJAt (t : ℝ) (f : D.normOne) : ℂ :=
  CentralProjection.average Γ dq (ζ.comp (CentralFibre.inclusion Z₀))
    (fun z => D.radiusJ hd C ν J t (D.centralTranslate hd Z₀ hZ z f))

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
theorem projectedJAt_neg {t : ℝ} (ht : t < 0) (f : D.normOne) :
    D.projectedJAt hd C ν J Z₀ hZ Γ dq ζ t f = 0 := by
  simp [projectedJAt, CentralProjection.average, radiusJ_neg _ _ _ _ _ ht]

variable [CompactSpace (LeftQuotient Γ)] [BorelSpace (LeftQuotient Γ)] [IsFiniteMeasure dq]
  {E : Type*} [AddCommGroup E] [Module ℝ E] [UniformSpace E]
  [IsUniformAddGroup E] [ContinuousSMul ℝ E] [BarrelledSpace ℝ E]

/-- Central projection of (3.1). The test orbit is realized in a barrelled
space with continuous linear forms giving the radius and geometric values.
Only the outer series in `t` is used in this exchange. -/
theorem hasSum_projectedJAt (cζ : Continuous ζ) (hζ : ∀ b : Γ,
    ζ (CentralFibre.inclusion Z₀ b.val) = 1)
    (f : D.normOne) (u : CentralFibre.kernel Z₀ → E) (hu : Continuous u)
    (B : ℝ → E →L[ℝ] ℂ) (A : E →L[ℝ] ℂ) (hs : ∀ x, HasSum (fun t => B t x) (A x))
    (hB : ∀ t z, B t (u z) = D.radiusJ hd C ν J t (D.centralTranslate hd Z₀ hZ z f))
    (hA : ∀ z, A (u z) = T.normOneJ (D.centralTranslate hd Z₀ hZ z f).val)
    (hΓ : ∀ t, ∀ b : Γ, ∀ z, D.radiusJ hd C ν J t (D.centralTranslate hd Z₀ hZ (b.val * z) f) =
      D.radiusJ hd C ν J t (D.centralTranslate hd Z₀ hZ z f)) :
    HasSum (fun t => D.projectedJAt hd C ν J Z₀ hZ Γ dq ζ t f) (T.projectedJ Z₀ Γ dq ζ f.val) := by
  have hinv (t : ℝ) (b : Γ) (z : CentralFibre.kernel Z₀) :
      B t (u (b.val * z)) = B t (u z) := by rw [hB, hB, hΓ]
  have hc : Continuous (ζ.comp (CentralFibre.inclusion Z₀)) :=
    cζ.comp (show Continuous fun z : CentralFibre.kernel Z₀ =>
      (⟨z.val.val, z.property⟩ : Z₀) from by fun_prop)
  have he := CentralProjection.hasSum_average Γ u hu B A hs hinv dq _ hc hζ
  simp only [hA, hB] at he
  exact he

end Langlands.TraceFormula.Ordinary.TestCompacts
