import Langlands.Stabilization.TwistedElliptic.KappaOrbitalParts

/-! # Convergence of the κ-orbital integrals from the geometric parts

This file proves `KappaOrbitalReductionStatement`: the regularity of the
computed coset measures, the three geometric components of `Kappa.Geometry` and
the continuity of the pairing imply `KappaOrbitalStatement`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer

universe u

namespace Kappa

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G}

/-- A continuous compactly supported function pulls back along a proper map to a
continuous compactly supported function. -/
theorem comp_of_isProperMap {X : Type*} [TopologicalSpace X] {e : X → AdelicGroupPoints F G}
    (he : IsProperMap e) {g : Test G} (hg : Continuous g) (hs : HasCompactSupport g) :
    Continuous (g ∘ e) ∧ HasCompactSupport (g ∘ e) :=
  ⟨hg.comp he.continuous,
    (he.isCompact_preimage hs).of_isClosed_subset (isClosed_tsupport _)
      (tsupport_comp_subset_preimage g he.continuous)⟩

/-- If `Φ : Z × X → Y` is proper, then integrating a continuous compactly
supported function `g` on `Y` against a measure on `Z` that is finite on compact
sets gives a continuous compactly supported function `x ↦ ∫ z, g (Φ (z, x))` on
`X`. -/
theorem integral_comp_of_isProperMap {Z X Y : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    [OpensMeasurableSpace Z] [TopologicalSpace X] [T2Space X] [FirstCountableTopology X]
    [TopologicalSpace Y] {Φ : Z × X → Y} (hΦ : IsProperMap Φ) (dm : Measure Z)
    [IsFiniteMeasureOnCompacts dm] {g : Y → ℂ} (hg : Continuous g) (hs : HasCompactSupport g) :
    Continuous (fun x => ∫ z, g (Φ (z, x)) ∂dm) ∧
      HasCompactSupport (fun x => ∫ z, g (Φ (z, x)) ∂dm) := by
  have hK : IsCompact (Φ ⁻¹' tsupport g) := hΦ.isCompact_preimage hs
  have hS : IsCompact (Prod.fst '' (Φ ⁻¹' tsupport g)) := hK.image continuous_fst
  have hT : IsCompact (Prod.snd '' (Φ ⁻¹' tsupport g)) := hK.image continuous_snd
  have hzero : ∀ (z : Z) (x : X), (z, x) ∉ Φ ⁻¹' tsupport g → g (Φ (z, x)) = 0 :=
    fun z x h => image_eq_zero_of_notMem_tsupport h
  have hcont : ∀ x : X, Continuous fun z : Z => g (Φ (z, x)) :=
    fun x => hg.comp (hΦ.continuous.comp (continuous_id.prodMk continuous_const))
  refine ⟨?_, HasCompactSupport.intro hT fun x hx => ?_⟩
  · have hrw : (fun x => ∫ z, g (Φ (z, x)) ∂dm) =
        fun x => ∫ z in Prod.fst '' (Φ ⁻¹' tsupport g), g (Φ (z, x)) ∂dm := by
      funext x
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
      exact hzero z x fun h => hz ⟨(z, x), h, rfl⟩
    rw [hrw]
    obtain ⟨C, hC⟩ := hg.bounded_above_of_compact_support hs
    have : IsFiniteMeasure (dm.restrict (Prod.fst '' (Φ ⁻¹' tsupport g))) :=
      isFiniteMeasure_restrict.mpr hS.measure_lt_top.ne
    refine continuous_iff_continuousAt.mpr fun x₀ => ?_
    refine continuousAt_of_dominated (bound := fun _ => C)
      (Eventually.of_forall fun x => (hcont x).aestronglyMeasurable)
      (Eventually.of_forall fun x => ae_of_all _ fun z => hC _)
      (integrable_const C) (ae_of_all _ fun z => ?_)
    exact (hg.comp (hΦ.continuous.comp (continuous_const.prodMk continuous_id))).continuousAt
  · have : (fun z : Z => g (Φ (z, x))) = fun _ => 0 :=
      funext fun z => hzero z x fun h => hx ⟨(z, x), h, rfl⟩
    simp only [this, integral_zero]

/-- If `(z, x) ↦ z * e x` is proper on the product of the positive θ-fixed split
centre with `X`, the average of a continuous compactly supported function over
the centre, pulled back along `e`, is continuous and compactly supported. -/
theorem fixedAverage_comp {X : Type*} [TopologicalSpace X] [T2Space X]
    [FirstCountableTopology X] {e : X → AdelicGroupPoints F G}
    (hΦ : IsProperMap (fun t : positiveTwistedCentre θ × X => t.1.val * e t.2))
    (dz : Measure (positiveTwistedCentre θ)) [IsFiniteMeasureOnCompacts dz]
    {g : Test G} (hg : Continuous g) (hs : HasCompactSupport g) :
    Continuous (fixedAverage dz g ∘ e) ∧ HasCompactSupport (fixedAverage dz g ∘ e) :=
  integral_comp_of_isProperMap hΦ dz hg hs

end Kappa

open Kappa

/-- The geometric parts and the regularity of the coset measures imply
`KappaOrbitalStatement`. -/
theorem kappaOrbital_of_parts : KappaOrbitalReductionStatement.{u} := by
  intro hm he hc hs hp F _ _ G hG θ h1 hr p dx hdx
  have hreg : dx.Regular := ((hm hG θ p.val p.property.1).2 dx hdx).1
  have hgeo : Geometry p dx :=
    ⟨he hG θ h1 hr p dx hdx, hc hG θ h1 hr p dx hdx, hs hG θ h1 hr p dx hdx⟩
  let := dx.topology
  have : T2Space (Space p) := hreg.1
  have : SecondCountableTopology (Space p) := hreg.2.2.1
  refine ⟨hgeo, fun R κ => ⟨hp hG θ h1 hr p dx hdx R κ, fun f hf => ?_⟩⟩
  have hfc : Continuous f := hf.1.1
  have hfs : HasCompactSupport f := hf.2.1
  have hpb := comp_of_isProperMap hgeo.1 hfc hfs
  refine ⟨good_of_pullback p R dx κ f hreg hgeo (hp hG θ h1 hr p dx hdx R κ) hpb.1 hpb.2,
    fun dz hdz => ?_⟩
  have : dz.IsHaarMeasure := hdz.1
  have hav := fixedAverage_comp hgeo.2.1 dz hfc hfs
  exact good_of_pullback p R dx κ (fixedAverage dz f) hreg hgeo
    (hp hG θ h1 hr p dx hdx R κ) hav.1 hav.2

end Langlands.Stabilization.TwistedElliptic
