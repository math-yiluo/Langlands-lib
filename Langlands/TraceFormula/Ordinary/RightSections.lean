import Langlands.TraceFormula.Ordinary.SectionFamily
import Langlands.Analysis.NormalizedAverageApproximation

/-! # Right invariance of the section action of a level test -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2200000

open CategoryTheory AlgebraicGeometry MeasureTheory Langlands.QuotientIntegration
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open scoped Classical CompactlySupported InnerProductSpace

namespace Langlands.TraceFormula.Ordinary

open CentralFibre

universe v w

namespace CentralLift

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- Right translation before central projection. -/
def rightTranslate (k : H) (f : C_c(H, ℂ)) : C_c(H, ℂ) where
  toFun x := f (x * k)
  continuous_toFun := f.continuous.comp (continuous_id.mul continuous_const)
  hasCompactSupport' := f.hasCompactSupport.comp_homeomorph (Homeomorph.mulRight k)

theorem project_right [MeasurableSpace H] [BorelSpace H] {Z : Subgroup H}
    (dz : Measure Z) (ζ : Z →* Circle) (k : H) (f : C_c(H, ℂ)) (x : H) :
    project dz ζ (rightTranslate k f) x = project dz ζ f (x * k) := by
  apply integral_congr_ae
  filter_upwards with z
  change f (z.val * x * k) * _ = f (z.val * (x * k)) * _
  rw [mul_assoc]

end CentralLift

namespace CentralDatum.Level

attribute [local instance] CentralDatum.invariant

open scoped CategoryTheory.MonObj

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] {A : CentralDatum F G} (L : A.Level)

local notation "H" => normOneSubgroup F G

theorem compact_outsideInclusion : IsCompact (L.outsideInclusion.range : Set H) := by
  let : CompactSpace L.K := isCompact_iff_compactSpace.mp L.compact
  exact isCompact_range (show Continuous L.outsideInclusion from
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)

theorem adelic_right (f : L.space) (k : L.K) (x : H) :
    (L.adelic f).val (ofNormOne A.Z (x * L.outsideInclusion k)) =
      (L.adelic f).val (ofNormOne A.Z x) := by
  have hk : atPlaces F G L.V k.val.val = 1 := k.val.property
  have hw : awayPart F G L.V (x.val * k.val.val) = awayPart F G L.V x.val * k.val := by
    have hm := congrArg Prod.snd ((placesDecomposition F G L.V).symm.map_mul x.val k.val.val)
    have e : awayPart F G L.V k.val.val = k.val := by
      apply Subtype.ext
      change (ofPlaces F G L.V (atPlaces F G L.V k.val.val))⁻¹ * k.val.val = k.val.val
      rw [hk, map_one, inv_one, one_mul]
    exact hm.trans (congrArg (awayPart F G L.V x.val * ·) e)
  rw [adelic_apply, extend_apply, extend_apply]
  have hu := isBiInvariant_awayUnit (ζ := A.ζ.comp (awayInclusion L.V A.Z))
    (awayCenter_central L.V A.Z A.central) L.unramified 1 L.K.one_mem k.val k.property
    (awayPart F G L.V x.val)
  rw [one_mul] at hu
  simp only [ofNormOne, outsideInclusion, MonoidHom.coe_mk, OneHom.coe_mk,
    Subgroup.coe_mul, map_mul, hk, mul_one, hw, hu]

theorem project_lift_right (f : L.space) (k : L.K) (x : H) :
    CentralLift.project A.dz (A.ζ.comp (inclusion A.Z)) (L.lift f).val (x * L.outsideInclusion k) =
      CentralLift.project A.dz (A.ζ.comp (inclusion A.Z)) (L.lift f).val x := by
  rw [← project_normOne, ← project_normOne, ← A.project_apply (L.lift f), L.project_lift]
  exact L.adelic_right f k x

end CentralDatum.Level

namespace InducingSections

variable {M H : Type} [Group M] [Group H] [TopologicalSpace M] [TopologicalSpace H]
  {i : M →* H} {π : UnitaryClass.{0,w} M} (R : InducingSections.{v,w} i π)
  [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [SecondCountableTopology H]
  [MeasurableSpace H] [BorelSpace H] (dg : Measure H) [dg.IsHaarMeasure]
  {Z : Subgroup H} (dz : Measure Z) [Measure.IsMulRightInvariant dz]
  (ζ : Z →* Circle) [MeasurableSpace (LeftQuotient Z)] {dq : Measure (LeftQuotient Z)}

theorem action_right (hZ : Z ≤ Subgroup.center H) (hχ : ∀ z : Z, ∀ v, R.ρ z.val v = (ζ z : ℂ) • v)
    (hq : IsCompatible Z dg dz dq) (f : C_c(H, ℂ)) (K : Subgroup H) (hK : IsCompact (K : Set H))
    (k : H) (hk : k ∈ K) (he : ∀ x, CentralLift.project dz ζ f (x * k) = CentralLift.project dz ζ f x)
    (v : R.E) : R.action dg f (R.ρ k v) = R.action dg f v := by
  have hp : CentralLift.project dz ζ (CentralLift.rightTranslate k f) = CentralLift.project dz ζ f :=
    funext fun x => (CentralLift.project_right dz ζ k f x).trans (he x)
  have hm : MeasurePreserving (Homeomorph.mulRight k) dg dg :=
    ⟨(Homeomorph.mulRight k).measurable,
      Langlands.Analysis.NormalizedAverage.map_mul_right_eq_self_of_isCompact dg K hK hk⟩
  calc
    _ = R.action dg (CentralLift.rightTranslate k f) (R.ρ k v) := by
      rw [R.action_eq dg dz ζ hZ hχ hq hp]
    _ = _ := by
      rw [action_apply, action_apply, ← hm.integral_comp (Homeomorph.mulRight k).measurableEmbedding
        (fun x => f x • R.ρ x v)]
      apply integral_congr_ae
      filter_upwards with x
      change f (x * k) • R.ρ x (R.ρ k v) = f (x * k) • R.ρ (x * k) v
      rw [map_mul R.ρ]
      rfl

end InducingSections

namespace LeviInputs.Level.SectionFamily

attribute [local instance] GlobalInput.affineHom GlobalInput.affine GlobalInput.finiteType
  DiscreteComponent.haar CentralDatum.invariant

variable {F : Type} [Field F] [NumberField F] {S : LeviSystem F} {B : LeviInputs S}
  {L : B.Level} [∀ M, MeasurableSpace (L.Rep.{0} M)] {P : L.InducingFamilies.{0}}
  {t : ℝ} {C : GlobalLabels.{w} P t} {N : S.Levi} (A : SectionFamily.{v,w} C N)
  (M : S.Levi) (h : M ≤ N) (σ : (C.component M).support t) (η : L.RelativeTwists h)
  (f : L.Tests N) (k : (L.atLevi N).K)

theorem fixed_right (v : (A.selected M h σ η).E) :
    (A.system.atLevel M h σ η).action f
      ((A.selected M h σ η).ρ ((L.atLevi N).outsideInclusion k) v) =
      (A.system.atLevel M h σ η).action f v := by
  let : LocallyCompactSpace (normOneSubgroup F (B.group N).G) :=
    (isClosed_normOneSubgroup F (B.group N).G).locallyCompactSpace
  have hq : ∃ (_ : MeasurableSpace (LeftQuotient (kernel (B.group N).A.Z)))
      (dq : Measure (LeftQuotient (kernel (B.group N).A.Z))),
      IsCompatible (kernel (B.group N).A.Z) (C.component N).dg (B.group N).A.dz dq := by
    rw [← C.central N]
    exact ⟨(C.component N).quotientMeasurable, (C.component N).dbar, (C.component N).compatible⟩
  obtain ⟨inst, dq, hdq⟩ := hq
  exact (A.selected M h σ η).action_right (C.component N).dg (B.group N).A.dz
    (B.group N).A.onKernel (B.group N).A.central_kernel (A.selected_central M h σ η) hdq
    ((L.atLevi N).lift f).val _ (L.atLevi N).compact_outsideInclusion _ ⟨k, rfl⟩
    ((L.atLevi N).project_lift_right f k) v

theorem fixed_adjoint (v : (A.selected M h σ η).E) :
    (A.selected M h σ η).ρ ((L.atLevi N).outsideInclusion k)
      (((A.system.atLevel M h σ η).action f).adjoint v) =
      ((A.system.atLevel M h σ η).action f).adjoint v := by
  let R := A.selected M h σ η
  let g := (L.atLevi N).outsideInclusion k
  let T := (A.system.atLevel M h σ η).action f
  apply ext_inner_left ℂ
  intro u
  have hu : R.ρ g (R.ρ g⁻¹ u) = u := by
    rw [← Module.End.mul_apply, ← map_mul R.ρ, mul_inv_cancel, map_one]
    rfl
  calc
    _ = ⟪R.ρ g⁻¹ u, T.adjoint v⟫_ℂ := by
      have hi := (R.isometry g).inner_map_map (R.ρ g⁻¹ u) (T.adjoint v)
      change ⟪R.ρ g (R.ρ g⁻¹ u), R.ρ g (T.adjoint v)⟫_ℂ = _ at hi
      rw [hu] at hi
      exact hi
    _ = ⟪u, T.adjoint v⟫_ℂ := by
      refine (T.adjoint_inner_right (R.ρ g⁻¹ u) v).trans
        (Eq.trans ?_ (T.adjoint_inner_right u v).symm)
      have he := A.fixed_right M h σ η f k⁻¹ u
      rw [map_inv] at he
      exact congrArg (fun y => ⟪y, v⟫_ℂ) he

end LeviInputs.Level.SectionFamily
end Langlands.TraceFormula.Ordinary
