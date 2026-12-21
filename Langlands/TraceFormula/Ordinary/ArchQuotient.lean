import Langlands.TraceFormula.Ordinary.ArchNormOne
import Langlands.Representation.RealReductive.IwasawaCoordinatesExist
import Langlands.Representation.RealReductive.SphericalXiCoordinates

/-! # Archimedean Schwartz models without a choice of Iwasawa coordinates -/

noncomputable section

open Function Langlands.RealReductive Langlands.HarishChandraSchwartz
open scoped NNReal

set_option autoImplicit false

namespace Langlands.TraceFormula.Ordinary

open Arch RealReductiveGroup

universe u v w t

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G) (Z : Subgroup G) (ζ : Z →* Circle)
  {B : Type w} [Ring B] [Algebra ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace B] [IsModuleTopology ℝ B]
  {Q : Type t} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q]
  (π : G →* Q) (S : RealReductiveGroup B Q)

/-- Use the quotient realization alone to specify both the carrier and topology. -/
def archSchwartzOf : TestModel G :=
  archSchwartz R Z ζ π (Classical.choice S.nonempty_iwasawaCoordinates)

theorem archSchwartzOf_eq (d : S.IwasawaCoordinates) :
    archSchwartzOf R Z ζ π S = archSchwartz R Z ζ π d := by
  have e : sphericalXi (Classical.choice S.nonempty_iwasawaCoordinates) = sphericalXi d :=
    funext (sphericalXi_eq_of_iwasawaCoordinates _ _)
  unfold archSchwartzOf archSchwartz
  rw [e]

section Evaluation

variable {S} (d : S.IwasawaCoordinates)

/-- Evaluation of a mixed invariant derivative at one point. -/
def archDerivativeAt (p : Words R) (g : G) :
    (archSchwartz R Z ζ π d).Tests →ₗ[ℂ] ℂ :=
  (LinearMap.proj g).comp ((smooth R).subtype.comp ((mixed R p).comp
    (asSmooth R Z ζ (sphericalXi d ∘ π) (S.cartanLength ∘ π))))

theorem continuous_archDerivativeAt (p : Words R) (g : G) :
    Continuous (archDerivativeAt R Z ζ π d p g) := by
  refine WithSeminorms.continuous_of_continuous_comp (norm_withSeminorms ℂ ℂ) _ fun _ => ?_
  let q := archSchwartzSeminorms R Z ζ π d (p, 0)
  have hq : Continuous q := (archSchwartz_withSeminorms R Z ζ π d).continuous_seminorm _
  refine Seminorm.continuous_of_le (q := (sphericalXi d (π g)).toNNReal • q)
    (by rw [FunLike.coe_smul]; exact hq.const_smul _) ?_
  intro f
  have h := norm_le_of_nu (Ξ := sphericalXi d ∘ π) (σ := S.cartanLength ∘ π) (r := 0)
    (fun x => sphericalXi_pos d (π x)) (fun x => S.cartanLength_nonneg (π x))
    (bound_ne_top R Z ζ (sphericalXi d ∘ π) (S.cartanLength ∘ π) (p, 0) f) g
  simp only [neg_zero, Real.rpow_zero, mul_one] at h
  change ‖archDerivativeAt R Z ζ π d p g f‖ ≤ ((sphericalXi d (π g)).toNNReal • q) f
  rw [smul_apply, NNReal.smul_def, Real.coe_toNNReal _ (sphericalXi_pos d (π g)).le,
    smul_eq_mul, mul_comm]
  exact h

theorem continuous_archSchwartz_eval (g : G) :
    Continuous fun f : (archSchwartz R Z ζ π d).Tests => f g :=
  continuous_archDerivativeAt R Z ζ π d ([], []) g

instance archSchwartz_t2 : T2Space (archSchwartz R Z ζ π d).Tests :=
  .of_injective_continuous (f := (archSchwartz R Z ζ π d).values)
    (fun _ _ h => TestModel.ext fun g => congrFun h g)
    (continuous_pi (continuous_archSchwartz_eval R Z ζ π d))

end Evaluation

instance archSchwartzOf_t2 : T2Space (archSchwartzOf R Z ζ π S).Tests :=
  archSchwartz_t2 R Z ζ π _

/-- Use the ordinary quotient group itself with its quotient topology. -/
def archQuotientSchwartz [Z.Normal] (T : RealReductiveGroup B (G ⧸ Z)) : TestModel G :=
  archSchwartzOf R Z ζ (QuotientGroup.mk' Z) T

/-- On the trivial central subgroup no quotient data are needed. -/
def archOrdinarySchwartz : TestModel G :=
  archSchwartzOf R ⊥ 1 (MonoidHom.id G) R

/-- Use the norm-one projection along the split component. -/
def archSplitSchwartz (hR : R.IsInnerType) (χ : R.splitComponent →* Circle) : TestModel G :=
  archSchwartzOf R R.splitComponent χ (R.zeroProjection hR) (R.zeroReductive hR)

theorem archQuotient_dense_of [Z.Normal] (T : RealReductiveGroup B (G ⧸ Z))
    (hc : ArchCompactDensityStatement.{u,v,w,v}) (hk : ArchHeckeDensityStatement.{u,v})
    (hz : Z ≤ Subgroup.center G) (hζ : Continuous ζ) :
    (archHecke R Z ζ).DenseInclusion (archQuotientSchwartz R Z ζ T) :=
  archHecke_dense_of R Z ζ hc hk hz hζ (QuotientGroup.mk' Z)
    (Classical.choice T.nonempty_iwasawaCoordinates) QuotientGroup.continuous_mk
    QuotientGroup.isOpenMap_coe (QuotientGroup.mk'_surjective Z) (QuotientGroup.ker_mk' Z)

theorem archOrdinary_dense_of (hc : ArchCompactDensityStatement.{u,v,u,v})
    (hk : ArchHeckeDensityStatement.{u,v}) :
    (archHecke R ⊥ 1).DenseInclusion (archOrdinarySchwartz R) :=
  archHecke_dense_of R ⊥ 1 hc hk bot_le continuous_const (MonoidHom.id G)
    (Classical.choice R.nonempty_iwasawaCoordinates) continuous_id
    (fun s hs => by change IsOpen (id '' s); rwa [Set.image_id])
    surjective_id (by simp)

theorem archSplit_dense_of (hR : R.IsInnerType) (χ : R.splitComponent →* Circle)
    (hc : ArchCompactDensityStatement.{u,v,u,v}) (hk : ArchHeckeDensityStatement.{u,v})
    (hχ : Continuous χ) :
    (archHecke R R.splitComponent χ).DenseInclusion (archSplitSchwartz R hR χ) :=
  split_dense_of R hR χ hc hk hχ (Classical.choice (R.zeroReductive hR).nonempty_iwasawaCoordinates)

end Langlands.TraceFormula.Ordinary
