import Langlands.TraceFormula.Ordinary.Normalized
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.InducedSectionModel
import Langlands.GroupScheme.Rational.ParabolicRootPresentationCentralFactor
import Langlands.Global.AdelicEisensteinCentralCovariance
import Langlands.Global.AdelicNormOneCanonicalTranslate

/-! # Ordinary induced actions on the norm-one group -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
  Langlands.Global.RestrictionSplitCentre Langlands.TraceFormula.TwistedDiscrete
  Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.TraceFormula.Ordinary

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : InductionData F G} {M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom] (X : InducingParabolic D M)

local notation "H" => AdelicGroupPoints F G
local notation "Z" => canonicalTorus F G
local notation "i₀" => canonicalComponent F G

/-- The ambient positive centre lifts to the inducing Levi with trivial half modulus. -/
theorem exists_inducing_centre (z : H) (hz : z ∈ canonicalSubgroup F G) :
    ∃ a ∈ canonicalSubgroup F M,
      map F X.P G X.p (map F M X.P X.l a) = z ∧
      parameterPower F X.P (halfModulusParameter F X.P) (map F M X.P X.l a) = 1 := by
  have hZ : IsSplitTorus (Z).toGrp := (isSplitComponent_canonicalComponent F G).1.1.1
  let : IsAffineHom (Z).toGrp.X.hom := hZ.isAffineHom
  let : IsAffine (Z).toGrp.X.left := isAffine_of_isAffineHom (Z).toGrp.X.hom
  have hi : IsCentral i₀ := (isSplitComponent_canonicalComponent F G).isCentralSplitTorus.isCentral
  obtain ⟨j, hj⟩ := X.r.exists_levi_factor_of_isCentral hi
  have hcl := X.r.isCompatible.levi.isClosedSubgroup.comp X.r.isCompatible.parabolic.isClosedSubgroup
  let := hcl.mono
  let : Mono (X.l ≫ X.p).hom.hom := Over.mono_of_mono_left _
  let : Mono X.p.hom.hom := Over.mono_of_mono_left _
  have hi' : IsCentral (j ≫ X.l ≫ X.p) := by rwa [hj]
  have hjc := CoverPreimage.isCentral_of_comp_mono hi' (X.l ≫ X.p) j rfl
  obtain ⟨b, hb⟩ := X.r.isCompatible.splitComponent.exists_factor hZ hjc
  rw [canonicalSubgroup_eq_imageSubgroup] at hz
  obtain ⟨x, hx, rfl⟩ := hz
  refine ⟨map F (Z).toGrp M j x, ?_, ?_, ?_⟩
  · rw [← imageSubgroup_eq_canonicalSubgroup X.r.isCompatible.splitComponent]
    refine ⟨PositiveRealTorus.pointMap F (Z).toGrp X.A.toGrp (Adeles F) b x,
      PositiveRealTorus.map_intrinsicSubgroup_le F Z X.A (Additive.ofMul b) ⟨x, hx, rfl⟩, ?_⟩
    rw [← hb]
    rfl
  · change _ = map F (Z).toGrp G i₀ x
    rw [← hj]
    simp only [map_apply, GroupScheme.affinePointsTarget_apply, Grp.comp_hom_hom, Category.assoc]
  · have hcentral : IsCentral ((j ≫ X.l) ≫ X.p) := by rwa [Category.assoc]
    have hcomp : map F M X.P X.l (map F (Z).toGrp M j x) =
        map F (Z).toGrp X.P (j ≫ X.l) x := by
      simp only [map_apply, GroupScheme.affinePointsTarget_apply, Grp.comp_hom_hom, Category.assoc]
    rw [hcomp, parameterPower_halfModulus_map_of_isCentral hcentral]

variable {X} {Γ : Subgroup (AdelicGroupPoints F G)} (R : X.RealizedAction 1 Γ)

/-- The induced representation restricted to the norm-one subgroup. -/
def normOneInduced : Representation ℂ (normOneSubgroup F G) X.Space :=
  R.ρ.comp (normOneSubgroup F G).subtype

theorem induced_centre (z : H) (hz : z ∈ canonicalSubgroup F G) (y : X.Space) : R.ρ z y = y := by
  obtain ⟨a, ha, hza, hδ⟩ := exists_inducing_centre X z hz
  have heq : Set.EqOn (fun x => R.ρ z x) id R.R.forms := by
    intro x hx
    have hz' := R.R.invariant z x hx
    have key : R.R.eval ⟨_, hz'⟩ = R.R.eval ⟨x, hx⟩ := by
      rw [R.R.equivariant z ⟨x, hx⟩]
      apply Subtype.ext
      funext g
      change (R.R.eval ⟨x, hx⟩).val (g * z) = _
      rw [Subgroup.mem_center_iff.mp (canonicalSubgroup_le_center F G hz) g]
      have hc := R.model.central ⟨x, hx⟩ a ha g
      simp only [hza, hδ, MonoidHom.one_apply, Circle.coe_one, one_mul] at hc
      exact hc
    have h := congrArg Subtype.val (R.R.injective key)
    change characterTwist R.ρ 1 z x = x at h
    simpa [characterTwist_apply] using h
  exact congrFun (Continuous.ext_on R.R.dense (continuous_of_norm_eq R.ρ R.right.norm z)
    continuous_id heq) y

theorem normOneInduced_projection (g : H) (y : X.Space) :
    normOneInduced R (canonicalNormOneProjection D.hG g) y = R.ρ g y := by
  obtain ⟨a, ha⟩ := exists_canonicalSubgroup_mul_projection D.hG g
  conv_rhs => rw [ha, map_mul]
  exact (induced_centre R a.val a.property _).symm

theorem induced_lift {A : Type*} [NormedAddCommGroup A] [InnerProductSpace ℝ A]
    [FiniteDimensional ℝ A] (e : RealCharacterDual F G ≃L[ℝ] A) (x : A) (y : X.Space) :
    characterTwist R.ρ 1 ((ordinaryDatum D.hG e).lift x) y = y := by
  rw [characterTwist_apply, induced_centre R _ ((ordinaryDatum D.hG e).lift_mem x)]
  simp

end Langlands.TraceFormula.Ordinary
