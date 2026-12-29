import Langlands.TraceFormula.GeometricKernel.CompactPart
import Langlands.TraceFormula.GeometricKernel.FlagVolume
import Langlands.GroupScheme.IdentityComponentPowerLift
import Langlands.GroupScheme.HomImageEmbedding
import Langlands.Global.AdelicIntertwiningStabilizer

/-! # Power map from the regular centralizer to its torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme Global AdelicGroupPoints ArthurTruncation TwistedParabolic GeometricKernel GeometricKernel.Adelic
  RestrictionSplitCentre Endoscopy.SimultaneousTransfer QuotientIntegration BaseChange

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {θ : G ≅ G} (s : Regular θ) (m : RegularModel θ s.val)
  (P : IdentityComponent.PowerLift m.Z)

local notation "A" => AdelicGroupPoints F G
local notation "H" => normOneSubgroup F G
local notation "C" => twistedCentralizer (normOneTwist θ) (normOnePoint (regularPoint s))
local notation "Δ" => Subgroup.subgroupOf (rationalNormOneSubgroup F G) (C)
local notation "T" => identityComponent m.Z
local notation "j" => centralizerTorusHom s m
local notation "ι" => AdelicGroupPoints.map F (T) G (j)

local instance centralizerTorusAffine (Z : GroupScheme (Spec (CommRingCat.of F)))
    [Smooth Z.X.hom] [IsAffineHom Z.X.hom] : IsAffine (identityComponent Z).X.left :=
  @isAffine_of_isAffineHom _ _ (identityComponent Z).X.hom _ _

local instance componentAdelicTopology (Z : GroupScheme (Spec (CommRingCat.of F)))
    [Smooth Z.X.hom] [IsAffineHom Z.X.hom] :
    TopologicalSpace (AdelicGroupPoints F (identityComponent Z)) :=
  AdelicGroupPoints.topologicalSpace F (identityComponent Z)

omit [NumberField F] [IsAffine G.X.left] in
theorem centralizerTorusHom_closed : IsClosedSubgroup (j) := by
  have : Mono m.i.hom.hom := m.represents.1
  have : Mono (j).hom.hom := by
    change Mono ((identityComponentι m.Z).hom.hom ≫ m.i.hom.hom)
    infer_instance
  exact HomImage.isClosedSubgroup_of_mono (j)

theorem centralizerTorus_embedding : Topology.IsClosedEmbedding (ι) :=
  isClosedEmbedding_map_of_isClosedSubgroup F (j) (centralizerTorusHom_closed s m)

omit [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
set_option maxHeartbeats 1000000 in
theorem exists_centralizerPower (a : C) :
    ∃ z : AdelicGroupPoints F (T), (ι) z = a.val.val ^ P.exponent := by
  let U := (algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F (Adeles F)))
  have ha := (mem_normOneCentralizer θ (regularPoint s) a.val).mp a.property
  have h : a.val.val ∈ (SubgroupFunctor.range m.i).carrier U := by
    rw [m.represents.2,mem_endomorphismFixedSubgroup,adjointAt,Iso.trans_hom,Grp.comp_hom_hom,
      ← Category.assoc,comp_innerIso_hom,← rational_basePointEquiv]
    change (regularPoint s).val * adelicPointsIso F θ a.val.val * (regularPoint s).val⁻¹ = a.val.val
    change a.val.val⁻¹ * (regularPoint s).val * adelicPointsIso F θ a.val.val = (regularPoint s).val at ha
    rw [mul_assoc,inv_mul_eq_iff_eq_mul] at ha
    rw [ha,mul_inv_cancel_right]
  obtain ⟨z,hz⟩ := SubgroupFunctor.mem_range.mp h
  refine ⟨z ≫ P.lift,?_⟩
  change (z ≫ P.lift) ≫ (identityComponentι m.Z).hom.hom ≫ m.i.hom.hom = _
  rw [← Category.assoc,P.lift_point,MonObj.pow_comp,hz]

set_option maxHeartbeats 1000000 in
/-- Lifting a uniform power to the torus is a continuous homomorphism. -/
def centralizerPower : (C) →ₜ* AdelicGroupPoints F (T) where
  toFun a := (exists_centralizerPower s m P a).choose
  map_one' := by
    apply (centralizerTorus_embedding s m).injective
    rw [(exists_centralizerPower s m P 1).choose_spec,map_one]
    exact one_pow _
  map_mul' a c := by
    apply (centralizerTorus_embedding s m).injective
    rw [(exists_centralizerPower s m P (a * c)).choose_spec,map_mul,
      (exists_centralizerPower s m P a).choose_spec,(exists_centralizerPower s m P c).choose_spec]
    have h : Commute a.val.val c.val.val :=
      congrArg (fun x : C => x.val.val) (regularNormOneCentralizer_comm s a c)
    exact h.mul_pow _
  continuous_toFun := by
    apply (centralizerTorus_embedding s m).isEmbedding.continuous_iff.mpr
    simp only [Function.comp_def, Classical.choose_spec (exists_centralizerPower s m P _)]
    exact (continuous_subtype_val.comp continuous_subtype_val).pow _

@[simp] theorem map_centralizerPower (a : C) :
    (ι) (centralizerPower s m P a) = a.val.val ^ P.exponent :=
  (exists_centralizerPower s m P a).choose_spec

set_option maxHeartbeats 800000 in
theorem centralizerPower_rational {a : C} (ha : a ∈ Δ) :
    centralizerPower s m P a ∈ AdelicGroupPoints.rationalSubgroup F (T) := by
  have hr : a.val.val ∈ AdelicGroupPoints.rationalSubgroup F G :=
    (mem_rationalNormOneSubgroup_iff_val _).mp ha
  obtain ⟨d,hd⟩ := Subgroup.pow_mem _ hr P.exponent
  have hmem : rational F G d ∈ AdelicSubgroupPoints.adelicPoints F G (SubgroupFunctor.range (j)) := by
    rw [hd,← map_centralizerPower s m P a]
    exact ⟨centralizerPower s m P a,rfl⟩
  obtain ⟨y,hy⟩ := (rational_mem_adelicPoints_range_iff (centralizerTorusHom_closed s m) d).mp hmem
  refine ⟨y,(centralizerTorus_embedding s m).injective ?_⟩
  rw [map_centralizerPower]
  exact (AdelicGroupPoints.map_rational (j) (show RationalGroupPoints F (T) from y)).trans
    ((congrArg (rational F G) hy).trans hd)

end Langlands.TraceFormula.Ordinary.Truncation.Data
