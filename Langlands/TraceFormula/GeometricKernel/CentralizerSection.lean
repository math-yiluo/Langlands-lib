import Langlands.TraceFormula.GeometricKernel.CentralizerLog
import Langlands.Global.AdelicPositiveDecompositionReduction
import Langlands.Global.AdelicRestrictionSplitCentreCanonical
import Langlands.GroupScheme.Rational.CentralSplitTorusCharacterProof
import Langlands.GroupScheme.Torus.ConnectedReductive
import Langlands.Analysis.Local.LeftQuotientProduct

/-! # Split coordinates on the quotient of the regular centralizer -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme Global AdelicGroupPoints ArthurTruncation TwistedParabolic GeometricKernel
  GeometricKernel.Adelic RestrictionSplitCentre Endoscopy.SimultaneousTransfer QuotientIntegration
  BaseChange PositiveRealTorus

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (D : Data F G) {θ : G ≅ G} (b : BasedAction D.i D.ν θ)
  (hθ : FixesPair D.i D.ν θ) (hb : b.Transports) (s : Regular θ) (m : RegularModel θ s.val)

attribute [local instance] Data.mono centralizerTorusAffine componentAdelicTopology

local notation "C" => twistedCentralizer (normOneTwist θ) (normOnePoint (regularPoint s))
local notation "T" => identityComponent m.Z
local notation "j" => centralizerTorusHom s m
local notation "ι" => AdelicGroupPoints.map F (T) G (j)
local notation "V" => centralizerParameter s m
local notation "ℓ" => centralizerLog s m
local notation "N" => D.flagHeightKernel b hθ hb s

/-- A continuous section of the torus logarithm onto a positive split component. -/
structure TorusSection (U : GroupScheme (Spec (CommRingCat.of F))) where
  lift : Multiplicative (RealCharacterDual F U) →ₜ* AdelicGroupPoints F U
  log_lift : ∀ x, characterLogHom F U (lift x) = x
  positive : ∃ (B : CommGroupScheme (Spec (CommRingCat.of F))) (i : B.toGrp ⟶ U),
    IsSplitComponent i ∧ lift.toMonoidHom.range = imageSubgroup F B U i

set_option maxHeartbeats 700000 in
/-- Restriction to a split component identifies the real dual with a finite
coordinate space. Its positive points give a continuous lift. -/
theorem torusSection_exists (U : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffine U.X.left] [LocallyOfFiniteType U.X.hom] (hU : IsTorus U) :
    FiniteDimensional ℝ (RealCharacterDual F U) ∧ Nonempty (TorusSection U) := by
  classical
  have h := hU.isConnectedReductive_of_fieldSplitting
  obtain ⟨B,i,hi⟩ := exists_isSplitComponent U
  have hinj := characterRestrict_injective_of_centralSplitTorusCharacter centralSplitTorusCharacter h hi
  let : (characterRestrict i).range.FiniteIndex := characterRestrictionFiniteIndexStatement F U h B i hi
  obtain ⟨I,hI,⟨e⟩⟩ := hi.1.1.1
  let : Fintype I := Fintype.ofFinite I
  let Φ := realCharacterDualRestrictionEquiv F U B.toGrp i hinj
  exact ⟨LinearEquiv.finiteDimensional
    (Φ.toLinearEquiv.symm.trans (dualCoordinatesEquiv F B I e)).symm,
    ⟨⟨logSection F U B i hinj I e,characterLogHom_logSection F U B i hinj I e,
      B,i,hi,logSection_range F U B i hinj I e⟩⟩⟩

omit [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem centralizerParameter_finite : FiniteDimensional ℝ (V) := by
  have : FiniteDimensional ℝ (RealCharacterDual F (T)) := (torusSection_exists (T) m.torus).1
  infer_instance

omit [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
set_option maxHeartbeats 800000 in
theorem centralizerTorus_map_mem (z : AdelicGroupPoints F (T)) :
    (ι) z ∈ twistedCentralizer (adelicPointsIso F θ) (regularPoint s).val := by
  have hj : (j) ≫ (adjointAt θ s.val).hom = (j) := by
    have hi := (range_le_endomorphismFixedSubgroup_iff (adjointAt θ s.val).hom m.i).mp
      m.represents.2.le
    change (identityComponentι m.Z ≫ m.i) ≫ _ = _
    rw [Category.assoc,hi]
    rfl
  have he := (range_le_endomorphismFixedSubgroup_iff _ (j)).mpr hj _
    (SubgroupFunctor.mem_range.mpr ⟨z,rfl⟩)
  rw [mem_endomorphismFixedSubgroup] at he
  change (ι) z ≫ θ.hom.hom.hom ≫ (G.innerIso s.val).hom.hom.hom = (ι) z at he
  rw [← Category.assoc,comp_innerIso_hom,← rational_basePointEquiv] at he
  change (regularPoint s).val * adelicPointsIso F θ ((ι) z) * (regularPoint s).val⁻¹ = (ι) z at he
  change ((ι) z)⁻¹ * (regularPoint s).val * adelicPointsIso F θ ((ι) z) = (regularPoint s).val
  rw [mul_assoc,inv_mul_eq_iff_eq_mul]
  exact mul_inv_eq_iff_eq_mul.mp he

namespace TorusSection

variable {U : GroupScheme (Spec (CommRingCat.of F))} (S : TorusSection U)

def point (v : RealCharacterDual F U) : AdelicGroupPoints F U :=
  S.lift (Multiplicative.ofAdd v)

theorem point_add (v w : RealCharacterDual F U) : S.point (v + w) = S.point v * S.point w :=
  map_mul S.lift (Multiplicative.ofAdd v) (Multiplicative.ofAdd w)

theorem log_point (v : RealCharacterDual F U) : characterLog F U (S.point v) = v :=
  S.log_lift (Multiplicative.ofAdd v)

theorem continuous_point : Continuous S.point := S.lift.continuous

variable (f : U ⟶ G)

variable (W : Submodule ℝ (RealCharacterDual F U))
  (hW : W ≤ LinearMap.ker (realCharacterDualMap F U G f))
  (B : Subgroup (normOneSubgroup F G))
  (hB : ∀ x : normOneSubgroup F G, ∀ z, AdelicGroupPoints.map F U G f z = x.val → x ∈ B)

/-- On directions invisible in the ambient group, the section takes values
in any subgroup containing the norm-one part of the image. -/
def relativePoint (v : W) : B :=
  let z := S.point v.val
  let hz : AdelicGroupPoints.map F U G f z ∈ normOneSubgroup F G := by
    rw [← characterLog_eq_zero_iff,characterLog_map,S.log_point]
    exact hW v.property
  ⟨⟨_,hz⟩,hB _ z rfl⟩

local notation "ρ" => relativePoint S f W hW B hB

omit [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem relativePoint_add (v w : W) : (ρ) (v + w) = (ρ) v * (ρ) w := by
  apply Subtype.ext
  apply Subtype.ext
  simp only [relativePoint,Submodule.coe_add,S.point_add,map_mul,Subgroup.coe_mul]

omit [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem continuous_relativePoint : Continuous (ρ) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  exact (AdelicGroupPoints.map F U G f).continuous.comp (S.continuous_point.comp
    (continuous_subtype_val (p := fun v => v ∈ W)))

omit [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem log_relativePoint (l : B → W) (hl : ∀ a z,
    AdelicGroupPoints.map F U G f z = a.val.val → (l a).val = characterLog F U z)
    (v : W) : l ((ρ) v) = v :=
  Subtype.ext ((hl _ (S.point v.val) rfl).trans (S.log_point v.val))

end TorusSection

variable (S : TorusSection (identityComponent m.Z))

omit [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
private theorem centralizer_contains_torus (x : normOneSubgroup F G) (z : AdelicGroupPoints F (T))
    (hz : (ι) z = x.val) : x ∈ C := by
  apply (mem_normOneCentralizer θ (regularPoint s) x).mpr
  rw [← hz]
  exact centralizerTorus_map_mem s m z

set_option maxHeartbeats 1000000 in
/-- The relative subspace of the torus logarithm lifts inside the ambient
norm-one group and centralizes the twisted point. -/
def centralizerSection : (V) → (C) :=
  TorusSection.relativePoint (F := F) (U := T) (G := G) S (j) (V) le_rfl (C) (centralizer_contains_torus s m)

local notation "σ" => centralizerSection s m S

omit [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem centralizerSection_add (v w : V) : (σ) (v + w) = (σ) v * (σ) w :=
  TorusSection.relativePoint_add (F := F) (U := T) (G := G) S (j) (V) le_rfl (C) (centralizer_contains_torus s m) v w

omit [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] in
theorem continuous_centralizerSection : Continuous (σ) :=
  TorusSection.continuous_relativePoint (F := F) (U := T) (G := G) S (j) (V) le_rfl (C) (centralizer_contains_torus s m)

@[simp] theorem centralizerLog_section (v : V) : (ℓ) ((σ) v) = v :=
  TorusSection.log_relativePoint (F := F) (U := T) (G := G) S (j) (V) le_rfl (C) (centralizer_contains_torus s m)
    (ℓ) (centralizerLog_of_map s m) v

theorem centralizerLog_eq_iff (a c : C) : (ℓ) a = (ℓ) c ↔ c * a⁻¹ ∈ N := by
  rw [D.flagHeightKernel_eq b hθ hb s,← centralizerLog_eq_zero_iff s m]
  have h := centralizerLog_mul s m a a⁻¹
  rw [mul_inv_cancel,centralizerLog_rational s m (one_mem _)] at h
  rw [centralizerLog_mul,h,add_right_cancel_iff,eq_comm]

set_option maxHeartbeats 800000 in
/-- Real coordinates on the space of centralizer height classes. -/
def centralizerChart : LeftQuotient (N) ≃ₜ (V) where
  toFun := Quotient.lift (ℓ) fun a c h =>
    (centralizerLog_eq_iff D b hθ hb s m a c).mpr (QuotientGroup.rightRel_apply.mp h)
  invFun v := Quotient.mk _ ((σ) v)
  left_inv q := by
    induction q using Quotient.inductionOn with
    | h a =>
      exact (leftQuotient_mk_eq_mk_iff _ _ _).mpr
        ((centralizerLog_eq_iff D b hθ hb s m _ _).mp (centralizerLog_section s m S ((ℓ) a)))
  right_inv v := centralizerLog_section s m S v
  continuous_toFun := Continuous.quotient_lift (continuous_centralizerLog s m) _
  continuous_invFun := continuous_quotient_mk'.comp (continuous_centralizerSection s m S)

@[simp] theorem centralizerChart_mk (a : C) :
    D.centralizerChart b hθ hb s m S (Quotient.mk _ a) = (ℓ) a := rfl

@[simp] theorem centralizerChart_symm_apply (v : V) :
    (D.centralizerChart b hθ hb s m S).symm v = Quotient.mk _ ((σ) v) := rfl

end Langlands.TraceFormula.Ordinary.Truncation.Data
