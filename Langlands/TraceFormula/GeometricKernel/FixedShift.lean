import Langlands.TraceFormula.GeometricKernel.SplitProjection
import Langlands.Global.AdelicPositiveTorusSplitComponentProof

/-! # Translations in the fixed relative split component -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.TwistedParabolic.OrbitCones

open GroupScheme GroupScheme.RealTorusSpace GroupScheme.ArthurRelative
  ProjectionProof ConeMatrices

variable {F : Type*} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {θ : G ≅ G} (b : BasedAction i ν θ)

local notation "Δ" => simpleRelativeRoots i ν
local notation "R" => roots b.perm
local notation "fixH" => fixedHeight hG hi hν D b
local notation "P₀" => project hG hi D b.perm ∅
local notation "B₀" => dual hG hi hν D b

theorem fixedHeight_eq_self {J : Index b.perm} {X : V T}
    (hX : X ∈ b.fixedRelative D (R J) Δ) : fixH X = X := by
  let E := b.fixedRelative D (R ∅) Δ
  have h : X ∈ E := by
    refine ⟨⟨(mem_rootAnnihilator _ _).mpr ?_,hX.1.2⟩,hX.2⟩
    rintro _ ⟨_,ho⟩
    exact False.elim ho
  have he : (⟨fixH X,fixedHeight_mem hG hi hν D b X⟩ : E) = ⟨X,h⟩ :=
    (bijective_ker hG hi hν D b ∅).1.1 (project_fixedHeight hG hi hν D b X)
  exact congrArg Subtype.val he

/-- The upper endpoint's fixed relative space acts trivially on every dual entry
ending at that endpoint. -/
theorem dual_add_fixed (I J : Index b.perm) {X : V T}
    (hX : X ∈ b.fixedRelative D (R J) Δ) (H : V T) :
    B₀ (X + H) I J = B₀ H I J := by
  let := orbitFintype hG hi b
  by_cases h : I ⊆ J
  · rw [dual, dual, signedDual_apply _ h, signedDual_apply _ h]
    congr 1
    refine Finset.prod_congr rfl fun o _ => ?_
    have he : levelProjection hG hi ν D (R J) X = X := by
      rw [← levelProjection_eq_projectionOnto hG hi hν D (roots_subset b.perm J) X,
        Submodule.projectionOnto_apply_of_mem_left _ hX.1.1]
    have hw : weightValue hG hi hν D b (X + H) J o = weightValue hG hi hν D b H J o := by
      unfold weightValue
      rw [map_add, fixedHeight_eq_self hG hi hν D b hX, map_add, he, add_sub_add_left_eq_sub]
    unfold weightTest
    rw [hw]
  · exact (transition_of_not_subset _ _ h).trans (transition_of_not_subset _ _ h).symm

end Langlands.TraceFormula.TwistedParabolic.OrbitCones

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints PositiveRealTorus AdelicGroupPoints.ParabolicIwasawaMeasure

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)

local notation "X" => (fam.relativeSimpleRoots J → ℝ)
local notation "e₀" => relativeSplitCoordinatesEquiv fam J

theorem relativeSplitCoordinatesEquiv_symm_add (x y : X) :
    (e₀).symm (x+y) = (e₀).symm x * (e₀).symm y := by
  let e := (fam.relativeCorootHaar J).choose
  exact map_mul e.symm (Multiplicative.ofAdd x) (Multiplicative.ofAdd y)

theorem relativeSplitAdelicPoint_add (x y : X) :
    fam.relativeSplitAdelicPoint J (x+y) =
    fam.relativeSplitAdelicPoint J x * fam.relativeSplitAdelicPoint J y := by
  simp only [relativeSplitAdelicPoint, relativeSplitCoordinatesEquiv_symm_add, Subgroup.coe_mul,
    map_mul]

end Langlands.Global.StandardParabolicFamily

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  TwistedParabolic GeometricKernel GeometricKernel.Adelic ArthurParabolicSpaces
  TwistedParabolic.ProjectionProof TwistedParabolic.OrbitCones PositiveRealTorus

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (D : Data F G) {θ : G ≅ G} (b : BasedAction D.i D.ν θ)

attribute [local instance] Data.mono
local notation "A" => AdelicGroupPoints F G
local notation "Y" => Relative b.perm
local notation "fam₀" => StandardParabolicFamily.ofMaximalSplitTorus D.reductive D.i D.maximal
  D.ν D.generic
local notation "j₀" => connectedIndex b
local notation "s₀" => splitSection D b
local notation "a₀" => fun J => StandardParabolicFamily.relativeSplitAdelicPoint fam₀ (j₀ J)
local notation "ht" => height D.maximal D.iwasawa D.restriction
local notation "B₀" => dual D.reductive D.maximal D.generic D.reflections b

/-- The positive adelic translation associated to an orbit-weight vector. -/
def fixedShift (J : Index b.perm) (y : Y J) : A := a₀ J (s₀ J y)

local notation "a₁" => fixedShift D b

theorem fixedShift_add (J : Index b.perm) (y y' : Y J) :
    a₁ J (y+y') = a₁ J y * a₁ J y' := by
  unfold fixedShift
  rw [map_add]
  exact (fam₀).relativeSplitAdelicPoint_add (j₀ J) _ _

theorem fixedShift_mul (J : Index b.perm) (y : Y J) (v : LinearMap.ker (D.splitProjection b J)) :
    a₀ J (D.splitEquiv b J (y,v)) = a₁ J y * a₀ J v.val :=
  (fam₀).relativeSplitAdelicPoint_add (j₀ J) (s₀ J y) v.val

set_option maxHeartbeats 800000 in
theorem fixedShift_fixed (J : Index b.perm) (y : Y J) :
    adelicPointsIso F θ (a₁ J y) = a₁ J y := by
  obtain ⟨t,ha,hl⟩ : ∃ t : intrinsicSubgroup F D.torus,
      a₁ J y = AdelicGroupPoints.map F D.torus.toGrp G D.i t.val ∧
      characterLog F D.torus.toGrp t.val = cocharacterFunctional (D.splitHeight b J (s₀ J y)) :=
    (fam₀).exists_torusPoint_relativeSplitAdelicPoint (j₀ J) (s₀ J y)
  rw [D.splitHeight_section] at hl
  have he : AdelicGroupPoints.map F D.torus.toGrp D.torus.toGrp
      (CommGroupScheme.groupHom b.torus.hom) t.val = t.val := by
    apply eq_of_characterLog_eq D.maximal.isSplitSubtorus.1 _ t.property
    · rw [characterLog_map, hl, ← cocharacterFunctional_cocharacterMapReal,
        (mem_fixed b _).mp (D.fixedLift b J y).property.2]
    · exact map_intrinsicSubgroup_le F D.torus D.torus b.torus.hom ⟨t.val,t.property,rfl⟩
  rw [ha, adelicPointsIso_apply, ← map_comp_apply_of_hom, b.square, map_comp_apply_of_hom, he]

theorem height_fixedShift_mul (J : Index b.perm) (y : Y J) (x : A) :
    ht (a₁ J y * x) = (D.fixedLift b J y).val + ht x := by
  let a := ((fam₀).relativeSplitCoordinatesEquiv (j₀ J)).symm (s₀ J y)
  have hadd : ht (a₁ J y * x) = ht (a₁ J y) + ht x :=
    (fam₀).minimalHeight_relativeSplit_mul (j₀ J) (K := D.K) D.iwasawa a _
  have ha : ht (a₁ J y) = D.splitHeight b J (s₀ J y) := by
    have h := (fam₀).minimalHeight_relativeSplitPoint (j₀ J) (K := D.K) D.iwasawa a
    unfold a at h
    rw [Homeomorph.apply_symm_apply] at h
    exact h
  rw [hadd, ha, D.splitHeight_section]

theorem dual_fixedShift_mul (I J : Index b.perm) (y : Y J) (t : V D.torus) (x : A) :
    B₀ (ht (a₁ J y * x) - t) I J = B₀ (ht x - t) I J := by
  rw [D.height_fixedShift_mul, add_sub_assoc]
  exact dual_add_fixed D.reductive D.maximal D.generic D.reflections b I J
    (D.fixedLift b J y).property _

end Langlands.TraceFormula.Ordinary.Truncation.Data
