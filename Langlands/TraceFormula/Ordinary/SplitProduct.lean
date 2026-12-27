import Langlands.TraceFormula.Ordinary.ScalarOrbits
import Langlands.Global.AdelicUniformTemperednessTorusFrame

/-! # Combining separate bounds on split orbits -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 410000
set_option maxRecDepth 5500

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GroupScheme.RealTorusSpace Langlands.Global.PositiveRealTorus

namespace Langlands.TraceFormula.Ordinary

/-- A family of functions in two variables with a common finite-dimensional
space of rows and a common finite-dimensional space of columns has a
finite-dimensional span after restriction along any pair of maps. -/
theorem finite_joint_restriction {B C X Y : Type*} (v : B → C × X → ℂ)
    {S : Submodule ℂ (B → ℂ)} {T : Submodule ℂ (C → ℂ)}
    [FiniteDimensional ℂ S] [FiniteDimensional ℂ T]
    (hS : ∀ x, (fun b => v b x) ∈ S) (hT : ∀ b x, (fun c => v b (c, x)) ∈ T)
    (f : Y → B) (g : Y → C) :
    ∃ U : Submodule ℂ (Y → ℂ), FiniteDimensional ℂ U ∧
      ∀ x, (fun y => v (f y) (g y, x)) ∈ U := by
  let V := Submodule.span ℂ (Set.range v)
  have : FiniteDimensional ℂ V := finiteDimensional_transpose v hS
  have hw (x : X) (w : C × X → ℂ) (h : w ∈ V) : (fun c => w (c, x)) ∈ T := by
    induction h using Submodule.span_induction with
    | mem w h =>
      obtain ⟨b, rfl⟩ := h
      exact hT b x
    | zero => exact T.zero_mem
    | add w z _ _ hw hz => exact T.add_mem hw hz
    | smul a w _ hw => exact T.smul_mem a hw
  let E (x : X) : V →ₗ[ℂ] T :=
    { toFun := fun w => ⟨_, hw x w w.property⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let L : (V →ₗ[ℂ] T) →ₗ[ℂ] (Y → ℂ) :=
    { toFun := fun l y => (l ⟨v (f y), Submodule.subset_span ⟨_, rfl⟩⟩).val (g y)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ⟨L.range, inferInstance, fun x => ⟨E x, rfl⟩⟩

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

local notation "H" => AdelicGroupPoints F G
local notation "Idx" => Langlands.Global.StandardIndex F G fam.i fam.ν
local notation "Δ" => simpleRelativeRoots fam.i fam.ν
local notation "Tpos" => intrinsicSubgroup F fam.T

/-- Common finite-dimensionality of all scalar restrictions of the constant
terms along a map into the ambient group. -/
def FiniteScalarAlong (Q : Idx) (A : Set (H → ℂ)) {B : Type} (u : B → H) : Prop :=
  ∃ S : Submodule ℂ (B → ℂ), FiniteDimensional ℂ S ∧
    ∀ φ ∈ A, ∀ g : H, (fun b => fam.constantTerm Q φ (u b * g)) ∈ S

/-- The ambient point of a positive split component. -/
def splitPoint (J : Idx) (a : fam.positiveSplitComponent J) : H :=
  AdelicGroupPoints.map F (fam.P J) G (fam.p J) a

/-- A choice of positive torus elements realizing one simple-root coordinate,
with no constraint on the central coordinates. -/
def IsRootSection (α : Δ) (d : ℝ → Tpos) : Prop :=
  ∀ (r : ℝ) (β : Δ), characterLog F fam.T.toGrp (d r) β.val = if β = α then r else 0

/-- Ambient image of a positive torus point. -/
def torusPoint (t : Tpos) : H := AdelicGroupPoints.map F fam.T.toGrp G fam.i t

variable {fam} {Q R : Langlands.Global.StandardIndex F G fam.i fam.ν}
  {A : Set (AdelicGroupPoints F G → ℂ)}
  {α : simpleRelativeRoots fam.i fam.ν} {d : ℝ → intrinsicSubgroup F fam.T}

variable {B C Y : Type}

theorem FiniteScalarAlong.comp {u : B → H} (h : FiniteScalarAlong fam Q A u) (f : Y → B) :
    FiniteScalarAlong fam Q A (u ∘ f) := by
  obtain ⟨S, hS, h⟩ := h
  let L : S →ₗ[ℂ] (Y → ℂ) :=
    { toFun := fun w => w.val ∘ f
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact ⟨L.range, inferInstance, fun φ hφ g => ⟨⟨_, h φ hφ g⟩, rfl⟩⟩

theorem FiniteScalarAlong.mul {u : B → H} {w : C → H} (hu : FiniteScalarAlong fam Q A u)
    (hw : FiniteScalarAlong fam Q A w) (hc : ∀ b c, u b * w c = w c * u b)
    {z : Y → H} (hz : ∀ y, ∃ b c, z y = u b * w c) : FiniteScalarAlong fam Q A z := by
  obtain ⟨S, hS, hu⟩ := hu
  obtain ⟨T, hT, hw⟩ := hw
  choose f g hfg using hz
  let v (b : B) (x : C × (A × H)) := fam.constantTerm Q x.2.1.val (u b * (w x.1 * x.2.2))
  have hv (b : B) (x : A × H) : (fun c => v b (c, x)) ∈ T := by
    simp only [v, ← mul_assoc, hc b]
    simp only [mul_assoc]
    exact hw _ x.1.property (u b * x.2)
  obtain ⟨U, hU, h⟩ := finite_joint_restriction v (S := S)
    (fun x => hu _ x.2.1.property (w x.1 * x.2.2)) hv f g
  refine ⟨U, hU, fun φ hφ x => ?_⟩
  simp only [hfg, mul_assoc]
  exact h (⟨φ, hφ⟩, x)

theorem exists_rootSection (fam : StandardParabolicFamily F G)
    (α : simpleRelativeRoots fam.i fam.ν) : ∃ d, IsRootSection fam α d := by
  obtain ⟨Fr⟩ := StandardParabolicFamily.TorusFrame.nonempty fam
  choose t ht he using fun r : ℝ => Fr.exists_crd_eq
    (fun β => if β = α then r / Fr.step α else 0, 0)
  refine ⟨fun r => ⟨t r, ht r⟩, fun r β => ?_⟩
  change characterLog F fam.T.toGrp (t r) β.val = _
  rw [Fr.characterLog_root, he]
  by_cases h : β = α
  · subst β
    simp [mul_div_cancel₀ _ (Fr.step_pos α).ne']
  · simp [h]

private theorem splitPoint_torus (Q : Langlands.Global.StandardIndex F G fam.i fam.ν)
    (a : fam.positiveSplitComponent Q) :
    ∃ t : Tpos, splitPoint fam Q a = torusPoint fam t ∧
      ∀ β ∈ Q.val, characterLog F fam.T.toGrp t.val β = 0 := by
  obtain ⟨t, v, hv, h, ht⟩ := fam.exists_torus_of_positiveSplitComponent Q a
  have htpos : t ∈ Tpos := by
    obtain ⟨s, hs, he⟩ := a.property
    have he' : AdelicGroupPoints.map F (fam.P Q) G (fam.p Q)
        (positivePointMap F (fam.P Q) (fam.A Q) (fam.a Q ≫ fam.l Q) ⟨s, hs⟩) =
        AdelicGroupPoints.map F fam.T.toGrp G fam.i t := by
      exact (congrArg (AdelicGroupPoints.map F (fam.P Q) G (fam.p Q)) he).trans h
    rw [fam.map_p_positivePointMap] at he'
    rw [← fam.map_i_injective he']
    exact map_intrinsicSubgroup_le F (fam.A Q) fam.T (fam.f Q) ⟨s, hs, rfl⟩
  refine ⟨⟨t, htpos⟩, h, fun β hβ => ?_⟩
  change characterLog F fam.T.toGrp t β = 0
  rw [ht, cocharacterFunctional_apply, ← eval_eq_pair]
  exact (mem_rootAnnihilator _ _).mp hv β hβ

theorem exists_splitPoint_of_log_zero (R : Langlands.Global.StandardIndex F G fam.i fam.ν)
    (t : Tpos) (h : ∀ β ∈ R.val, characterLog F fam.T.toGrp t.val β = 0) :
    ∃ a, splitPoint fam R a = torusPoint fam t := by
  obtain ⟨a, ha, he⟩ := positiveTorusSplitComponent F G fam R t t.property fun β hβ =>
    fam.characterValue_eq_one_of_characterLog_eq_zero t.property (h β hβ)
  exact ⟨⟨a, ha⟩, he⟩

private theorem splitPoint_commute (b : fam.positiveSplitComponent R) (s : Tpos) :
    splitPoint fam R b * torusPoint fam s = torusPoint fam s * splitPoint fam R b := by
  obtain ⟨t, ht, -⟩ := splitPoint_torus R b
  rw [ht, torusPoint, torusPoint, ← map_mul, ← map_mul]
  apply congrArg
  exact fam.eq_of_characterLog_eq' (mul_mem t.property s.property) (mul_mem s.property t.property)
    (by rw [characterLog_mul, characterLog_mul, add_comm])

theorem IsRootSection.factor (hd : IsRootSection fam α d)
    (hR : R.val = insert α.val Q.val) (a : fam.positiveSplitComponent Q) :
    ∃ b r, splitPoint fam Q a = splitPoint fam R b * torusPoint fam (d r) := by
  obtain ⟨t, ht, hzero⟩ := splitPoint_torus Q a
  let r := characterLog F fam.T.toGrp t.val α.val
  let s : Tpos := t * (d r)⁻¹
  have he : t.val = s.val * (d r).val := (inv_mul_cancel_right t.val (d r).val).symm
  have hs (β) (hβ : β ∈ R.val) : characterLog F fam.T.toGrp s.val β = 0 := by
    let β' : Δ := ⟨β, R.property hβ⟩
    have hval : characterLog F fam.T.toGrp (d r) β = characterLog F fam.T.toGrp t.val β := by
      change characterLog F fam.T.toGrp (d r) β'.val = _
      rw [hd r β']
      split
      · next hh => exact congrArg (characterLog F fam.T.toGrp t.val) (congrArg Subtype.val hh.symm)
      · next hh =>
          rw [hR, Set.mem_insert_iff] at hβ
          exact (hzero β (hβ.resolve_left (fun h => hh (Subtype.ext h)))).symm
    have heq := congrArg (fun l : RealCharacterDual F fam.T.toGrp => l β)
      (congrArg (characterLog F fam.T.toGrp) he)
    simp only [characterLog_mul] at heq
    exact add_right_cancel (heq.symm.trans (hval.symm.trans (zero_add _).symm))
  obtain ⟨b, hb⟩ := exists_splitPoint_of_log_zero R s hs
  exact ⟨b, r, by rw [ht, hb, torusPoint, torusPoint, torusPoint, he, map_mul]⟩

theorem FiniteScalarOrbits.of_rootSection (hR : R.val = insert α.val Q.val)
    (h : FiniteScalarOrbits fam Q R A) (hd : IsRootSection fam α d)
    (hs : FiniteScalarAlong fam Q A (torusPoint fam ∘ d)) : FiniteScalarOrbits fam Q Q A := by
  exact FiniteScalarAlong.mul (u := splitPoint fam R) h hs (fun b r => splitPoint_commute b (d r))
    (z := splitPoint fam Q) (hd.factor hR)

end Langlands.TraceFormula.Ordinary
