import Langlands.TraceFormula.Ordinary.LevelCoefficients
import Langlands.Analysis.Local.QuotientTopology

/-! # The level subgroup and the projection between central quotients -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

open CategoryTheory AlgebraicGeometry MeasureTheory Langlands.QuotientIntegration
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open scoped Classical CategoryTheory.MonObj Pointwise Topology

namespace Langlands.TraceFormula.Ordinary.CentralDatum.Level

open CentralFibre

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] {A : CentralDatum F G} (L : A.Level)

local notation "H" => normOneSubgroup F G
local notation "Q" => LeftQuotient (kernel A.Z)

/-- Outside projection on the norm-one group. -/
def outside : H →ₜ* awaySubgroup F G L.V where
  toFun x := awayPart F G L.V x.val
  map_one' := congrArg Prod.snd ((placesDecomposition F G L.V).symm.map_one)
  map_mul' x y := congrArg Prod.snd ((placesDecomposition F G L.V).symm.map_mul x.val y.val)
  continuous_toFun := (placesDecomposition F G L.V).symm.continuous.snd.comp continuous_subtype_val

/-- The subgroup supported at the chosen outside level modulo centre. -/
def levelGroup : Subgroup H :=
  (L.K ⊔ awayCenter L.V A.Z).comap L.outside.toMonoidHom

theorem mem_levelGroup (x : H) : x ∈ L.levelGroup ↔
    awayPart F G L.V x.val ∈ (L.K : Set (awaySubgroup F G L.V)) * awayCenter L.V A.Z := by
  let _ := Subgroup.normal_of_le_center (awayCenter_central L.V A.Z A.central)
  exact Subgroup.mem_sup_of_normal_right

theorem isOpen_levelGroup : IsOpen (L.levelGroup : Set H) := by
  have ho : IsOpen (↑(L.K ⊔ awayCenter L.V A.Z) : Set (awaySubgroup F G L.V)) :=
    Subgroup.isOpen_of_mem_nhds _ (g := 1) (Filter.mem_of_superset
      (L.isOpen.mem_nhds L.K.one_mem) (show L.K ≤ L.K ⊔ awayCenter L.V A.Z from le_sup_left))
  exact ho.preimage L.outside.continuous

theorem kernel_le_levelGroup : kernel A.Z ≤ L.levelGroup := by
  intro x hx
  apply (L.mem_levelGroup x).mpr
  exact ⟨1, L.K.one_mem, awayPart F G L.V x.val,
    A.Z.mul_mem (A.Z.inv_mem (L.split x.val hx)) hx, one_mul _⟩

theorem local_of_level {x : H} (hx : x ∈ L.levelGroup) :
    atPlaces F G L.V x.val ∈ localDomain L.V A.Z := by
  let p := (productEquiv L.V A.Z).symm (ofNormOne A.Z x)
  exact fst_mem_heightSubgroup (fun _ hk => awayHeight_eq_one_of_compact F G L.V L.K L.compact hk)
    (awayCenter_mem L.V A.Z) p.property ((L.mem_levelGroup x).mp hx)

theorem levelSet_mk (x : H) :
    leftQuotientMap (kernel A.Z) x ∈ L.levelSet ↔ x ∈ L.levelGroup := by
  let q := leftQuotientMap (kernel A.Z) x
  have hz : q.out * x⁻¹ ∈ kernel A.Z := QuotientGroup.rightRel_apply.mp
    (Quotient.exact (Quotient.out_eq q).symm)
  have he := L.levelGroup.mul_mem_cancel_left (L.kernel_le_levelGroup hz) (y := x)
  rw [inv_mul_cancel_right] at he
  exact ⟨fun h => he.mp ((L.mem_levelGroup q.out).mpr h.2), fun h =>
    ⟨L.local_of_level (he.mpr h), (L.mem_levelGroup q.out).mp (he.mpr h)⟩⟩

theorem isClopen_levelSet : IsClopen L.levelSet := by
  have hq := (leftQuotient_isOpenQuotientMap (kernel A.Z)).isQuotientMap
  have he : leftQuotientMap (kernel A.Z) ⁻¹' L.levelSet = L.levelGroup :=
    Set.ext (fun x => L.levelSet_mk x)
  refine ⟨hq.isClosed_preimage.mp ?_, hq.isOpen_preimage.mp ?_⟩
  · rw [he]
    exact L.levelGroup.isClosed_of_isOpen L.isOpen_levelGroup
  · rw [he]
    exact L.isOpen_levelGroup

/-- Pullback of the local height domain to the norm-one group. -/
def heightGroup : Subgroup H := (localDomain L.V A.Z).comap
  ((atPlaces F G L.V).toMonoidHom.comp (normOneSubgroup F G).subtype)

theorem clopen_heightGroup : IsClopen (L.heightGroup : Set H) := by
  have ho : IsOpen (L.heightGroup : Set H) := L.heightGroup.isOpen_of_mem_nhds (g := 1)
    (Filter.mem_of_superset (L.isOpen_levelGroup.mem_nhds L.levelGroup.one_mem)
      (fun _ hx => L.local_of_level hx))
  exact ⟨L.heightGroup.isClosed_of_isOpen ho, ho⟩

private theorem class_eq {B : Type*} [Group B] {D Z : Subgroup B} (hle : Z ≤ D)
    {x y : B} (hz : y * x⁻¹ ∈ Z) :
    (if h : y ∈ D then leftQuotientMap (Z.subgroupOf D) ⟨y,h⟩
      else leftQuotientMap (Z.subgroupOf D) 1) =
    (if h : x ∈ D then leftQuotientMap (Z.subgroupOf D) ⟨x,h⟩
      else leftQuotientMap (Z.subgroupOf D) 1) := by
  have he := D.mul_mem_cancel_left (hle hz) (y := x)
  rw [inv_mul_cancel_right] at he
  by_cases h : x ∈ D
  · rw [dite_eq_left (he.mpr h), dite_eq_left h]
    symm
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    exact hz
  · rw [dite_eq_right (fun hn => h (he.mp hn)), dite_eq_right h]

theorem placeClass_mk (x : H) : L.placeClass (leftQuotientMap (kernel A.Z) x) =
    if h : atPlaces F G L.V x.val ∈ localDomain L.V A.Z then
      leftQuotientMap L.centre ⟨_, h⟩ else leftQuotientMap L.centre 1 := by
  let q := leftQuotientMap (kernel A.Z) x
  have hz : q.out * x⁻¹ ∈ kernel A.Z := QuotientGroup.rightRel_apply.mp
    (Quotient.exact (Quotient.out_eq q).symm)
  have hm : atPlaces F G L.V q.out.val * (atPlaces F G L.V x.val)⁻¹ ∈ localCenter L.V A.Z := by
    rw [← map_inv, ← map_mul]
    exact L.split (q.out.val * x.val⁻¹) hz
  exact class_eq (localCenter_le L.V A.Z) hm

theorem continuous_placeClass : Continuous L.placeClass := by
  apply (leftQuotient_isOpenQuotientMap (kernel A.Z)).continuous_comp_iff.mp
  let f := L.placeClass ∘ leftQuotientMap (kernel A.Z)
  have h₁ : ContinuousOn f (L.heightGroup : Set H) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let g : L.heightGroup → L.Domain := fun x => ⟨_, x.property⟩
    have hg : Continuous g := ((atPlaces F G L.V).continuous.comp
      (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
    apply ((leftQuotient_isOpenQuotientMap L.centre).continuous.comp hg).congr
    intro x
    exact ((L.placeClass_mk x.val).trans (dite_eq_left (show atPlaces F G L.V x.val.val ∈
      localDomain L.V A.Z from x.property))).symm
  have h₂ : ContinuousOn f (L.heightGroup : Set H)ᶜ := by
    apply (continuousOn_const (c := leftQuotientMap L.centre 1)).congr
    intro x hx
    exact (L.placeClass_mk x).trans (dite_eq_right (show atPlaces F G L.V x.val ∉
      localDomain L.V A.Z from hx))
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x ∈ L.heightGroup
  · exact h₁.continuousAt (L.clopen_heightGroup.isOpen.mem_nhds hx)
  · exact h₂.continuousAt (L.clopen_heightGroup.isClosed.isOpen_compl.mem_nhds hx)

end Langlands.TraceFormula.Ordinary.CentralDatum.Level
