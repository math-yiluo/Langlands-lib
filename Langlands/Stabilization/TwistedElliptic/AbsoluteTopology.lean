import Langlands.Stabilization.TwistedElliptic.AbsoluteLevel
import Langlands.Stabilization.Ordinary.Local.WeilLevelAbelianizationProof
import Langlands.Global.AdelicGroupPolish
import Langlands.Global.PrincipalAdelesDiscreteProof
import Langlands.Global.AdelesLocallyCompactProof

/-! # Topology of the absolute Weil group and its field subgroups -/

noncomputable section

open NumberField Topology TopologicalSpace
open scoped NumberField

namespace Langlands.Stabilization.TwistedElliptic.WeilTower

open _root_.Langlands.Global ClassFieldTheory.Global
open NormalizedTwoCocycle

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 3000

universe u

private theorem principal_closed (K : Type u) [Field K] [NumberField K] :
    IsClosed (principalIdeles K : Set (Ideles K)) := by
  let Z : Set (Adeles K) := Units.val '' (principalIdeles K : Set (Ideles K))
  have hZ : Z ⊆ principalAdeles K := by
    rintro _ ⟨x,⟨a,rfl⟩,rfl⟩
    exact ⟨(a : K),rfl⟩
  let Y : Set (principalAdeles K) := Subtype.val ⁻¹' Z
  have : DiscreteTopology (principalAdeles K) := principalAdeles_discreteTopology K
  have hY : IsClosed Y := isClosed_discrete _
  have he : (Subtype.val : principalAdeles K → Adeles K) '' Y = Z :=
    Set.image_preimage_eq_of_subset (fun z hz => ⟨⟨z,hZ hz⟩,rfl⟩)
  have hz : IsClosed Z := he ▸
    (principalAdeles_isClosed K).isClosedEmbedding_subtypeVal.isClosedMap Y hY
  have hpre : (Units.val : Ideles K → Adeles K) ⁻¹' Z = principalIdeles K :=
    Set.preimage_image_eq _ Units.val_injective
  rw [← hpre]
  exact hz.preimage Units.continuous_val

theorem ideleClasses_polish (K : Type u) [Field K] [NumberField K] :
    PolishSpace (IdeleClasses K) := by
  have : T2Space (Adeles K) := adeles_t2Space K
  have : SecondCountableTopology (Adeles K) := adeles_secondCountableTopology K
  have : LocallyCompactSpace (Adeles K) := adeles_locallyCompactSpace K
  have : LocallyCompactSpace (Ideles K) := Units.isClosedEmbedding_embedProduct.locallyCompactSpace
  have : SecondCountableTopology (Adeles K)ᵐᵒᵖ := MulOpposite.opHomeomorph.symm.secondCountableTopology
  have : SecondCountableTopology (Ideles K) := Units.isEmbedding_embedProduct.secondCountableTopology
  have : IsClosed (principalIdeles K : Set (Ideles K)) := principal_closed K
  exact locallyCompactGroup_polishSpace _

attribute [local instance] relativeIdeleClassAction FiniteGaloisLayer.galoisTopology

variable {F Ω : Type u} [Field F] [NumberField F] [Field Ω] [Algebra F Ω]
  {c : FundamentalClass.ClassFamily.{u}} {h : FundamentalClass.Restriction c}
  (S : WeilMapSystem c F Ω h) (K : FiniteGaloisIntermediateField F Ω)

theorem relative_polish (c : FundamentalClass.ClassFamily.{u}) :
    PolishSpace (RelativeWeilGroup c F K) := by
  have : PolishSpace (IdeleClasses K) := ideleClasses_polish K
  have : DiscreteTopology (K ≃ₐ[F] K) := ⟨rfl⟩
  let e := Extension.homeomorphProd (ClassExtension.representative (c F K))
  exact e.isClosedEmbedding.polishSpace

theorem absolute_polish : PolishSpace S.WeilGroup := by
  have := countable_levels F Ω
  have : ∀ K : FiniteGaloisIntermediateField F Ω, PolishSpace (RelativeWeilGroup c F K) :=
    fun K => relative_polish K c
  have hclosed : IsClosed (S.weilSubgroup :
      Set (∀ K : FiniteGaloisIntermediateField F Ω, RelativeWeilGroup c F K)) := by
    change IsClosed {x : ∀ K : FiniteGaloisIntermediateField F Ω, RelativeWeilGroup c F K |
      ∀ ⦃K L : FiniteGaloisIntermediateField F Ω⦄ (e : K ≤ L), S.map e (x L) = x K}
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun K => isClosed_iInter fun L => isClosed_iInter fun e =>
      isClosed_eq ((S.map e).continuous.comp (continuous_apply L)) (continuous_apply K)
  exact hclosed.polishSpace

theorem absolute_baire : BaireSpace S.WeilGroup := by
  have := absolute_polish S
  infer_instance

variable [IsGalois F Ω]

theorem level_kernel :
    (S.toLevel K).toMonoidHom.ker =
      (⁅S.fieldSubgroup K.1, S.fieldSubgroup K.1⁆).topologicalClosure := by
  rw [S.fieldSubgroup_layer_eq_ker]
  exact (Ordinary.Local.weilLevelAbelianization c F Ω h S (Local.WeilAbelianization.level_surjective S) K).2

/-- The idèle class at a finite Galois layer of an element fixing that layer. -/
def fieldClass : S.fieldSubgroup K.1 →ₜ* IdeleClasses K where
  toFun w := (S.toLevel K w.val).left
  map_one' := by rw [Subgroup.coe_one, map_one]; rfl
  map_mul' w v := by
    have e : (S.toLevel K w.val).right = 1 := (S.mem_fieldSubgroup_layer_iff K _).mp w.property
    rw [Subgroup.coe_mul, map_mul, Extension.mul_left, e, one_smul,
      NormalizedTwoCocycle.one_left]
    exact mul_one (M := IdeleClasses K) ((S.toLevel K w.val).left * (S.toLevel K v.val).left)
  continuous_toFun :=
    (Extension.continuous_left (ClassExtension.representative (c F K))).comp
      ((S.toLevel K).continuous.comp continuous_subtype_val)

theorem inclusion_fieldClass (w : S.fieldSubgroup K.1) :
    RelativeWeilGroup.inclusion c F K (fieldClass S K w) = S.toLevel K w.val := by
  apply Extension.ext
  · rfl
  · exact ((S.mem_fieldSubgroup_layer_iff K _).mp w.property).symm

theorem fieldClass_surjective : Function.Surjective (fieldClass S K) := by
  intro a
  obtain ⟨w,hw⟩ := Local.WeilAbelianization.level_surjective S K (RelativeWeilGroup.inclusion c F K a)
  have hmem : w ∈ S.fieldSubgroup K.1 := by
    rw [S.mem_fieldSubgroup_layer_iff,hw]
    rfl
  exact ⟨⟨w,hmem⟩, (RelativeWeilGroup.inclusion_injective c F K)
    ((inclusion_fieldClass S K ⟨w,hmem⟩).trans hw)⟩

theorem fieldClass_open : IsOpenMap (fieldClass S K) := by
  have ho := (Ordinary.Local.weilLevelAbelianization c F Ω h S (Local.WeilAbelianization.level_surjective S) K).1
  intro U hU
  have e : fieldClass S K '' U = (RelativeWeilGroup.inclusion c F K) ⁻¹'
      (S.toLevel K '' (Subtype.val '' U)) := by
    ext a
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact ⟨_,⟨w,hw,rfl⟩,(inclusion_fieldClass S K w).symm⟩
    · rintro ⟨_,⟨w,hw,rfl⟩,he⟩
      exact ⟨w,hw,(RelativeWeilGroup.inclusion_injective c F K)
        ((inclusion_fieldClass S K w).trans he)⟩
  rw [e]
  exact (ho _ ((S.isOpen_fieldSubgroup K.1).isOpenMap_subtype_val _ hU)).preimage
    (RelativeWeilGroup.continuousInclusion c F K).continuous

end Langlands.Stabilization.TwistedElliptic.WeilTower
