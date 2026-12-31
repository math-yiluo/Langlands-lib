import Langlands.Stabilization.TwistedElliptic.CriterionLocalCocharacters
import Langlands.Stabilization.TwistedElliptic.CriterionTorusApproximation
import Langlands.GroupScheme.Rational.NumberFieldAnisotropicMaximalTorusProof
import Langlands.GroupScheme.Rational.InnerFormTrivialityBaseChange
import Langlands.Geometry.Building.KPZeroDatumConstruction

/-! # Choosing the maximal torus for a quasi-split group -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj NumberField NumberField.LiesOver

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GroupScheme.TorusPointsTensorGalois Global Global.AdelicFunctoriality
open Endoscopy.LocalDuality GaloisCohomology Adelic
open scoped Global.AdelicFunctoriality.FiniteExtension

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

/-- The local existence requirement at infinite places. -/
def ArchimedeanTorusStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] (v : NumberField.InfinitePlace F)
    (H : GroupScheme (Spec (CommRingCat.of v.Completion))),
    IsSimplyConnected H → IsQuasiSplit H →
    ∃ (S : CommGroupScheme (Spec (CommRingCat.of v.Completion))) (s : S.toGrp ⟶ H),
      IsMaximalTorus s ∧ ArchimedeanNorm S

/-- The conclusion of `TorusChoiceStatement` for quasi-split groups. -/
def QuasiSplitTorusChoiceStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F))),
    IsSimplyConnected G → IsQuasiSplit G → ∀ L D : FiniteGaloisIntermediateField F (AlgebraicClosure F),
    ∃ E : FiniteGaloisIntermediateField F (AlgebraicClosure F), D ≤ E ∧ ∃ h : L.1 ≤ E.1,
      letI : Algebra L E := (IntermediateField.inclusion h).toAlgebra
      haveI : IsScalarTower F L E := IsScalarTower.of_algebraMap_eq fun _ => rfl
      haveI : NumberField L := NumberField.of_module_finite F L
      haveI : NumberField E := NumberField.of_module_finite F E
      ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (t : T.toGrp ⟶ G), IsMaximalTorus t ∧
        IsSplitTorus (baseChanged F E T).toGrp ∧
        LocalLatticeConditions F L E (latticeRepresentation F E T)

namespace Adelic

/-- Apply the local elliptic torus theorem to the simply connected cover,
then identify the cover with the given simply connected group. -/
private theorem finite_torus {K : Type u} [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    (G : GroupScheme (Spec (CommRingCat.of K))) (hG : IsSimplyConnected G)
    (hq : IsQuasiSplit G) :
    ∃ (S : CommGroupScheme (Spec (CommRingCat.of K))) (s : S.toGrp ⟶ G),
      IsMaximalTorus s ∧ ∀ ν : cocharacterLattice S, ν = 0 := by
  let E := AlgebraicClosure K
  obtain ⟨a,ha⟩ := localEllipticTorus K E G hq
  have hid : IsDerivedSubgroup (𝟙 G) :=
    ⟨(derivedSubgroup_total_admissible G).1,
      (SubgroupFunctor.range_id G).trans (semisimplePerfect K G hG.isSemisimple).symm⟩
  let e : a.derived ≅ G :=
    a.isCover.isDerivedSubgroup.isRepresentedBy.isoOfIsRepresentedBy hid.isRepresentedBy
  have hπ := a.isCover.isSimplyConnectedCover
  have : IsIso (a.covering ≫ e.hom) :=
    hG.central_isogeny_isIso _ _ hπ.isSimplyConnected.isSemisimple
      (hπ.isCentralIsogeny.comp_iso e)
  refine ⟨a.scTorus, _, a.scInclusion_isMaximalTorus.comp_iso (asIso (a.covering ≫ e.hom)), ?_⟩
  intro ν
  apply cocharacterLattice.algebraBaseChange_injective K E a.scTorus
  rw [map_zero]
  exact ha _ (fun σ => cocharacterLattice.galoisRepresentation_baseChange K E a.scTorus σ ν)

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

private theorem finite_torus_at (hG : IsSimplyConnected G) (hq : IsQuasiSplit G)
    (v : Global.FinitePlace F) :
    ∃ (S : CommGroupScheme (Spec (CommRingCat.of (FiniteCompletion F v))))
      (s : S.toGrp ⟶ (GroupScheme.baseChange (algebraBaseMap F (FiniteCompletion F v))).obj G),
      IsMaximalTorus s ∧ ∀ ν : cocharacterLattice S, ν = 0 := by
  let K := FiniteCompletion F v
  have : CharZero K := charZero_of_injective_ringHom (algebraMap F K).injective
  let : ValuativeRel K := (CompletionPadic.topologicalData v).valuativeRel
  have : IsNonarchimedeanLocalField K := (CompletionPadic.topologicalData v).localField
  exact finite_torus (K := K) _ (isSimplyConnectedFieldExtension F K G hG) hq.fieldExtension

omit [NumberField F] in
private theorem split_above (T : CommGroupScheme (Spec (CommRingCat.of F))) (hT : IsTorus T.toGrp)
    (L D : FiniteGaloisIntermediateField F (AlgebraicClosure F)) :
    ∃ E : FiniteGaloisIntermediateField F (AlgebraicClosure F), D ≤ E ∧ L.1 ≤ E.1 ∧
      IsSplitTorus (baseChanged F E T).toGrp := by
  obtain ⟨A,hA,hg,hs⟩ := Geometry.Building.exists_finiteGaloisSplittingField_inside
    (AlgebraicClosure F) T.toGrp hT
  let B : FiniteGaloisIntermediateField F (AlgebraicClosure F) :=
    { toIntermediateField := A, finiteDimensional := hA, isGalois := hg }
  let E := B ⊔ (L ⊔ D)
  have h : A ≤ E.1 := show B ≤ E from le_sup_left
  let : Algebra A E := (IntermediateField.inclusion h).toAlgebra
  have : IsScalarTower F A E := .of_algebraMap_eq fun _ => rfl
  exact ⟨E,le_sup_of_le_right le_sup_right,show L ≤ E from le_sup_of_le_right le_sup_left,
    IsSplitTorus.baseChange_fieldTower F A E T.toGrp hs⟩

/-- Choose the local tori only at the finite places required by the argument
field, together with one auxiliary place and all infinite places. -/
theorem quasiSplitTorusChoice_of_archimedean (ha : ArchimedeanTorusStatement.{u}) :
    QuasiSplitTorusChoiceStatement.{u} := by
  classical
  intro F _ _ G hG hq L D
  have : NumberField L := NumberField.of_module_finite F L
  let w := fun v : Global.FinitePlace F => (placeAbove L v).val
  have hw (v : Global.FinitePlace F) : (w v).asIdeal.LiesOver v.asIdeal := (placeAbove L v).property
  let : Infinite (Global.FinitePlace F) := numberField_finitePlaces_infinite F
  let v₀ : Global.FinitePlace F := Classical.arbitrary _
  let W := insert v₀ (finite_setOf_ramified_wf w).toFinset
  choose S s hs hn using fun v : NumberField.InfinitePlace F =>
    ha v _ (isSimplyConnectedFieldExtension F v.Completion G hG) hq.fieldExtension
  choose R r hr hz using fun v : W => finite_torus_at hG hq v.val
  obtain ⟨T,t,ht,hi,hf⟩ := simultaneousTorusApproximation hq.isConnectedReductive W S s hs R r hr
  obtain ⟨E,hDE,hLE,hT⟩ := split_above T ht.1 L D
  refine ⟨E,hDE,hLE,?_⟩
  let : Algebra L E := (IntermediateField.inclusion hLE).toAlgebra
  have : IsScalarTower F L E := .of_algebraMap_eq fun _ => rfl
  have : NumberField E := NumberField.of_module_finite F E
  let q := fun v : Global.FinitePlace F => (placeAbove E (w v)).val
  have hqw (v : Global.FinitePlace F) : (q v).asIdeal.LiesOver (w v).asIdeal :=
    (placeAbove E (w v)).property
  have hqv (v : Global.FinitePlace F) : (q v).asIdeal.LiesOver v.asIdeal :=
    Ideal.LiesOver.trans (q v).asIdeal (w v).asIdeal v.asIdeal
  choose i hi' using fun v : NumberField.InfinitePlace F =>
    NumberField.InfinitePlace.comap_surjective (k := F) (K := E) v
  refine ⟨T,t,ht,hT,w,q,i,v₀,hi',hw,hqw,⟨hqv,?_⟩,?_⟩
  · intro v hv
    have hv' : v ∈ W := Finset.mem_insert.mpr (hv.imp_right fun he => Set.Finite.mem_toFinset _ |>.mpr he)
    let a : W := ⟨v,hv'⟩
    exact finite_cocharacters hT v (q v) (hr a).1 (hf a).some (hz a)
  · intro v
    have : (i v).LiesOver v := ⟨congrArg Subtype.val (hi' v)⟩
    exact infinite_cocharacters hT v (i v) (hi v).some (hn v)

end Adelic

end Langlands.Stabilization.TwistedElliptic
