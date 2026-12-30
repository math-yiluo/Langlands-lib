import Langlands.Stabilization.TwistedElliptic.GeometricPairTransport
import Langlands.GroupScheme.Rational.SplitTorusCharacterRestriction
import Langlands.GroupScheme.FppfQuotientComparison
import Langlands.GroupScheme.Torus.SplittingAssembly

/-! # Exactness on adelic classes for a quotient by a torus -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Stabilization.TwistedElliptic.TorusResolution.TorusQuotient

open GroupScheme GaloisH1 Adelic PairLift

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 100000

section Field

variable {F : Type u} [Field F] {K T Q D : GroupScheme (Spec (CommRingCat.of F))}

/-- Descend a morphism killing the subgroup that defines an fppf quotient. -/
theorem descend (hT : IsTorus T) (hQ : IsTorus Q) {N : SubgroupFunctor T}
    {q : T ⟶ Q} (hq : RelativeRoot.IsFppfQuotient N q) (f : T ⟶ D)
    (h : ∀ (U : Over (Spec (CommRingCat.of F))) (x : U ⟶ T.X),
      x ∈ N.carrier U → x ≫ f.hom.hom = 1) : ∃ d : Q ⟶ D, q ≫ d = f := by
  have := SplittingAssembly.isAffine_of_isTorus _ hT
  have := SplittingAssembly.isAffine_of_isTorus _ hQ
  have := hq.1
  have := hq.2.1
  have hk : kernelι q ≫ f = 0 := by
    apply Grp.hom_ext
    change (kernelι q).hom.hom ≫ f.hom.hom = 1
    apply h
    rw [← hq.2.2.2]
    exact SubgroupFunctor.mem_range.mpr ⟨𝟙 _, Category.id_comp _⟩
  exact ⟨FpqcHomDescent.hom q f hk, FpqcHomDescent.fac q f hk⟩

/-- A closed immersion of split tori admits a retraction by extending each
coordinate of a splitting of the smaller torus. -/
theorem retraction (hK : IsSplitTorus K) (hT : IsSplitTorus T)
    {j : K ⟶ T} (hj : IsClosedSubgroup j) : ∃ r : T ⟶ K, j ≫ r = 𝟙 K := by
  classical
  have : IsClosedImmersion j.hom.hom.left := hj
  have h := hK.characterRestrict_surjective_of_mono hT j
  obtain ⟨I, hI, ⟨e⟩⟩ := hK
  choose χ hχ using fun i : I => h (Additive.ofMul (e.hom ≫
    Pi.π (fun _ : I => (Gm (Spec (CommRingCat.of F))).toGrp) i))
  let b : T ⟶ splitTorus (Spec (CommRingCat.of F)) I := Pi.lift fun i => (χ i).toMul
  have hb : j ≫ b = e.hom := by
    apply Pi.hom_ext
    intro i
    unfold b
    rw [Category.assoc, Pi.lift_comp_π]
    exact congrArg Additive.toMul (hχ i)
  exact ⟨b ≫ e.inv, by rw [← Category.assoc, hb, Iso.hom_inv_id]⟩

theorem comp_trivial {j : K ⟶ T} {q : T ⟶ Q}
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range j) q) :
    j.hom.hom ≫ q.hom.hom = 1 := by
  apply (mem_range_kernelι_iff q _).mp
  rw [hq.2.2.2]
  exact SubgroupFunctor.mem_range.mpr ⟨𝟙 _, Category.id_comp _⟩

/-- A splitting of the sequence, with the decomposition identity. -/
theorem splitting [IsCommMonObj T.X] (hK : IsSplitTorus K) (hT : IsSplitTorus T)
    (hQ : IsTorus Q) {j : K ⟶ T} (hj : IsClosedSubgroup j) {q : T ⟶ Q}
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range j) q) :
    ∃ (r : T ⟶ K) (s : Q ⟶ T), j ≫ r = 𝟙 K ∧ s ≫ q = 𝟙 Q ∧
      q ≫ s = (𝟙 T) / (r ≫ j) := by
  obtain ⟨r, hr⟩ := retraction hK hT hj
  let f : T ⟶ T := (𝟙 T) / (r ≫ j)
  have he : j.hom.hom ≫ f.hom.hom = 1 := by
    change j.hom.hom ≫ (𝟙 T.X / (r ≫ j).hom.hom) = 1
    rw [GrpObj.comp_div, Category.comp_id, ← Grp.comp_hom_hom, ← Category.assoc, hr,
      Category.id_comp, div_self']
  obtain ⟨s, hs⟩ := descend hT.isTorus hQ hq f (by
    intro U x hx
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
    rw [Category.assoc, he, MonObj.comp_one])
  refine ⟨r, s, hr, FppfQuotientComparison.hom_ext hq ?_, hs⟩
  rw [← Category.assoc, hs, Category.comp_id]
  apply Grp.hom_ext
  change (𝟙 T.X / (r.hom.hom ≫ j.hom.hom)) ≫ q.hom.hom = q.hom.hom
  rw [GrpObj.div_comp, Category.id_comp, Category.assoc, comp_trivial hq,
    MonObj.comp_one, div_one]

end Field

section NumberField

variable {F : Type u} [Field F] [NumberField F]
  {K T Q : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "bc" => GroupScheme.baseChange (toAlgebraicClosure F)

/-- Exactness of the adelic class sequence uses a geometric splitting only.
No equivariance of the splitting is required. -/
theorem classes_exact (hK : IsTorus K.toGrp) (hT : IsTorus T.toGrp) (hQ : IsTorus Q.toGrp)
    {j : K.toGrp ⟶ T.toGrp} (hj : IsClosedSubgroup j) {q : T.toGrp ⟶ Q.toGrp}
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range j) q) :
    Function.Injective (classMap j) ∧
      (∀ x, classMap q x = 1 ↔ x ∈ (classMap j).range) ∧ Function.Surjective (classMap q) := by
  have hK' : IsSplitTorus (overClosure K.toGrp) :=
    Elliptic.DualRealization.isSplitTorus_algebraicClosure K hK
  have hT' : IsSplitTorus (overClosure T.toGrp) :=
    Elliptic.DualRealization.isSplitTorus_algebraicClosure T hT
  have hQ' : IsSplitTorus (overClosure Q.toGrp) :=
    Elliptic.DualRealization.isSplitTorus_algebraicClosure Q hQ
  have hq' := hq.baseChange (toAlgebraicClosure F)
  rw [SubgroupFunctor.range_baseChange] at hq'
  obtain ⟨r,s,hr,hs,he⟩ := splitting hK' hT' hQ'.isTorus (hj.baseChange _) hq'
  have left (x : Classes K) : onClasses r (classMap j x) = x := by
    induction x using QuotientGroup.induction_on with
    | _ y =>
      change proj K (atWide r (wideMap j y)) = proj K y
      rw [← atWide_baseChange, ← atWide_comp, hr, atWide_id]
  have right (x : Classes Q) : classMap q (onClasses s x) = x := by
    induction x using QuotientGroup.induction_on with
    | _ y =>
      change proj Q (wideMap q (atWide s y)) = proj Q y
      rw [← atWide_baseChange, ← atWide_comp, hs, atWide_id]
  have decomp (x : Classes T) : onClasses s (classMap q x) = x / classMap j (onClasses r x) := by
    induction x using QuotientGroup.induction_on with
    | _ y =>
      change proj T (atWide s (wideMap q y)) = proj T y / proj T (wideMap j (atWide r y))
      rw [← atWide_baseChange, ← atWide_comp, he, atWide_div, atWide_id, atWide_comp,
        atWide_baseChange, map_div]
  refine ⟨Function.LeftInverse.injective left, ?_, Function.RightInverse.surjective right⟩
  intro x
  constructor
  · intro hx
    have hd := decomp x
    rw [hx, map_one, eq_comm, div_eq_one] at hd
    exact ⟨onClasses r x, hd.symm⟩
  · rintro ⟨y, rfl⟩
    induction y using QuotientGroup.induction_on with
    | _ y =>
      change proj Q ((y ≫ j.hom.hom) ≫ q.hom.hom) = 1
      rw [Category.assoc, comp_trivial hq, MonObj.comp_one, map_one]

end NumberField
end Langlands.Stabilization.TwistedElliptic.TorusResolution.TorusQuotient
