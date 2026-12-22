import Langlands.Stabilization.TwistedElliptic.EndoscopicPair
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.ClassFieldTheory.Global.FundamentalClassProof
import Langlands.ClassFieldTheory.Local.LocalRelativeClassFormationProof
import Langlands.Global.NumberFieldAdeleTensorComparison
import Langlands.GroupScheme.Torus.WeilCocharacterTransfer
import Langlands.GroupScheme.Torus.CocharacterFieldTransport
import Langlands.Endoscopy.LocalDuality.AbelianH1
import Langlands.Endoscopy.LocalDuality.Components

/-! # The geometric character of an elliptic endoscopic pair -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField Representation Multiplicative
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.TwistedElliptic

open Global GroupScheme Endoscopy Endoscopy.LocalDuality Endoscopy.TwistedConjugacy
open ClassFieldTheory.Global ClassFieldTheory.Local

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace CoeffComplex

variable {Γ U : Type u} [Group Γ] [TopologicalSpace Γ] [CommGroup U] [MulDistribMulAction Γ U]
    (D : CoeffComplex Γ) (j : U →* D.B) (hj : ∀ σ x, j (σ • x) = D.β σ (j x))
    (hg : ∀ x, D.g (j x) = 1)

/-- Place a continuous cocycle in the middle term. -/
def middleCycle (z : Cocycle Γ U) (hz : IsLocallyConstant z.val) : D.cycles :=
  ⟨(1, fun σ => j (z.val σ), 1), by
    refine ⟨IsLocallyConstant.one, hz.comp j, ?_, ?_, ?_⟩
    · simp
    · intro σ τ
      simp only [Pi.one_apply, map_one, one_mul, z.property, map_mul, hj, mul_comm]
    · intro σ
      simp [hg]⟩

private theorem middle_eq {z w : Cocycle Γ U} (hz : IsLocallyConstant z.val)
    (hw : IsLocallyConstant w.val) (e : lcClass z hz = lcClass w hw) :
    D.classOf (D.middleCycle j hj hg z hz) = D.classOf (D.middleCycle j hj hg w hw) := by
  obtain ⟨a,ha⟩ := Quotient.exact (congrArg Subtype.val e :
    Quotient.mk (cohomologySetoid Γ U) z = Quotient.mk _ w)
  symm
  apply QuotientGroup.eq_iff_div_mem.mpr
  refine ⟨(1, j a), ?_⟩
  change D.boundary (1, j a) = (D.middleCycle j hj hg w hw).val / (D.middleCycle j hj hg z hz).val
  ext <;> simp [middleCycle, boundary, ha, hj, hg, div_eq_mul_inv, mul_assoc, mul_comm,
    mul_left_comm]
  rw [mul_left_comm (j (z.val _)), mul_inv_cancel_left]

private theorem exists_middle (x : StableOrbit.LocallyConstantH1 Γ U) :
    ∃ c : D.H0, ∀ (z : Cocycle Γ U) (hz : IsLocallyConstant z.val),
      lcClass z hz = x → c = D.classOf (D.middleCycle j hj hg z hz) := by
  obtain ⟨w,hw,e⟩ := x.property
  exact ⟨D.classOf (D.middleCycle j hj hg w hw), fun z hz h =>
    D.middle_eq j hj hg hw hz ((Subtype.ext e : lcClass w hw = x).trans h.symm)⟩

/-- The homomorphism on continuous classes induced by `U → ker g`. -/
def fromH1 : StableOrbit.LocallyConstantH1 Γ U →* D.H0 :=
  MonoidHom.mk' (fun x => (D.exists_middle j hj hg x).choose) (by
    intro x y
    obtain ⟨z,hz,h⟩ := x.property
    obtain ⟨w,hw,k⟩ := y.property
    have hx : lcClass z hz = x := Subtype.ext h
    have hy : lcClass w hw = y := Subtype.ext k
    have hm : lcClass (mulCocycle z w) (hz.mul hw) = x * y := by rw [← hx, ← hy]; rfl
    rw [(D.exists_middle j hj hg _).choose_spec _ _ hm,
      (D.exists_middle j hj hg _).choose_spec _ _ hx,
      (D.exists_middle j hj hg _).choose_spec _ _ hy, ← map_mul]
    congr 1
    ext <;> simp [middleCycle, mulCocycle])

theorem fromH1_lcClass (z : Cocycle Γ U) (hz : IsLocallyConstant z.val) :
    D.fromH1 j hj hg (lcClass z hz) = D.classOf (D.middleCycle j hj hg z hz) :=
  (D.exists_middle j hj hg _).choose_spec z hz rfl

end CoeffComplex

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}

namespace Adelic

/-- Normalization by the local arithmetic invariants. -/
def fundamentalClasses : FundamentalClass.ClassFamily.{u} :=
  (fundamentalClass_exists (fun p _ => (localRelativeClassFormation.{u} p).choose)
    fun p _ => ⟨(localRelativeClassFormation.{u} p).choose_spec.2.1,
      (localRelativeClassFormation.{u} p).choose_spec.1⟩).choose

variable (U : CommGroupScheme (Spec (CommRingCat.of F)))

scoped instance classesAction : MulDistribMulAction (Gal F) (Classes U) where
  smul σ x := classAction U σ x
  one_smul x := by change classAction U 1 x = x; rw [map_one]; rfl
  mul_smul σ τ x := by change classAction U (σ * τ) x = _; rw [map_mul]; rfl
  smul_one σ := map_one (classAction U σ)
  smul_mul σ x y := map_mul (classAction U σ) x y

abbrev First := StableOrbit.LocallyConstantH1 (Gal F) (Classes U)

abbrev latticeAction := cocharacterLattice.galoisRepresentation F (AlgebraicClosure F) U

abbrev X := cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F (AlgebraicClosure F))).obj U)

section Splitting

variable (E : Type u) [Field E] [NumberField E] [Algebra F E]
    [Algebra E (AlgebraicClosure F)] [IsScalarTower F E (AlgebraicClosure F)]

/-- Evaluate a cocharacter on an idele, extend to geometric adeles, and project. -/
def ideleValue (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U))
    (b : Ideles E) : Classes U :=
  let a := Units.map (numberFieldAdeleTensorEquiv F E).symm.toAlgHom.toMonoidHom b
  let p := WeilGm.cocharacterValue F E U (CommGroupScheme.groupHom x) (E ⊗[F] Adeles F) a
  proj U (Lie.affineMap U.toGrp (Algebra.TensorProduct.map
    (IsScalarTower.toAlgHom F E (AlgebraicClosure F)) (AlgHom.id F (Adeles F))) p)

/-- The inhomogeneous degree minus one cup product with the fundamental class. -/
def tateCochain [Fintype Gal(E/F)]
    (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U))
    (b : Gal(E/F) × Gal(E/F) → Ideles E) (g : Gal(E/F)) : Classes U :=
  ∏ t : Gal(E/F), ideleValue U E (cocharacterLattice.galoisRepresentation F E U (g * t) x) (b (g,t))

end Splitting

/-- Graph of the cup product, allowing any finite Galois splitting field and
any lift of a representative of the normalized class. -/
def TateImage (ν : X U) (c : First U) : Prop :=
  ∃ (E : Type u) (_ : Field E) (_ : NumberField E) (_ : Algebra F E)
    (_ : Algebra E (AlgebraicClosure F)) (_ : IsScalarTower F E (AlgebraicClosure F))
    (_ : IsGalois F E) (_ : Fintype Gal(E/F)),
    IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U).toGrp ∧
    ∃ (x : cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap F E)).obj U))
      (a : RelativeIdeleCocycle F E) (b : Gal(E/F) × Gal(E/F) → Ideles E),
      cocharacterLattice.towerExtension F E (AlgebraicClosure F) U x = ν ∧
      (∑ g : Gal(E/F), cocharacterLattice.galoisRepresentation F E U g x) = 0 ∧
      a.cohomologyClass = fundamentalClasses F E ∧ (∀ p, QuotientGroup.mk (b p) = a p) ∧
      ∃ (z : Cocycle (Gal F) (Classes U)) (hz : IsLocallyConstant z.val),
        lcClass z hz = c ∧ ∀ σ, z.val σ = tateCochain U E x b (σ.restrictNormal E)

abbrev Quot := Multiplicative (Coinvariants (latticeAction U))

def coinvariant : Multiplicative (X U) →* Quot U :=
  (Coinvariants.mk (latticeAction U)).toAddMonoidHom.toMultiplicative

/-- The normalized identification for anisotropic tori. -/
def Tate : Prop := Finite (Quot U) ∧ ∃! e : Quot U ≃* First U,
  ∀ ν c, e (coinvariant U (ofAdd ν)) = c ↔ TateImage U ν c

end Adelic

/-- Global Tate–Nakayama in the degree and normalization of IV.3. -/
def GeometricCharacterStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] (U : CommGroupScheme (Spec (CommRingCat.of F))),
    IsTorus U.toGrp → IsAnisotropic U.toGrp → Adelic.Tate U

namespace EndoscopicTorus

open Adelic

variable (T : EndoscopicTorus L)

omit [NumberField F] in
theorem r_twist : T.R.r ≫ T.twistT.hom = T.twistSc.hom ≫ T.R.r := by
  have := T.R.maxT.2.1.mono_overHom
  apply Grp.hom_ext
  apply (cancel_mono T.R.t.hom.hom).mp
  rw [← Grp.comp_hom_hom, ← Grp.comp_hom_hom, Category.assoc, T.restricts,
    ← Category.assoc, T.R.r_spec, Category.assoc T.twistSc.hom, T.R.r_spec,
    Category.assoc T.R.tsc, ← T.lifts, ← Category.assoc T.R.tsc, ← T.restrictsSc,
    Category.assoc]

omit [NumberField F] in
/-- The fixed torus maps trivially to `V`. -/
theorem fixed_zero (U : Over (Spec (CommRingCat.of F))) (x : U ⟶ T.Usc.toGrp.X) :
    x ≫ T.j.hom.hom ≫ (T.R.r ≫ T.R.v).hom.hom = 1 := by
  have hf := (T.fixedSc U (x ≫ T.j.hom.hom)).mp ⟨x, rfl⟩
  let y := x ≫ T.j.hom.hom ≫ T.R.r.hom.hom
  have hy : y ≫ T.twistT.hom.hom.hom = y := by
    dsimp only [y]
    rw [Category.assoc, Category.assoc, ← Grp.comp_hom_hom, T.r_twist,
      Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc, hf, Category.assoc]
  have := T.closedImage.mono_overHom
  rw [Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc]
  change y ≫ T.R.v.hom.hom = 1
  apply (cancel_mono T.image.hom.hom).mp
  rw [Category.assoc, T.difference, hy, mul_inv_cancel, MonObj.one_comp]

theorem classMap_zero (x : Classes T.Usc) :
    T.R.tori.classes.g (classMap T.j x) = 1 := by
  induction x using QuotientGroup.induction_on with
  | _ y =>
    change proj T.R.V ((y ≫ T.j.hom.hom) ≫ (T.R.r ≫ T.R.v).hom.hom) = 1
    rw [Category.assoc, T.fixed_zero, map_one]

/-- The arrow from first cohomology in Labesse IV.3. -/
def fromFixed : First T.Usc →* T.R.ClassH0 :=
  T.R.tori.classes.fromH1 (classMap T.j) (classMap_action T.j) T.classMap_zero

variable (h : GeometricCharacterStatement.{u}) (hT : T.Elliptic)

/-- The isomorphism on coinvariants specified by the cup product. -/
def tateEquiv : Adelic.Quot T.Usc ≃* First T.Usc :=
  (h T.Usc T.torusUsc hT).2.choose

theorem tateEquiv_iff (ν : X T.Usc) (c : First T.Usc) :
    T.tateEquiv h hT (coinvariant T.Usc (ofAdd ν)) = c ↔ TateImage T.Usc ν c :=
  (h T.Usc T.torusUsc hT).2.choose_spec.1 ν c

def restrictCharacter : T.R.K →* fixedDual (latticeAction T.Usc) where
  toFun κ := ⟨Circle.toUnits.comp (κ.toMonoidHom.comp
    (T.fromFixed.comp ((T.tateEquiv h hT).toMonoidHom.comp (coinvariant T.Usc)))), by
      intro σ x
      have e : coinvariant T.Usc (ofAdd (latticeAction T.Usc σ x)) = coinvariant T.Usc (ofAdd x) :=
        congrArg ofAdd (Coinvariants.mk_self_apply (latticeAction T.Usc) σ x)
      simp only [MonoidHom.comp_apply, e]⟩
  map_one' := by
    apply Subtype.ext
    ext x
    exact congrArg Units.val (map_one Circle.toUnits)
  map_mul' κ χ := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro x
    exact map_mul Circle.toUnits (κ (T.fromFixed (T.tateEquiv h hT (coinvariant T.Usc x))))
      (χ (T.fromFixed (T.tateEquiv h hT (coinvariant T.Usc x))))

theorem restrictCharacter_apply (κ : T.R.K) {ν : X T.Usc} {c : First T.Usc}
    (hc : TateImage T.Usc ν c) :
    (T.restrictCharacter h hT κ).val (ofAdd ν) = Circle.toUnits (κ (T.fromFixed c)) := by
  rw [← (T.tateEquiv_iff h hT ν c).mpr hc]
  rfl

include h hT in
theorem card_pos : 0 < Nat.card (Adelic.Quot T.Usc) := by
  have := (h T.Usc T.torusUsc hT).1
  exact Nat.card_pos

theorem restrictCharacter_pow (κ : T.R.K) :
    T.restrictCharacter h hT κ ^ Nat.card (Adelic.Quot T.Usc) = 1 := by
  apply Subtype.ext
  apply MonoidHom.ext
  intro x
  change ((T.restrictCharacter h hT κ).val ^ Nat.card (Adelic.Quot T.Usc)) x = 1
  rw [MonoidHom.pow_apply]
  change (Circle.toUnits (κ (T.fromFixed (T.tateEquiv h hT (coinvariant T.Usc x))))) ^ _ = 1
  rw [← map_pow, ← map_pow, ← map_pow, ← map_pow, pow_card_eq_one', map_one, map_one, map_one,
    map_one]

end EndoscopicTorus

/-- Labesse's `κ̄` as an invariant point of the complex dual torus. -/
def EndoscopicPair.kappaBar (E : EndoscopicPair L) (h : GeometricCharacterStatement.{u})
    (hE : E.Elliptic) : fixedDual (Adelic.latticeAction E.torus.Usc) :=
  E.torus.restrictCharacter h hE E.character

end Langlands.Stabilization.TwistedElliptic
