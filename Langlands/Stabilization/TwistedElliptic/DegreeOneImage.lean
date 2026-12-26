import Langlands.Stabilization.TwistedElliptic.EndoscopicRestriction

/-! # The degree-one cokernel as an image in the relative complex -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic.TorusResolution

open GroupScheme Adelic

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] [NumberField F] {I G : GroupScheme (Spec (CommRingCat.of F))}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] {i : I ⟶ G} (R : TorusResolution i)

/-- Adelically valued degree-two classes of the first torus. -/
def shiftedCover : CoeffComplex (Gal F) where
  A := Classes R.Ssc
  B := PUnit.{u+1}
  C := PUnit.{u+1}
  α := classAction R.Ssc
  β := 1
  «γ» := 1
  f := 1
  g := 1
  naturalF _ _ := Subsingleton.elim _ _
  naturalG _ _ := Subsingleton.elim _ _
  complex _ := Subsingleton.elim _ _

/-- The shifted two-term complex of the last two tori in the resolution. -/
def shiftedPair : CoeffComplex (Gal F) where
  A := Classes R.Tsc
  B := Classes R.V
  C := PUnit.{u+1}
  α := classAction R.Tsc
  β := classAction R.V
  «γ» := 1
  f := classMap (R.r ≫ R.v)
  g := 1
  naturalF := classMap_action _
  naturalG _ _ := Subsingleton.elim _ _
  complex _ := Subsingleton.elim _ _

local instance coverB : Subsingleton R.shiftedCover.B := inferInstanceAs (Subsingleton PUnit.{u+1})
local instance coverC : Subsingleton R.shiftedCover.C := inferInstanceAs (Subsingleton PUnit.{u+1})
local instance pairC : Subsingleton R.shiftedPair.C := inferInstanceAs (Subsingleton PUnit.{u+1})
local instance ambientC : Subsingleton R.shiftedAmbient.C := inferInstanceAs (Subsingleton PUnit.{u+1})

/-- The map on classes induced by the simply connected inclusion. -/
def coverToPair : R.shiftedCover.Map R.shiftedPair where
  a := classMap R.f
  b := 1
  c := 1
  actA := classMap_action _
  actB _ _ := (map_one _).symm
  actC _ _ := Subsingleton.elim _ _
  squareF x := (R.tori.classes.complex x).symm
  squareG _ := Subsingleton.elim _ _

/-- The quotient morphism `T → V` together with the identity on `Tsc`. -/
def ambientToPair : R.shiftedAmbient.Map R.shiftedPair where
  a := MonoidHom.id _
  b := classMap R.v
  c := 1
  actA _ _ := rfl
  actB := classMap_action _
  actC _ _ := Subsingleton.elim _ _
  squareF x := classMap_comp R.r R.v x
  squareG _ := Subsingleton.elim _ _

/-- Classes in degree one of the two-term pair modulo the contribution of
degree two of `Ssc`. This keeps only the part represented on the last two tori. -/
abbrev PairQuotient := R.shiftedPair.H0 ⧸ R.coverToPair.onH0.range

def degreeOneMap : R.AmbientClassH1 →* R.PairQuotient :=
  (QuotientGroup.mk' R.coverToPair.onH0.range).comp R.ambientToPair.onH0

private theorem trivial_of_stable (h : R.StableClassH1) :
    R.degreeOneMap (R.shiftedInclusion.onH0 h) = 1 := by
  induction h using QuotientGroup.induction_on with
  | _ x =>
    obtain ⟨⟨a, b, c⟩, ha, hb, h₁, h₂, h₃⟩ := x
    change Gal F × Gal F → Classes R.Ssc at a
    change Gal F → Classes R.T at b
    change Classes R.V at c
    let x : R.shiftedStable.classes.cycles := ⟨(a, b, c), ha, hb, h₁, h₂, h₃⟩
    let y : R.shiftedCover.cycles := ⟨(a, 1, 1),
      ⟨ha, IsLocallyConstant.one, h₁, fun _ _ => Subsingleton.elim _ _,
        fun _ => Subsingleton.elim _ _⟩⟩
    apply (QuotientGroup.eq_one_iff _).mpr
    refine ⟨R.shiftedCover.classOf y, ?_⟩
    change R.shiftedPair.classOf (R.coverToPair.cycles y) =
      R.shiftedPair.classOf (R.ambientToPair.cycles (R.shiftedInclusion.cycles x))
    symm
    apply QuotientGroup.eq_iff_div_mem.mpr
    change ∃ z, R.shiftedPair.boundary z =
      R.ambientToPair.triples (R.shiftedInclusion.triples x.val) / R.coverToPair.triples y.val
    refine ⟨(1, c), Prod.ext ?_ (Prod.ext ?_ (Subsingleton.elim _ _))⟩
    · funext p
      change classAction R.Tsc p.1 1 * 1 / 1 =
        classMap R.f (a p) / classMap R.f (a p)
      rw [map_one, one_mul, div_self', div_self']
    · funext σ
      change classMap (R.r ≫ R.v) 1 * classAction R.V σ c / c = classMap R.v (b σ) / 1
      have h : classAction R.V σ c = classMap R.v (b σ) * c := h₃ σ
      rw [map_one, one_mul, h, mul_div_cancel_right, div_one]

private theorem stable_of_trivial (h : R.AmbientClassH1) (hh : R.degreeOneMap h = 1) :
    h ∈ R.shiftedInclusion.onH0.range := by
  induction h using QuotientGroup.induction_on with
  | _ y =>
    obtain ⟨q, hq⟩ := (QuotientGroup.eq_one_iff _).mp hh
    induction q using QuotientGroup.induction_on with
    | _ x =>
      change R.shiftedPair.classOf (R.coverToPair.cycles x) =
        R.shiftedPair.classOf (R.ambientToPair.cycles y) at hq
      have hb := QuotientGroup.eq_iff_div_mem.mp hq.symm
      change ∃ z, R.shiftedPair.boundary z =
        R.ambientToPair.triples y.val / R.coverToPair.triples x.val at hb
      obtain ⟨⟨u, c⟩, hu⟩ := hb
      change LocallyConstant (Gal F) (Classes R.Tsc) at u
      change Classes R.V at c
      let a : Gal F × Gal F → Classes R.Ssc := x.val.1
      let b : Gal F → Classes R.T := y.val.2.1
      let d : Gal F × Gal F → Classes R.Tsc := y.val.1
      let m := fun σ => b σ / classMap R.r (u σ)
      have ha (σ τ) : classAction R.Tsc σ (u τ) * u σ / u (σ * τ) =
          d (σ, τ) / classMap R.f (a (σ, τ)) :=
        congrFun (congrArg Prod.fst hu) (σ, τ)
      have hc (σ) : classMap (R.r ≫ R.v) (u σ) * classAction R.V σ c / c =
          classMap R.v (b σ) / 1 := congrFun (congrArg (fun z => z.2.1) hu) σ
      have hm : R.shiftedStable.classes.IsCycle (a, m, c) := by
        have hb' : IsLocallyConstant b := y.property.2.1
        refine ⟨x.property.1, hb'.div (u.isLocallyConstant.comp (classMap R.r)),
          x.property.2.2.1, ?_, ?_⟩
        · intro σ τ
          have he : classAction R.T σ (b τ) * b σ =
            classMap R.r (d (σ, τ)) * b (σ * τ) := y.property.2.2.2.1 σ τ
          have he' := congrArg (classMap R.r) (ha σ τ)
          rw [map_div, map_mul, classMap_action, map_div, classMap_comp] at he'
          change classAction R.T σ (m τ) * m σ = classMap (R.f ≫ R.r) (a (σ,τ)) * m (σ * τ)
          unfold m
          rw [map_div, div_mul_div_comm, he]
          rw [div_eq_iff_eq_mul.mp he', mul_div_mul_comm, div_div_cancel]
        · intro σ
          have h := hc σ
          rw [div_one, div_eq_iff_eq_mul] at h
          change classAction R.V σ c = classMap R.v (m σ) * c
          unfold m
          rw [map_div, classMap_comp]
          exact mul_left_cancel (a := classMap (R.r ≫ R.v) (u σ)) (h.trans (by
            rw [← mul_assoc, mul_div_cancel]))
      let z : R.shiftedStable.classes.cycles := ⟨(a, m, c), hm⟩
      refine ⟨R.shiftedStable.classes.classOf z, ?_⟩
      change R.shiftedAmbient.classOf (R.shiftedInclusion.cycles z) = R.shiftedAmbient.classOf y
      symm
      apply QuotientGroup.eq_iff_div_mem.mpr
      change ∃ w, R.shiftedAmbient.boundary w = y.val / R.shiftedInclusion.triples z.val
      refine ⟨(u, 1), Prod.ext ?_ (Prod.ext ?_ (Subsingleton.elim _ _))⟩
      · funext p
        exact ha p.1 p.2
      · funext σ
        change classMap R.r (u σ) * classAction R.T σ 1 / 1 = b σ / (b σ / classMap R.r (u σ))
        rw [map_one, mul_one, div_one, div_div_cancel]

theorem degreeOneMap_ker : R.degreeOneMap.ker = R.shiftedInclusion.onH0.range := by
  ext h
  exact ⟨R.stable_of_trivial h, fun ⟨z, h'⟩ => h' ▸ R.trivial_of_stable z⟩

/-- The image of the ambient classes in the pair quotient measures the
obstruction to lifting to the shifted stable complex. -/
def degreeOneEquiv : R.DegreeOneCokernel ≃* R.degreeOneMap.range :=
  (QuotientGroup.quotientMulEquivOfEq R.degreeOneMap_ker.symm).trans
    (QuotientGroup.quotientKerEquivRange R.degreeOneMap)

end Langlands.Stabilization.TwistedElliptic.TorusResolution
