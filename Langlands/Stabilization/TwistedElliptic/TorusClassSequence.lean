import Langlands.Stabilization.TwistedElliptic.AdelicCohomology
import Langlands.Stabilization.Elliptic.AdelicTorusDuality

/-! # The adelic-class sequence for a morphism of tori -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic.TorusClass

open GroupScheme Adelic Elliptic Endoscopy Endoscopy.LocalDuality TwistedConjugacy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type} [Field F] [NumberField F]
  {S T : CommGroupScheme (Spec (CommRingCat.of F))} (f : S.toGrp ⟶ T.toGrp)

/-- The degree-two term of the sequence. -/
def single (S : CommGroupScheme (Spec (CommRingCat.of F))) : CoeffComplex (Gal F) where
  A := Classes S
  B := PUnit
  C := PUnit
  α := classAction S
  β := 1
  «γ» := 1
  f := 1
  g := 1
  naturalF _ _ := Subsingleton.elim _ _
  naturalG _ _ := Subsingleton.elim _ _
  complex _ := Subsingleton.elim _ _

/-- The shifted pair with adelic-class coefficients. -/
def pair : CoeffComplex (Gal F) where
  A := Classes S
  B := Classes T
  C := PUnit
  α := classAction S
  β := classAction T
  «γ» := 1
  f := classMap f
  g := 1
  naturalF := classMap_action f
  naturalG _ _ := Subsingleton.elim _ _
  complex _ := Subsingleton.elim _ _

local instance singleB : Subsingleton (single S).B := inferInstanceAs (Subsingleton PUnit)
local instance singleC : Subsingleton (single S).C := inferInstanceAs (Subsingleton PUnit)
local instance pairC : Subsingleton (pair f).C := inferInstanceAs (Subsingleton PUnit)

def project : (pair f).Map (single S) where
  a := MonoidHom.id _
  b := 1
  c := 1
  actA _ _ := rfl
  actB _ _ := Subsingleton.elim _ _
  actC _ _ := Subsingleton.elim _ _
  squareF _ := Subsingleton.elim _ _
  squareG _ := Subsingleton.elim _ _

def singleMap : (single S).Map (single T) where
  a := classMap f
  b := 1
  c := 1
  actA := classMap_action f
  actB _ _ := Subsingleton.elim _ _
  actC _ _ := Subsingleton.elim _ _
  squareF _ := Subsingleton.elim _ _
  squareG _ := Subsingleton.elim _ _

theorem smul_eq (σ : Gal F) (x : TorusAdeleQuotient F T) :
    σ • x = classAction T σ x := rfl

abbrev coeffMap : TorusAdeleQuotient F S →* TorusAdeleQuotient F T := classMap f

def mapOne : TorusAdeleH1 F S →* TorusAdeleH1 F T :=
  mapContinuousH1Hom (Γ := Gal F) (G := TorusAdeleQuotient F S)
    (H := TorusAdeleQuotient F T) (coeffMap f) (classMap_action f)

private abbrev Z (T : CommGroupScheme (Spec (CommRingCat.of F))) :=
  Cocycle (Gal F) (TorusAdeleQuotient F T)

def cycle (z : Cocycle (Gal F) (TorusAdeleQuotient F T))
    (hz : IsLocallyConstant z.val) : (pair f).cycles :=
  ⟨(1, z.val, 1), IsLocallyConstant.one, hz, by simp, by
    intro σ τ
    change σ • z.val τ * z.val σ = coeffMap f 1 * z.val (σ * τ)
    rw [map_one, one_mul, z.property, mul_comm], fun _ => Subsingleton.elim _ _⟩

private theorem cycle_congr {z t : Z T} (hz : IsLocallyConstant z.val)
    (ht : IsLocallyConstant t.val) (h : lcClass z hz = lcClass t ht) :
    (pair f).classOf (cycle f z hz) = (pair f).classOf (cycle f t ht) := by
  obtain ⟨a, ha⟩ := Quotient.exact (congrArg Subtype.val h)
  symm
  apply QuotientGroup.eq_iff_div_mem.mpr
  change ∃ x, (pair f).boundary x = (cycle f t ht).val / (cycle f z hz).val
  refine ⟨(1, a), Prod.ext ?_ (Prod.ext ?_ (Subsingleton.elim _ _))⟩
  · funext p
    change classAction S p.1 1 * 1 / 1 = 1 / 1
    rw [map_one, mul_one]
  · funext σ
    change coeffMap f 1 * σ • a / a = t.val σ / z.val σ
    rw [map_one, one_mul, ha]
    rw [eq_div_iff_mul_eq', div_eq_mul_inv]
    ac_rfl

private theorem exists_rep (x : TorusAdeleH1 F T) :
    ∃ (z : Z T) (hz : IsLocallyConstant z.val), lcClass z hz = x := by
  obtain ⟨z, hz, he⟩ := x.property
  exact ⟨z, hz, Subtype.ext he⟩

private def edgeFun (x : TorusAdeleH1 F T) : (pair f).H0 :=
  (pair f).classOf (cycle f (exists_rep x).choose (exists_rep x).choose_spec.choose)

private theorem edgeFun_mk (z : Z T) (hz : IsLocallyConstant z.val) :
    edgeFun f (lcClass z hz) = (pair f).classOf (cycle f z hz) :=
  cycle_congr f _ _ (exists_rep (lcClass z hz)).choose_spec.choose_spec

/-- Include a torus cocycle as the second coordinate of a total cocycle. -/
def edge : TorusAdeleH1 F T →* (pair f).H0 :=
  MonoidHom.mk' (edgeFun f) (by
    intro x y
    obtain ⟨z, hz, rfl⟩ := exists_rep x
    obtain ⟨t, ht, rfl⟩ := exists_rep y
    change edgeFun f (lcClass (mulCocycle z t) (hz.mul ht)) = _
    rw [edgeFun_mk, edgeFun_mk, edgeFun_mk, ← map_mul]
    apply congrArg (pair f).classOf
    exact Subtype.ext (Prod.ext (one_mul _).symm (Prod.ext rfl (Subsingleton.elim _ _))))

theorem edge_mk (z : Cocycle (Gal F) (TorusAdeleQuotient F T)) (hz : IsLocallyConstant z.val) :
    edge f (lcClass z hz) = (pair f).classOf (cycle f z hz) := edgeFun_mk f z hz

theorem edge_ker : (edge f).ker = (mapOne f).range := by
  ext x
  constructor
  · obtain ⟨z, hz, rfl⟩ := exists_rep x
    rw [MonoidHom.mem_ker, edge_mk]
    intro h
    have hm := (QuotientGroup.eq_one_iff _).mp h
    change ∃ y, (pair f).boundary y = (cycle f z hz).val at hm
    obtain ⟨⟨u, c⟩, hu⟩ := hm
    change LocallyConstant (Gal F) (TorusAdeleQuotient F S) at u
    change TorusAdeleQuotient F T at c
    let t : Z S := ⟨u, fun σ τ => by
      have ha : σ • u τ * u σ / u (σ * τ) = 1 :=
        congrFun (congrArg Prod.fst hu) (σ, τ)
      rw [mul_comm]
      exact (div_eq_one.mp ha).symm⟩
    refine ⟨lcClass t u.isLocallyConstant, Subtype.ext (Quotient.sound ⟨c, fun σ => ?_⟩)⟩
    have hb : coeffMap f (u σ) * σ • c / c = z.val σ :=
      congrFun (congrArg (fun w => w.2.1) hu) σ
    change z.val σ = c⁻¹ * coeffMap f (u σ) * σ • c
    rw [← hb, div_eq_mul_inv]
    ac_rfl
  · rintro ⟨y, rfl⟩
    obtain ⟨z, hz, rfl⟩ := exists_rep y
    let t : Z T := mapCocycle (G := TorusAdeleQuotient F S) (H := TorusAdeleQuotient F T)
      (coeffMap f) (classMap_action f) z
    change edge f (lcClass t (hz.comp (coeffMap f))) = 1
    rw [edge_mk]
    apply (QuotientGroup.eq_one_iff _).mpr
    change ∃ y, (pair f).boundary y = (cycle f t (hz.comp (coeffMap f))).val
    refine ⟨(⟨z.val, hz⟩, 1), Prod.ext ?_ (Prod.ext ?_ (Subsingleton.elim _ _))⟩
    · funext p
      change p.1 • z.val p.2 * z.val p.1 / z.val (p.1 * p.2) = 1
      rw [z.property, mul_comm, div_self']
    · funext σ
      change classMap f (z.val σ) * classAction T σ 1 / 1 = classMap f (z.val σ)
      rw [map_one, mul_one, div_one]

theorem project_ker : (project f).onH0.ker = (edge f).range := by
  ext x
  constructor
  · induction x using QuotientGroup.induction_on with
    | _ y =>
      intro h
      change (single S).classOf ((project f).cycles y) = 1 at h
      have hm := (QuotientGroup.eq_one_iff _).mp h
      change ∃ w, (single S).boundary w = (project f).triples y.val at hm
      obtain ⟨⟨u, _⟩, hu⟩ := hm
      change LocallyConstant (Gal F) (TorusAdeleQuotient F S) at u
      let a : Gal F × Gal F → TorusAdeleQuotient F S := y.val.1
      let b : Gal F → TorusAdeleQuotient F T := y.val.2.1
      have ha (σ τ : Gal F) : σ • u τ * u σ / u (σ * τ) = a (σ, τ) :=
        congrFun (congrArg Prod.fst hu) (σ, τ)
      have hb (σ τ : Gal F) : σ • b τ * b σ = coeffMap f (a (σ, τ)) * b (σ * τ) :=
        y.property.2.2.2.1 σ τ
      have hf (σ : Gal F) (d : TorusAdeleQuotient F S) :
          coeffMap f (σ • d) = σ • coeffMap f d := classMap_action f σ d
      let z : Z T := ⟨fun σ => b σ / coeffMap f (u σ), fun σ τ => by
        rw [smul_div', div_mul_div_comm, mul_comm (b σ), hb, ← ha, map_div, map_mul, hf,
          mul_comm (coeffMap f (u σ))]
        rw [eq_div_iff_mul_eq', div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm (b (σ * τ))]⟩
      have hz : IsLocallyConstant z.val :=
        IsLocallyConstant.div y.property.2.1 (u.isLocallyConstant.comp (coeffMap f))
      refine ⟨lcClass z hz, ?_⟩
      rw [edge_mk]
      symm
      apply QuotientGroup.eq_iff_div_mem.mpr
      change ∃ w, (pair f).boundary w = y.val / (cycle f z hz).val
      refine ⟨(u, 1), Prod.ext ?_ (Prod.ext ?_ (Subsingleton.elim _ _))⟩
      · funext p
        change p.1 • u p.2 * u p.1 / u (p.1 * p.2) = a (p.1, p.2) / 1
        rw [ha, div_one]
      · funext σ
        change classMap f (u σ) * classAction T σ 1 / 1 =
          (b σ / (b σ / coeffMap f (u σ)) : TorusAdeleQuotient F T)
        rw [map_one, mul_one, div_one, div_div_cancel]
        rfl
  · rintro ⟨y, rfl⟩
    obtain ⟨z, hz, rfl⟩ := exists_rep y
    rw [MonoidHom.mem_ker, edge_mk]
    change (single S).classOf ((project f).cycles (cycle f z hz)) = 1
    rw [← map_one (single S).classOf]
    apply congrArg (single S).classOf
    exact Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))

theorem singleMap_ker : (singleMap f).onH0.ker = (project f).onH0.range := by
  ext x
  constructor
  · induction x using QuotientGroup.induction_on with
    | _ y =>
      intro h
      change (single T).classOf ((singleMap f).cycles y) = 1 at h
      have hm := (QuotientGroup.eq_one_iff _).mp h
      change ∃ w, (single T).boundary w = (singleMap f).triples y.val at hm
      obtain ⟨⟨u, _⟩, hu⟩ := hm
      change LocallyConstant (Gal F) (Classes T) at u
      let a : Gal F × Gal F → Classes S := y.val.1
      have ha (σ τ) : classAction T σ (u τ) * u σ / u (σ * τ) = classMap f (a (σ, τ)) :=
        congrFun (congrArg Prod.fst hu) (σ, τ)
      let z : (pair f).cycles := ⟨(a, u, 1), y.property.1, u.isLocallyConstant,
        y.property.2.2.1, fun σ τ => (div_eq_iff_eq_mul.mp (ha σ τ)),
        fun _ => Subsingleton.elim _ _⟩
      refine ⟨(pair f).classOf z, ?_⟩
      change (single S).classOf ((project f).cycles z) = (single S).classOf y
      exact congrArg (single S).classOf (Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _)))
  · rintro ⟨y, rfl⟩
    induction y using QuotientGroup.induction_on with
    | _ z =>
      change (single T).classOf ((singleMap f).cycles ((project f).cycles z)) = 1
      apply (QuotientGroup.eq_one_iff _).mpr
      change ∃ w, (single T).boundary w = (singleMap f).triples ((project f).triples z.val)
      refine ⟨(⟨z.val.2.1, z.property.2.1⟩, 1), Prod.ext ?_ (Subsingleton.elim _ _)⟩
      funext p
      exact div_eq_iff_eq_mul.mpr (z.property.2.2.2.1 p.1 p.2)

variable {S' T' : CommGroupScheme (Spec (CommRingCat.of F))} (g : S'.toGrp ⟶ T'.toGrp)
  (φ : (pair f).Map (pair g))

theorem edge_natural (v : T.toGrp ⟶ T'.toGrp) (hv : ∀ t, φ.b t = classMap v t)
    (x : TorusAdeleH1 F T) : φ.onH0 (edge f x) = edge g (mapOne v x) := by
  obtain ⟨z, hz, rfl⟩ := exists_rep x
  let t : Z T' := mapCocycle (G := TorusAdeleQuotient F T) (H := TorusAdeleQuotient F T')
    (coeffMap v) (classMap_action v) z
  have ht : IsLocallyConstant t.val := hz.comp (coeffMap v)
  change φ.onH0 (edge f (lcClass z hz)) = edge g (lcClass t ht)
  rw [edge_mk, edge_mk]
  change (pair g).classOf (φ.cycles (cycle f z hz)) = _
  refine congrArg (pair g).classOf (Subtype.ext (Prod.ext ?_ (Prod.ext ?_ (Subsingleton.elim _ _))))
  · funext p
    exact map_one φ.a
  · funext σ
    exact hv (z.val σ)

theorem project_natural (u : S.toGrp ⟶ S'.toGrp) (hu : ∀ s, φ.a s = classMap u s)
    (x : (pair f).H0) :
    (project g).onH0 (φ.onH0 x) = (singleMap u).onH0 ((project f).onH0 x) := by
  induction x using QuotientGroup.induction_on with
  | _ z =>
    change (single S').classOf ((project g).cycles (φ.cycles z)) =
      (single S').classOf ((singleMap u).cycles ((project f).cycles z))
    refine congrArg (single S').classOf (Subtype.ext (Prod.ext ?_ (Subsingleton.elim _ _)))
    funext p
    exact hu (z.val.1 p)

end Langlands.Stabilization.TwistedElliptic.TorusClass
