import Langlands.Stabilization.TwistedElliptic.EndoscopicChange
import Langlands.Stabilization.TwistedElliptic.EndoscopicIndex
import Langlands.Stabilization.TwistedElliptic.PairExpansion

/-! # Partitioning stable conorm classes by admissible pairs -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global GaloisH1

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {D : TwistedInnerForm θ L}
  {ω : Character G}

namespace EllipticEndoscopy

/-- A compatible isomorphism takes the source point into the target stable class. -/
def Links (A B : EllipticEndoscopy L) (D : TwistedInnerForm θ L)
    (p : A.M.FPoints D) (q : B.M.FPoints D) : Prop :=
  ∃ w, A.Carries B w ∧ ∃ e, A.Compatible B w e ∧ B.Stable q.val (onPoints e.hom p.val)

/-- Stable classes in the central form coming from elliptic admissible triples. -/
def Relevant (B : EllipticEndoscopy L) (D : TwistedInnerForm θ L)
    (ha : EndoscopicAutomorphismStatement.{u}) (z : B.Classes D ha) : Prop :=
  ∃ U : AdmissibleTriple D, U.A.Links B D U.point z.out

abbrev ConormClasses (B : EllipticEndoscopy L) (D : TwistedInnerForm θ L)
    (ha : EndoscopicAutomorphismStatement.{u}) := {z // B.Relevant D ha z}

variable {A B K : EllipticEndoscopy L} {p : A.M.FPoints D} {q : B.M.FPoints D} {r : K.M.FPoints D}
  {w : A.I.TorusMap B.I} {e : A.M.group ≅ B.M.group}

def Compatible.image (he : A.Compatible B w e) (hw : A.Carries B w) (p : A.M.FPoints D) :
    B.M.FPoints D := ⟨onPoints e.hom p.val,
      (A.M.transport_rational D B.M e (he.preserves D hw) p.val).mpr p.property⟩

theorem Links.symm (h : A.Links B D p q) (ht : EndoscopicTransportStatement.{u})
    (hc : EndoscopicChangeStatement.{u}) (ha : EndoscopicAutomorphismStatement.{u}) :
    B.Links A D q p := by
  obtain ⟨w,hw,e,he,hq⟩ := h
  refine ⟨w.symm,hw.symm ht,e.symm,he.symm,?_⟩
  have k := hq.map (B := A) hc e.symm
  rw [Iso.symm_hom, inverse_apply] at k
  exact (ha D A).1.symm (x := he.symm.image (hw.symm ht) q) (y := p) k

theorem Links.trans (h : A.Links B D p q) (k : B.Links K D q r)
    (ht : EndoscopicTransportStatement.{u}) (hc : EndoscopicChangeStatement.{u})
    (ha : EndoscopicAutomorphismStatement.{u}) : A.Links K D p r := by
  obtain ⟨w,hw,e,he,hq⟩ := h
  obtain ⟨v,hv,d,hd,hr⟩ := k
  refine ⟨_,hw.trans hv ht,_,he.trans hd,?_⟩
  rw [Iso.trans_hom, StableIndexCount.onPoints_comp]
  exact (ha D K).1.trans (x := r) (y := hd.image hv q) (z := hd.image hv (he.image hw p))
    hr (hq.map (B := K) hc d)

end EllipticEndoscopy

/-- Endoscopic representatives for the prescribed bracket. -/
def IsEndoscopicSystem (D : TwistedInnerForm θ L) (ω : Character G) (Q : Set (EllipticEndoscopy L)) :
    Prop := (∀ B ∈ Q, B.Matches D ω) ∧
    ∀ A : EllipticEndoscopy L, A.Matches D ω → ∃! B : Q, A.Equivalent B.val

namespace EndoscopicPartition

open EllipticEndoscopy

/-- Inputs for the reindexing, including all the geometric comparisons. -/
structure Inputs : Prop extends AdmissibleTriple.Inputs.{u} where
  bracket : SpecialBracketStatement.{u}
  change : EndoscopicChangeStatement.{u}
  transport : EndoscopicTransportStatement.{u}
  comparison : EndoscopicEquivalenceStatement.{u}
  triple : AdmissibleTripleStatement.{u}

variable {Q : Set (EllipticEndoscopy L)}

/-- A pair system with a chosen lift to a triple and a comparison with an endoscopic
representative for each member. -/
structure Arrangement (D : TwistedInnerForm θ L) (ω : Character G) (Q : Set (EllipticEndoscopy L)) where
  P : Set (AdmissiblePair D)
  system : IsPairSystem ω P
  lift : P → AdmissibleTriple D
  pair : ∀ a, (lift a).pair = a.val
  target : P → Q
  map : ∀ a, (lift a).A.I.TorusMap (target a).val.I
  carries : ∀ a, (lift a).A.Carries (target a).val (map a)

theorem exists_system (ht : EndoscopicTransportStatement.{u}) (D : TwistedInnerForm θ L)
    (ω : Character G) : ∃ Q, IsEndoscopicSystem D ω Q := by
  have he := EllipticEndoscopy.equivalence (L := L) ht
  let s : Setoid {A : EllipticEndoscopy L // A.Matches D ω} :=
    ⟨fun x y => x.val.Equivalent y.val,⟨fun _ => he.refl _,fun h => he.symm h,fun h k => he.trans h k⟩⟩
  let rep (c : Quotient s) := c.out.val
  refine ⟨Set.range rep,?_,?_⟩
  · rintro _ ⟨c,rfl⟩
    exact c.out.property
  · intro A hA
    let c := Quotient.mk s ⟨A,hA⟩
    refine ⟨⟨rep c,c,rfl⟩,Quotient.exact c.out_eq.symm,?_⟩
    rintro ⟨_,d,rfl⟩ hd
    have h : c = d := (Quotient.sound (s := s) (a := ⟨A,hA⟩) (b := d.out) hd).trans d.out_eq
    exact Subtype.ext (congrArg rep h.symm)

variable (hG : IsConnectedReductive G) (H : Inputs.{u})

include hG H in
theorem exists_arrangement (hQ : IsEndoscopicSystem D ω Q) : Nonempty (Arrangement D ω Q) := by
  obtain ⟨P,hP⟩ := PairExpansion.exists_system hG H.pairs D ω
  choose U hU using fun a : P => AdmissibleTriple.exists_of_pair hG H.toInputs a.val
    (hP.1 _ a.property).1
  let f (a : P) := (U a).pair
  have he := AdmissiblePair.equivalence hG H.pairs D
  have hs : IsPairSystem ω (Set.range f) := by
    constructor
    · rintro _ ⟨a,rfl⟩
      exact ⟨(U a).elliptic,AdmissiblePair.matches_of_equivalent hG H.pairs H.bracket (hU a)
        (hP.1 _ a.property).2⟩
    · intro A hA
      obtain ⟨a,ha,hu⟩ := hP.2 A hA
      refine ⟨⟨f a,a,rfl⟩,he.trans ha (hU a),?_⟩
      rintro ⟨_,b,rfl⟩ hb
      exact Subtype.ext (congrArg f (hu b (he.trans hb (he.symm (hU b)))))
  choose T hT using fun a : Set.range f => show ∃ t : AdmissibleTriple D, t.pair = a.val from by
    obtain ⟨b,hb⟩ := a.property
    exact ⟨U b,hb⟩
  have hm (a : Set.range f) : (T a).A.Matches D ω := by
    apply ((T a).matches_iff hG H.bracket H.restriction ω).mp
    rw [hT]
    exact (hs.1 _ a.property).2
  choose B hB using fun a => (hQ.2 _ (hm a)).exists
  choose w hw using fun a => show ∃ w, (T a).A.Carries (B a).val w from hB a
  exact ⟨⟨_,hs,T,hT,B,w,hw⟩⟩

namespace Arrangement

variable (R : Arrangement D ω Q) (ha : EndoscopicAutomorphismStatement.{u})

abbrev Fiber (a : R.P) :=
  (R.lift a).A.OrbitClasses (R.target a).val (R.map a) D ha (R.lift a).c

abbrev Total (Q : Set (EllipticEndoscopy L)) (D : TwistedInnerForm θ L)
    (ha : EndoscopicAutomorphismStatement.{u}) := Σ B : Q, B.val.ConormClasses D ha

variable (ht : EndoscopicTransportStatement.{u})

include ht in
theorem links (a : R.P) (z : R.Fiber ha a) :
    (R.lift a).A.Links (R.target a).val D (R.lift a).point z.val.out := by
  obtain ⟨u,p,⟨e,he,hp⟩,hz⟩ := z.property
  refine ⟨_,(((R.lift a).A.mem_aut ht _).mp u.property).trans (R.carries a) ht,e,he,?_⟩
  change (R.target a).val.Stable z.val.out.val (onPoints e.hom ((R.lift a).A.M.incl (R.lift a).c))
  rw [hp]
  exact Quotient.exact ((Quotient.out_eq _).trans hz.symm)

include ht in
theorem in_fiber (a : R.P) (z : (R.target a).val.Classes D ha)
    (h : (R.lift a).A.Links (R.target a).val D (R.lift a).point z.out) :
    ∃ t : R.Fiber ha a, t.val = z := by
  obtain ⟨v,hv,e,he,hz⟩ := h
  let u : (R.lift a).A.Aut := ⟨v.trans (R.map a).symm,
    (((R.lift a).A.mem_aut ht _).mpr (hv.trans ((R.carries a).symm ht) ht))⟩
  have hu : u.val.trans (R.map a) = v := by
    apply MulEquiv.ext
    intro x
    exact (R.map a).apply_symm_apply (v x)
  have hp : (R.lift a).A.Image (R.target a).val (R.map a) (R.lift a).c u
      (he.image hv (R.lift a).point).val := ⟨e,hu.symm ▸ he,rfl⟩
  have hq : Quotient.mk ((R.target a).val.stableSetoid D ha) z.out =
      Quotient.mk _ (he.image hv (R.lift a).point) := Quotient.sound hz
  exact ⟨⟨z,u,_,hp,hq.symm.trans (Quotient.out_eq z)⟩,rfl⟩

def assemble (ht : EndoscopicTransportStatement.{u}) (x : Σ a : R.P, R.Fiber ha a) :
    Total Q D ha := ⟨R.target x.1,x.2.val,R.lift x.1,R.links ha ht x.1 x.2⟩

def belongs (a : R.P) (x : Total Q D ha) : Prop :=
  (R.lift a).A.Links x.1.val D (R.lift a).point x.2.val.out

theorem belongs_assemble (x : Σ a : R.P, R.Fiber ha a) :
    R.belongs ha x.1 (R.assemble ha ht x) := R.links ha ht x.1 x.2

include hG H

theorem unique {a b : R.P} {x : Total Q D ha} (h : R.belongs ha a x) (k : R.belongs ha b x) :
    a = b := by
  have ha' := h.trans (k.symm H.transport H.change ha) H.transport H.change ha
  have he := (AdmissibleTriple.corresponds_iff (U := R.lift a) (V := R.lift b)
    hG H.triple H.comparison).mp ha'
  rw [R.pair,R.pair] at he
  exact (R.system.2 _ (R.system.1 _ a.property)).unique
    ((AdmissiblePair.equivalence hG H.pairs D).refl a.val) he

theorem covers (hQ : IsEndoscopicSystem D ω Q) (x : Total Q D ha) :
    ∃ a, R.belongs ha a x := by
  obtain ⟨U,hU⟩ := x.2.property
  have hm := (U.matches_iff hG H.bracket H.restriction ω).mpr
    ((hU.choose_spec.1.matches_iff hG H.change H.transport D ω).mpr (hQ.1 _ x.1.property))
  obtain ⟨a,ha'⟩ := (R.system.2 U.pair ⟨U.elliptic,hm⟩).exists
  have he : (R.lift a).pair.Equivalent U.pair := by
    rw [R.pair]
    exact (AdmissiblePair.equivalence hG H.pairs D).symm ha'
  have hk : (R.lift a).A.Links U.A D (R.lift a).point U.point :=
    (AdmissibleTriple.corresponds_iff hG H.triple H.comparison).mpr he
  exact ⟨a,hk.trans hU H.transport H.change ha⟩

theorem bijective (hQ : IsEndoscopicSystem D ω Q) :
    Function.Bijective (R.assemble ha H.transport) := by
  constructor
  · rintro ⟨a,z⟩ ⟨b,t⟩ h
    have k := R.belongs_assemble ha H.transport ⟨a,z⟩
    rw [h] at k
    have hab : a = b := R.unique hG H ha k (R.belongs_assemble ha H.transport ⟨b,t⟩)
    subst b
    have e : (R.assemble ha H.transport ⟨a,z⟩).2 = (R.assemble ha H.transport ⟨a,t⟩).2 :=
      eq_of_heq (Sigma.mk.inj h).2
    have eq := congrArg Subtype.val e
    exact congrArg (Sigma.mk a) (Subtype.ext eq)
  · rintro ⟨B,z⟩
    obtain ⟨a,k⟩ := R.covers hG H ha hQ ⟨B,z⟩
    have hm := ((R.carries a).symm H.transport).matches hG H.change (hQ.1 _ (R.target a).property)
    have hb : B = R.target a := (hQ.2 _ hm).unique ⟨_,k.choose_spec.1⟩ ⟨_,R.carries a⟩
    subst B
    obtain ⟨t,ht'⟩ := R.in_fiber ha H.transport a z.val k
    exact ⟨⟨a,t⟩,congrArg (Sigma.mk (R.target a)) (Subtype.ext ht')⟩

end Arrangement
end EndoscopicPartition

end Langlands.Stabilization.TwistedElliptic
