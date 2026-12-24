import Langlands.Stabilization.TwistedElliptic.EndoscopicWeyl

/-! # Mœglin–Waldspurger VII.1.1 in a quasi-split chart -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GaloisH1 Centralizer

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [CharZero F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}

namespace MW

/-- Geometric Borel subgroup in coefficient coordinates. -/
def borel (P : L.PreservedPair 1) : Subgroup (Geom L.group) :=
  (rationalPoints.map P.b).range.map (geomEquiv L.group).toMonoidHom

/-- The quasi-split based torus, with the action of the pinned twist. -/
structure Frame (L : QuasiSplitChart F) where
  T : EndoscopicTorus L
  geometric : T.Geometric
  faithful : T.WeylProperties
  P : L.PreservedPair 1
  torus : T.incl.range = L.pairTorus 1 P
  rational : ∀ (σ : Gal F) (g : Geom L.group), σ • g ∈ borel P ↔ g ∈ borel P
  lifts : ∀ w ∈ T.weyl, ∃ n, T.Carries T n w ∧ geomAut L.twist n = n

namespace Frame

variable (A : Frame L)

/-- A normalizer representative identifies two twisted points and the Borels
of their connected centralizers. The source Borel may first undergo Galois transport. -/
def Based (n : Geom L.group) (σ : Gal F) (q r : Geom L.group) : Prop :=
  (geomChart L.twist).conj n⁻¹ (σ • q) = r ∧
    ∀ g ∈ L.connectedPoints q, n * (σ • g) * n⁻¹ ∈ borel A.P ↔ g ∈ borel A.P

/-- The subgroup of the ambient Weyl group induced by the connected centralizer. -/
def localWeyl (q : Geom L.group) : Subgroup (MulAut A.T.Target) where
  carrier := {w | ∃ x ∈ L.connectedPoints q, A.T.Carries A.T x w}
  one_mem' := ⟨1,(L.connectedPoints q).one_mem,A.T.carries_one⟩
  mul_mem' := by
    rintro a b ⟨x,hx,ha⟩ ⟨y,hy,hb⟩
    exact ⟨x * y,(L.connectedPoints q).mul_mem hx hy,hb.trans ha⟩
  inv_mem' := by
    rintro a ⟨x,hx,ha⟩
    exact ⟨x⁻¹,(L.connectedPoints q).inv_mem hx,ha.symm⟩

theorem localWeyl_le (q : Geom L.group) : A.localWeyl q ≤ A.T.weyl := by
  rintro w ⟨x,_,h⟩
  exact ⟨x,h⟩

omit [CharZero F] in
/-- Lift a Weyl transporter between coinvariants to a transporter of twisted points. -/
theorem lift {q r : Geom L.group} {a b : A.T.Target} (hq : A.T.Represents q a)
    (hr : A.T.Represents r b) {w : MulAut A.T.Target} (hw : w ∈ A.T.weyl) (h : w a = b) :
    ∃ n, A.T.Carries A.T n w ∧ (geomChart L.twist).conj n⁻¹ q = r := by
  obtain ⟨x,hx,hf⟩ := A.lifts w hw
  obtain ⟨y,hy,he⟩ := hx.represents hq
  obtain ⟨z,hz,hb⟩ := hr
  obtain ⟨t,ht⟩ := (A.T.conorm_eq_iff A.geometric y z).mp (he.trans (h.trans hb.symm))
  have hi := (A.faithful.2 (A.T.incl t)).mpr ⟨t,rfl⟩
  refine ⟨(A.T.incl t)⁻¹ * x,?_,?_⟩
  · exact hx.trans hi.symm
  change (A.T.incl t)⁻¹ * A.T.incl y * geomAut L.twist (A.T.incl t) = A.T.incl z at ht
  change ((A.T.incl t)⁻¹ * x)⁻¹⁻¹ * q * geomAut L.twist ((A.T.incl t)⁻¹ * x)⁻¹ = _
  rw [hy,hz] at ht
  rw [inv_inv,mul_inv_rev,inv_inv,map_mul,map_inv,hf,← ht]; group

end Frame

/-- Condition (1) of VII.1.1. The contracted product is written using the
chosen geometric origin, so Galois descent has the central translation. -/
structure Raw (A : Frame L) (D : TwistedInnerForm θ L) where
  mu : A.T.Target
  ω : Gal F → MulAut A.T.Target
  weyl : ∀ σ, ω σ ∈ A.T.weyl
  continuous : IsLocallyConstant ω
  cocycle : ∀ σ τ, ω (σ * τ) = ω σ * A.T.gal σ * ω τ * (A.T.gal σ)⁻¹
  fixes : ∀ σ, ω σ (σ • mu) = A.T.centralTwist D σ * mu

variable {A : Frame L} {D : TwistedInnerForm θ L}

namespace Raw

variable (p r : Raw A D)

/-- The action on the torus before the central translation. -/
def action : Gal F →* MulAut A.T.Target :=
  MonoidHom.mk' (fun σ => p.ω σ * A.T.gal σ) (by
    intro σ τ
    rw [p.cocycle, map_mul]; group)

/-- Condition (2), written with the Borel of the connected centralizer. -/
def Positive : Prop :=
  ∀ q, A.T.Represents q p.mu → ∀ σ, ∃ n, A.T.Carries A.T n (p.ω σ) ∧
    A.Based n σ q (D.z σ * q)

/-- The pointwise left cosets by the Weyl group of the connected centralizer. -/
def SameCosets : Prop :=
  p.mu = r.mu ∧ ∀ q, A.T.Represents q p.mu → ∀ σ, r.ω σ * (p.ω σ)⁻¹ ∈ A.localWeyl q

/-- The change of coordinates by a twist-fixed Weyl element. -/
def Carries (w : MulAut A.T.Target) : Prop :=
  w ∈ A.T.weyl ∧ w p.mu = r.mu ∧ ∀ σ, w * p.action σ = r.action σ * w

omit [CharZero F] in
theorem carries_iff (w : MulAut A.T.Target) : p.Carries r w ↔
    w ∈ A.T.weyl ∧ w p.mu = r.mu ∧
    ∀ σ, r.ω σ = w * p.ω σ * A.T.gal σ * w⁻¹ * (A.T.gal σ)⁻¹ := by
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply forall_congr'
  intro σ
  change w * (p.ω σ * A.T.gal σ) = r.ω σ * A.T.gal σ * w ↔ _
  rw [← mul_assoc, eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq]
  exact eq_comm

def Conjugate : Prop := ∃ w, p.Carries r w

omit [CharZero F] in
theorem equivalence (A : Frame L) (D : TwistedInnerForm θ L) :
    Equivalence (fun p r : Raw A D => p.Conjugate r) := by
  constructor
  · intro p
    exact ⟨1,A.T.weyl.one_mem,rfl,fun _ => by simp⟩
  · rintro p r ⟨w,hw,he,h⟩
    refine ⟨w⁻¹,A.T.weyl.inv_mem hw,?_,fun σ => ?_⟩
    · rw [← he]; exact w.symm_apply_apply _
    · rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h, mul_inv_cancel_right]
  · rintro p r s ⟨w,hw,he,h⟩ ⟨v,hv,hf,k⟩
    refine ⟨v * w,A.T.weyl.mul_mem hv hw,?_,fun σ => ?_⟩
    · exact (congrArg v he).trans hf
    · rw [mul_assoc, h, ← mul_assoc, k, mul_assoc]

omit [CharZero F] in
/-- The fixed-point condition supplies a normalizer transporter for each Galois element. -/
theorem transport (q : Geom L.group) (hq : A.T.Represents q p.mu) (σ : Gal F) :
    ∃ n, A.T.Carries A.T n (p.ω σ) ∧
      (geomChart L.twist).conj n⁻¹ (σ • q) = D.z σ * q := by
  refine A.lift ?_ ?_ (p.weyl σ) (p.fixes σ)
  · obtain ⟨a,rfl,ha⟩ := hq
    rw [← ha]
    exact ⟨σ • a,A.T.incl_smul σ a,A.T.conorm_smul σ a⟩
  · obtain ⟨a,rfl,ha⟩ := hq
    rw [← ha]
    obtain ⟨b,hb,hc⟩ := A.T.centralTwist_represents D A.geometric σ
    exact ⟨b * a,by rw [map_mul,hb],by rw [map_mul,hc]⟩

/-- Conjugacy after allowing the local Weyl corrections of VII.1.1 (4)(iii). -/
def ConjugateModulo : Prop := ∃ s : Raw A D, p.Conjugate s ∧ s.SameCosets r

/-- A conjugating Weyl element carrying the positive systems as in (4)(ii). -/
def BasedConjugate : Prop := ∃ w, p.Carries r w ∧
  ∀ q q', A.T.Represents q p.mu → A.T.Represents q' r.mu →
    ∃ n, A.T.Carries A.T n w ∧ A.Based n 1 q q'

end Raw

/-- The representatives preserving positive systems. -/
abbrev Parameter (A : Frame L) (D : TwistedInnerForm θ L) := {p : Raw A D // p.Positive}

def conjugacy (A : Frame L) (D : TwistedInnerForm θ L) : Setoid (Parameter A D) :=
  Setoid.comap Subtype.val ⟨_,Raw.equivalence A D⟩

/-- Conjugacy classes of parameters in VII.1.1. -/
abbrev Stab (A : Frame L) (D : TwistedInnerForm θ L) := Quotient (conjugacy A D)

theorem class_eq_iff (p r : Parameter A D) :
    Quotient.mk (conjugacy A D) p = Quotient.mk _ r ↔ p.val.Conjugate r.val :=
  Quotient.eq

end MW

/-- Mœglin–Waldspurger VII.1.1 (3)–(4) and existence of the frame. -/
def MWParametersStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] (L : QuasiSplitChart F),
    Nonempty (MW.Frame L) ∧ ∀ A : MW.Frame L,
      (∀ (a : A.T.Target) (q r : Geom L.group), A.T.Represents q a → A.T.Represents r a →
        A.localWeyl q = A.localWeyl r) ∧
      ∀ {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} (D : TwistedInnerForm θ L),
        (∀ p : MW.Raw A D, ∃! r : MW.Parameter A D, p.SameCosets r.val) ∧
        ∀ p r : MW.Parameter A D,
          (p.val.Conjugate r.val ↔ p.val.BasedConjugate r.val) ∧
          (p.val.Conjugate r.val ↔ p.val.ConjugateModulo r.val)

end Langlands.Stabilization.TwistedElliptic
