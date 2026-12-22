import Langlands.Stabilization.TwistedElliptic.SpecialPairs
import Langlands.Stabilization.TwistedElliptic.SpecialComparison

/-! # Fixed components and stabilizers of admissible pairs -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer

universe u

namespace ComponentCount

variable {U K : Type*} [Group U] (I : Subgroup U)

/-- Cosets `I y` with some representative satisfying `P`. -/
abbrev Classes (P : U → Prop) :=
  {c : Quotient (QuotientGroup.rightRel I) // ∃ y, P y ∧ Quotient.mk _ y = c}

private def shift (y : U) :
    Quotient (QuotientGroup.rightRel I) → Quotient (QuotientGroup.rightRel I) :=
  Quotient.map (fun x => x * y) (by
    intro x z hx
    apply (QuotientGroup.rightRel_apply (s := I)).mpr
    simpa only [mul_inv_rev, mul_assoc, mul_inv_cancel_left] using
      (QuotientGroup.rightRel_apply (s := I)).mp hx)

private theorem shift_inv (y : U) (c : Quotient (QuotientGroup.rightRel I)) :
    shift I y⁻¹ (shift I y c) = c := by
  induction c using Quotient.inductionOn with
  | _ x =>
    change Quotient.mk _ (x * y * y⁻¹) = Quotient.mk _ x
    rw [mul_inv_cancel_right]

/-- Decomposition by the target of a transporter. Right multiplication by
a representative gives the bijection from the stabilizer to each fibre. -/
theorem decompose (P : U → Prop) (R : K → K → U → Prop) (a : K)
    (hm : ∀ {b c d x y}, R b c x → R c d y → R b d (x*y))
    (hi : ∀ {b c x}, R b c x → R c b x⁻¹)
    (hp : ∀ {b x}, R a b x → P x) (he : ∀ x, P x → ∃ b, R a b x)
    (hu : ∀ {b c x y}, R a b x → R a c y → y * x⁻¹ ∈ I → b = c) :
    Nonempty (({b : K // ∃ x, R a b x} × Classes I (R a a)) ≃ Classes I P) := by
  let T := {b : K // ∃ x, R a b x}
  let r : T → U := fun b => b.property.choose
  have hr (b : T) : R a b.val (r b) := b.property.choose_spec
  let f : T × Classes I (R a a) → Classes I P := fun p =>
    ⟨shift I (r p.1) p.2.val, by
      obtain ⟨x,hx,ex⟩ := p.2.property
      exact ⟨x * r p.1, hp (hm hx (hr _)), congrArg (shift I (r p.1)) ex⟩⟩
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩⟩
  · rintro ⟨b,v⟩ ⟨c,w⟩ h
    have h' : shift I (r b) v.val = shift I (r c) w.val := congrArg Subtype.val h
    have e : b = c := by
      obtain ⟨x,hx,ex⟩ := v.property
      obtain ⟨y,hy,ey⟩ := w.property
      rw [← ex, ← ey] at h'
      apply Subtype.ext
      apply hu (hm hx (hr b)) (hm hy (hr c))
      exact (QuotientGroup.rightRel_apply (s := I)).mp (Quotient.exact h')
    subst c
    have hv := congrArg (shift I (r b)⁻¹) h'
    rw [shift_inv, shift_inv] at hv
    exact Prod.ext rfl (Subtype.ext hv)
  · rintro ⟨c,x,hx,rfl⟩
    obtain ⟨b,hb⟩ := he x hx
    let t : T := ⟨b,x,hb⟩
    refine ⟨(t, ⟨Quotient.mk _ (x * (r t)⁻¹), _, hm hb (hi (hr t)), rfl⟩), ?_⟩
    apply Subtype.ext
    change Quotient.mk _ (x * (r t)⁻¹ * r t) = Quotient.mk _ x
    rw [inv_mul_cancel_right]

theorem transport {A B : Type u} [CommGroup A] [CommGroup B]
    [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalGroup A] [IsTopologicalGroup B]
    (C : A ≃ₜ* B) (κ : PontryaginDual A) :
    ∃! ν : PontryaginDual B, ∀ z, ν (C z) = κ z := by
  refine ⟨(pullCharacters C).symm κ, ?_, ?_⟩
  · exact fun z => congrArg (fun χ : PontryaginDual A => χ z) ((pullCharacters C).apply_symm_apply κ)
  · intro ν h
    apply (pullCharacters C).injective
    rw [Equiv.apply_symm_apply]
    exact PontryaginDual.ext h

theorem eval_unique {A B : Type u} [Mul A] [Mul B] [TopologicalSpace A] [TopologicalSpace B]
    {C E : A ≃ₜ* B} (h : C = E) (a : A → Circle) (b c : B → Circle)
    (hb : ∀ z, b (C z) = a z) (hc : ∀ z, c (E z) = a z) : ∀ z, b z = c z := by
  subst E
  intro z
  obtain ⟨x,rfl⟩ := C.surjective z
  exact (hb x).trans (hc x).symm

end ComponentCount

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {L : QuasiSplitChart F} {D : TwistedInnerForm θ L}

namespace SpecialData

variable (X : SpecialData D)

def pair (κ : X.R.K) : AdmissiblePair D := ⟨X,κ⟩

/-- Fixed cosets of the full geometric centralizer with the descent of
the special pair. -/
abbrev Components := ComponentCount.Classes (L.I X.point) (D.Identifies X.point X.point)

abbrev Fix (κ : X.R.K) := ComponentCount.Classes (L.I X.point)
  ((X.pair κ).Carries (X.pair κ))

abbrev Orbit (κ : X.R.K) := {ν : X.R.K // (X.pair κ).Equivalent (X.pair ν)}

def index : ℕ := Nat.card X.Components

def pairIndex (κ : X.R.K) : ℕ := Nat.card (X.Fix κ)

def multiplicity (κ : X.R.K) : ℕ := Nat.card (X.Orbit κ)

/-- Conjugation by `y` transports fixed components. -/
def Compares (Y : SpecialData D) (y : Geom L.group) : Prop :=
  ∃ e : X.Components ≃ Y.Components, ∀ c x, Quotient.mk _ x = c.val →
    Quotient.mk _ (y⁻¹ * x * y) = (e c).val

def ComparesRational (hG : IsConnectedReductive G) (p : rationalPoints G)
    (w : Geom L.group) : Prop :=
  ∃ e : FixedComponents hG θ p ≃ X.Components, ∀ c x, Quotient.mk _ x = c.val.val →
    Quotient.mk _ (w * geomIso D.groupIso x * w⁻¹) = (e c).val

end SpecialData

/-- Geometric input to the first count of IV.3.5 and to the change of
representatives in V.3.2. -/
def SpecialIndexStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) (X : SpecialData D),
    Finite X.Components ∧
    (∀ t ∈ L.I X.point, X.Transports X t (ContinuousMulEquiv.refl _)) ∧
    (∀ (Y : SpecialData D) y, D.Identifies X.point Y.point y → X.Compares Y y) ∧
    ∀ (p : rationalPoints G) (A : LPair D) (w : Geom L.group),
      A.point = X.point → A.Special → D.translate w (geometricPoint p) = A.point →
      D.translatedCochain w = A.a → X.ComparesRational hG p w

namespace SpecialData

variable (hG : IsConnectedReductive G) (ht : SpecialPairsStatement.{u})
  (hi : SpecialIndexStatement.{u}) (X : SpecialData D)

set_option maxHeartbeats 1200000 in
include hG ht in
theorem carries_exists (Y : SpecialData D) (y : Geom L.group)
    (hy : D.Identifies X.point Y.point y) (κ : X.R.K) :
    ∃ ν : Y.R.K, (X.pair κ).Carries (Y.pair ν) y := by
  obtain ⟨C,hC⟩ := (((ht hG D X).2 Y y).1 hy)
  obtain ⟨ν,hν⟩ := (ComponentCount.transport C κ).exists
  exact ⟨ν, C, hC, hν⟩

set_option maxHeartbeats 1800000 in
theorem carries_unique (Y : SpecialData D) (y : Geom L.group) {κ : X.R.K} {ν ρ : Y.R.K}
    (h : (X.pair κ).Carries (Y.pair ν) y) (h' : (X.pair κ).Carries (Y.pair ρ) y) :
    ν = ρ := by
  obtain ⟨C,hC,hκ⟩ := h
  obtain ⟨E,hE,hκ'⟩ := h'
  have e := X.R.canonical_unique Y.R hC.2 hE.2
  exact PontryaginDual.ext (ComponentCount.eval_unique e (X.pair κ).eval
    (Y.pair ν).eval (Y.pair ρ).eval hκ hκ')

include hG hi in
theorem index_eq (Y : SpecialData D) (h : D.StablyConjugateSpecial X.point Y.point) :
    X.index = Y.index := by
  obtain ⟨y,hy⟩ := D.stable_iff_identifies.mp h
  obtain ⟨e,_⟩ := (hi hG D X).2.2.1 Y y hy
  exact Nat.card_congr e

include hG hi in
theorem index_rational (p : rationalPoints G) (hp : D.SpecialPrenorm p X.point) :
    X.index = tildeIota hG θ p := by
  obtain ⟨A,hA,hs,w,hw,hw'⟩ := hp
  obtain ⟨e,_⟩ := (hi hG D X).2.2.2 p A w hA hs hw hw'
  exact Nat.card_congr e.symm

include hG hi ht

theorem decomposition (κ : X.R.K) : Nonempty ((X.Orbit κ × X.Fix κ) ≃ X.Components) := by
  apply ComponentCount.decompose (L.I X.point) (D.Identifies X.point X.point)
    (fun a b => (X.pair a).Carries (X.pair b)) κ
  · exact fun h h' => AdmissiblePair.carries_mul hG ht h h'
  · exact fun h => AdmissiblePair.carries_inv hG ht h
  · rintro _ _ ⟨_,hc,_⟩
    exact hc.1
  · exact fun x hx => carries_exists hG ht X X x hx κ
  · intro b c x y hb hc h
    have hh : (X.pair κ).Carries (X.pair κ) (y * x⁻¹) :=
      ⟨_, (hi hG D X).2.1 _ h, fun _ => rfl⟩
    have hb' := AdmissiblePair.carries_mul hG ht hh hb
    rw [inv_mul_cancel_right] at hb'
    exact carries_unique X X y hb' hc

theorem index_factor (κ : X.R.K) : X.index = X.multiplicity κ * X.pairIndex κ := by
  obtain ⟨e⟩ := decomposition hG ht hi X κ
  exact (Nat.card_congr e.symm).trans (Nat.card_prod _ _)

theorem index_pos : 0 < X.index := by
  have h := AdmissiblePair.carries_one hG ht (X.pair 1)
  obtain ⟨_,hc,_⟩ := h
  have : Nonempty X.Components := ⟨⟨Quotient.mk _ 1, 1, hc.1, rfl⟩⟩
  have := (hi hG D X).1
  exact Nat.card_pos

theorem multiplicity_pos (κ : X.R.K) : 0 < X.multiplicity κ :=
  Nat.pos_of_mul_pos_right ((index_factor hG ht hi X κ) ▸ index_pos hG ht hi X)

theorem pairIndex_pos (κ : X.R.K) : 0 < X.pairIndex κ :=
  Nat.pos_of_mul_pos_left ((index_factor hG ht hi X κ) ▸ index_pos hG ht hi X)

end SpecialData

end Langlands.Stabilization.TwistedElliptic
