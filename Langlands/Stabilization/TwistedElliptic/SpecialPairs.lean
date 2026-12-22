import Langlands.Stabilization.TwistedElliptic.RationalTransport

/-! # Equivalence of admissible pairs -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer

universe u

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {L : QuasiSplitChart F} {D : TwistedInnerForm θ L}

/-- A special point with the auxiliary choices for its orbital integrals. -/
structure SpecialData (D : TwistedInnerForm θ L) where
  point : Geom L.group
  special : D.IsSpecialPoint point
  model : StableModel L point
  R : TorusResolution model.i
  P : Enlargement model R
  dx : P.Volume D
  normalized : dx.Tamagawa

namespace SpecialData

theorem exists_of_special (hG : IsConnectedReductive G)
    (he : ConnectedEnlargementStatement.{u}) (hm : SpecialMeasureStatement.{u})
    (q : Geom L.group) (hq : D.IsSpecialPoint q) : ∃ X : SpecialData D, X.point = q := by
  obtain ⟨⟨M⟩, hM⟩ := he D q hq
  obtain ⟨⟨R⟩, hR⟩ := hM M
  obtain ⟨P⟩ := hR R
  obtain ⟨dx, hdx, _⟩ := (hm hG D P hq).1
  exact ⟨⟨q,hq,M,R,P,dx,hdx⟩, rfl⟩

variable (X Y : SpecialData D)

abbrev Elliptic : Prop := X.model.Elliptic

/-- The comparison on relative classes must be the one attached to `y`. -/
def Transports (y : Geom L.group) (C : X.R.ClassH0 ≃ₜ* Y.R.ClassH0) : Prop :=
  D.Identifies X.point Y.point y ∧ X.R.Canonical Y.R (fun g => y⁻¹ * g * y) C

def Compatible (y : Geom L.group) (C : X.R.ClassH0 ≃ₜ* Y.R.ClassH0) : Prop :=
  (∀ g z z', X.R.HasInnerAb D g z → Y.R.HasInnerAb D g z' →
    C (X.R.ambientToClasses z) = Y.R.ambientToClasses z') ∧
  ∀ a b, Enlargement.Related D X.P Y.P y a b → C (X.P.classOf D a) = Y.P.classOf D b

end SpecialData

/-- The character is a continuous character of the full relative class group. -/
structure AdmissiblePair (D : TwistedInnerForm θ L) where
  base : SpecialData D
  character : base.R.K

namespace AdmissiblePair

variable (A B : AdmissiblePair D)

def eval (z : A.base.R.ClassH0) : Circle := A.character z

def Matches (ω : Character G) : Prop :=
  ∀ g z, A.base.R.HasInnerAb D g z → A.eval (A.base.R.ambientToClasses z) = ω g

theorem matches_iff (ω : Character G) : A.Matches ω ↔ A.base.R.InnerMatches D A.character ω :=
  Iff.rfl

def orbital (f : Test G) : ℂ := A.base.dx.orbital A.character f

/-- The same conjugator must carry both entries of the pair. -/
def Carries (y : Geom L.group) : Prop :=
  ∃ C : A.base.R.ClassH0 ≃ₜ* B.base.R.ClassH0, A.base.Transports B.base y C ∧
    ∀ z, B.eval (C z) = A.eval z

def Equivalent : Prop := ∃ y, A.Carries B y

end AdmissiblePair

/-- Functoriality and compatibility for the special point comparisons of
IV.3.3 and V.3.2. -/
def SpecialPairsStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (_hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) (X : SpecialData D),
    X.Transports X 1 (ContinuousMulEquiv.refl _) ∧
    ∀ (Y : SpecialData D) (y : Geom L.group),
    (D.Identifies X.point Y.point y → ∃ C, X.Transports Y y C) ∧
    ∀ C, X.Transports Y y C →
      (X.Elliptic ↔ Y.Elliptic) ∧ X.Compatible Y y C ∧ Y.Transports X y⁻¹ C.symm ∧
      ∀ (Z : SpecialData D) (z : Geom L.group) (C' : Y.R.ClassH0 ≃ₜ* Z.R.ClassH0),
        Y.Transports Z z C' → X.Transports Z (y * z) (C.trans C')

namespace AdmissiblePair

variable (hG : IsConnectedReductive G) (ht : SpecialPairsStatement.{u})

private theorem reverse_eval {X Y : Type u} [Mul X] [Mul Y]
    [TopologicalSpace X] [TopologicalSpace Y] (C : X ≃ₜ* Y) (a : X → Circle) (b : Y → Circle)
    (h : ∀ x, b (C x) = a x) : ∀ y, a (C.symm y) = b y :=
  fun y => (h (C.symm y)).symm.trans (congrArg b (C.apply_symm_apply y))

private theorem compose_eval {X Y Z : Type u} [Mul X] [Mul Y] [Mul Z]
    [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] (C : X ≃ₜ* Y) (C' : Y ≃ₜ* Z)
    (a : X → Circle) (b : Y → Circle) (c : Z → Circle)
    (h : ∀ x, b (C x) = a x) (h' : ∀ y, c (C' y) = b y) :
    ∀ x, c (C.trans C' x) = a x := fun x => (h' (C x)).trans (h x)

private theorem match_eval {X Y S T U : Type u} (C : X → Y) (a : X → Circle) (b : Y → Circle)
    (j : S → X) (k : T → Y) (u : U → S → Prop) (v : U → T → Prop) (ω : U → Circle)
    (hu : ∀ g, ∃ s, u g s) (h : ∀ x, b (C x) = a x)
    (hc : ∀ g s t, u g s → v g t → C (j s) = k t) (ha : ∀ g s, u g s → a (j s) = ω g) :
    ∀ g t, v g t → b (k t) = ω g := by
  intro g t ht
  obtain ⟨s,hs⟩ := hu g
  exact (congrArg b (hc g s t hs ht).symm).trans ((h _).trans (ha g s hs))

include hG ht

variable {A B E : AdmissiblePair D} {y z : Geom L.group}

theorem carries_one (A : AdmissiblePair D) : A.Carries A 1 :=
  ⟨_, (ht hG D A.base).1, fun _ => rfl⟩

set_option maxHeartbeats 1500000 in
theorem carries_inv (h : A.Carries B y) : B.Carries A y⁻¹ :=
  h.elim fun C hC => ⟨C.symm, (((ht hG D A.base).2 B.base y).2 C hC.1).2.2.1,
    reverse_eval C A.eval B.eval hC.2⟩

set_option maxHeartbeats 1500000 in
theorem carries_mul (h : A.Carries B y) (h' : B.Carries E z) : A.Carries E (y * z) :=
  h.elim fun C hC => h'.elim fun C' hC' =>
    ⟨C.trans C', (((ht hG D A.base).2 B.base y).2 C hC.1).2.2.2 E.base z C' hC'.1,
      compose_eval C C' A.eval B.eval E.eval hC.2 hC'.2⟩

theorem equivalence (D : TwistedInnerForm θ L) : Equivalence (Equivalent (D := D)) where
  refl A := ⟨1, carries_one hG ht A⟩
  symm := by
    rintro A B ⟨y,hy⟩
    exact ⟨y⁻¹, carries_inv hG ht hy⟩
  trans := by
    rintro A B E ⟨y,hy⟩ ⟨z,hz⟩
    exact ⟨y*z, carries_mul hG ht hy hz⟩

theorem elliptic_iff (h : A.Equivalent B) : A.base.Elliptic ↔ B.base.Elliptic := by
  obtain ⟨y,C,hC,_⟩ := h
  exact (((ht hG D A.base).2 B.base y).2 C hC).1

set_option maxHeartbeats 1500000 in
theorem matches_of_equivalent (hb : SpecialBracketStatement.{u}) (h : A.Equivalent B)
    {ω : Character G} (ha : A.Matches ω) : B.Matches ω := by
  obtain ⟨y,C,hC,hκ⟩ := h
  obtain ⟨b, hB⟩ := (hb hG D A.base.R A.base.special).1
  have hc := (((ht hG D A.base).2 B.base y).2 C hC).2.1.1
  exact match_eval C A.eval B.eval A.base.R.ambientToClasses B.base.R.ambientToClasses
    (A.base.R.HasInnerAb D) (B.base.R.HasInnerAb D) ω
    (fun g => ⟨b g, (hB g _).mpr rfl⟩) hκ hc ha

set_option maxHeartbeats 800000 in
theorem orbital_eq (hm : SpecialMeasureStatement.{u}) (h : A.Equivalent B) (f : Test G) :
    A.orbital f = B.orbital f := by
  obtain ⟨y,C,hC,hκ⟩ := h
  have hc := (((ht hG D A.base).2 B.base y).2 C hC).2.1.2
  have hd := ((hm hG D A.base.P A.base.special).2 A.base.dx A.base.normalized).2.2.1
    B.base.P B.base.dx y B.base.normalized hC.1
  apply A.base.dx.orbital_compare B.base.dx y hd A.character B.character f
  intro a b hab
  exact (hκ _).symm.trans (congrArg B.eval (hc a b hab))

end AdmissiblePair

end Langlands.Stabilization.TwistedElliptic
