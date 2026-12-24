import Langlands.Stabilization.TwistedElliptic.MWParameters
import Langlands.Stabilization.TwistedElliptic.PairExpansion

/-! # Semisimple stable classes, Labesse pairs and MW parameters -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G}
  {A : MW.Frame L} {D : TwistedInnerForm θ L}

/-- The coordinate construction in VII.1.2. Conjugate the point into the torus
and correct its transported descent by the connected centralizer to preserve the
chosen Borel pair of that centralizer. -/
def MW.Associated (X : LPair D) (p : MW.Parameter A D) : Prop :=
  ∃ x : Geom L.group,
    let q := (geomChart L.twist).conj x⁻¹ X.point
    A.T.Represents q p.val.mu ∧ ∀ σ : Gal F,
      ∃ n, A.T.Carries A.T n (p.val.ω σ) ∧ A.Based n σ q (D.z σ * q) ∧
        n * (x * X.a σ * (σ • x)⁻¹)⁻¹ ∈ L.connectedPoints q

/-- Existence of the association and the stable equivalence criterion, in terms of
Labesse's geometric pairs. -/
def MWAssociationStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
    {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} (A : MW.Frame L)
    (D : TwistedInnerForm θ L),
    (∀ X : LPair D, ∃ p : MW.Parameter A D, MW.Associated X p) ∧
    ∀ (X Y : LPair D) (p r : MW.Parameter A D), MW.Associated X p → MW.Associated Y r →
      (X.Equivalent Y ↔ p.val.Conjugate r.val)

namespace MW

/-- The parameter of an `L`-pair, with the normalizer and Borel choices forgotten. -/
def parameter (h : MWAssociationStatement.{u}) (A : Frame L) (X : LPair D) : Stab A D :=
  Quotient.mk _ (((h A D).1 X).choose)

theorem parameter_eq (h : MWAssociationStatement.{u}) (A : Frame L) (X Y : LPair D) :
    parameter h A X = parameter h A Y ↔ X.Equivalent Y :=
  (class_eq_iff _ _).trans ((h A D).2 X Y _ _ ((h A D).1 X).choose_spec
    ((h A D).1 Y).choose_spec).symm

theorem parameter_of_associated (h : MWAssociationStatement.{u})
    {X : LPair D} {p : Parameter A D} (hx : Associated X p) :
    parameter h A X = Quotient.mk (conjugacy A D) p := by
  apply (class_eq_iff _ _).mpr
  apply ((h A D).2 X X _ p ((h A D).1 X).choose_spec hx).mp
  exact ⟨1, by
    change (1 : Geom L.group)⁻¹ * X.point * geomAut L.twist 1 = X.point
    simp, fun σ => by simp⟩

/-- Rational semisimple elements of the space in the chosen chart. -/
abbrev Semisimple (θ : G ≅ G) := {p : rationalPoints G // IsQuasiSemisimple θ p}

variable (hG : IsConnectedReductive G)

/-- Stable classes on the whole semisimple locus. -/
abbrev StableClasses (hG : IsConnectedReductive G) (θ : G ≅ G) :=
  Quot (fun p q : Semisimple θ => StablyConjugate hG θ p.val q.val)

def cls (p : Semisimple θ) : StableClasses hG θ := Quot.mk _ p

/-- The input theorems for descent to stable classes. -/
structure Inputs : Prop where
  association : MWAssociationStatement.{u}
  prenorm : PrenormStatement.{u}
  special : SpecialPrenormStatement.{u}

variable (H : Inputs.{u}) (A : Frame L) (D : TwistedInnerForm θ L)

include hG H in
theorem exists_pair (p : Semisimple θ) : ∃ X : LPair D, X.IsPrenorm p.val := by
  obtain ⟨q,⟨X,_,_,hx⟩,_⟩ := ((H.special hG θ L D).2 p.val p.property).1.1
  exact ⟨X,hx⟩

def onPoint (p : Semisimple θ) : Stab A D :=
  parameter H.association A (exists_pair hG H D p).choose

theorem onPoint_eq (p q : Semisimple θ) :
    onPoint hG H A D p = onPoint hG H A D q ↔ StablyConjugate hG θ p.val q.val :=
  (parameter_eq _ _ _ _).trans (((H.prenorm L).2 hG θ D).2 p.val q.val _ _
    (exists_pair hG H D p).choose_spec (exists_pair hG H D q).choose_spec).symm

/-- The map of VII.1.2 from rational semisimple stable classes. -/
def chi : StableClasses hG θ → Stab A D :=
  Quot.lift (onPoint hG H A D) (fun p q h => (onPoint_eq hG H A D p q).mpr h)

theorem injective : Function.Injective (chi hG H A D) := by
  intro p q
  induction p using Quot.inductionOn with | h p =>
  induction q using Quot.inductionOn with | h q =>
  intro e
  exact Quot.sound ((onPoint_eq hG H A D p q).mp e)

theorem chi_prenorm (p : Semisimple θ) (X : LPair D) (hx : X.IsPrenorm p.val) :
    chi hG H A D (cls hG p) = parameter H.association A X := by
  apply (parameter_eq _ _ _ _).mpr
  apply (((H.prenorm L).2 hG θ D).2 p.val p.val _ _ (exists_pair hG H D p).choose_spec hx).mp
  exact (onPoint_eq hG H A D p p).mp rfl

variable {D}

/-- Forget the additional structures on a special point and take its parameter. -/
def ofSpecial (Y : SpecialData D) : Stab A D :=
  parameter H.association A Y.special.choose

include hG in
theorem ofSpecial_eq_parameter (Y : SpecialData D) (X : LPair D)
    (hx : X.point = Y.point) (hs : X.Special) :
    ofSpecial H A Y = parameter H.association A X := by
  apply (parameter_eq _ _ _ _).mpr
  exact (H.special hG θ L D).1 _ X Y.special.choose_spec.2 hs
    (Y.special.choose_spec.1.trans hx.symm)

include hG in
theorem ofSpecial_eq (Y Z : SpecialData D) :
    ofSpecial H A Y = ofSpecial H A Z ↔ D.StablyConjugateSpecial Y.point Z.point := by
  constructor
  · intro e
    exact ⟨_, _, Y.special.choose_spec.1, Z.special.choose_spec.1,
      Y.special.choose_spec.2, Z.special.choose_spec.2, (parameter_eq _ _ _ _).mp e⟩
  · rintro ⟨X, W, hx, hw, hs, ht, he⟩
    rw [ofSpecial_eq_parameter hG H A Y X hx hs, ofSpecial_eq_parameter hG H A Z W hw ht]
    exact (parameter_eq _ _ _ _).mpr he

/-- On Labesse's admissible pairs the parameter records the stable special point. -/
def ofPair (Y : AdmissiblePair D) : Stab A D := ofSpecial H A Y.base

include hG in
theorem ofPair_eq {Y Z : AdmissiblePair D} (he : Y.Equivalent Z) :
    ofPair H A Y = ofPair H A Z :=
  (ofSpecial_eq hG H A _ _).mpr (AdmissiblePair.stable he)

theorem chi_special (p : Semisimple θ) (Y : SpecialData D)
    (hy : D.SpecialPrenorm p.val Y.point) :
    chi hG H A D (cls hG p) = ofSpecial H A Y := by
  obtain ⟨X,hx,hs,hp⟩ := hy
  exact (chi_prenorm hG H A D p X hp).trans (ofSpecial_eq_parameter hG H A Y X hx hs).symm

theorem chi_pair (p : Semisimple θ) (Y : AdmissiblePair D)
    (hy : D.SpecialPrenorm p.val Y.base.point) :
    chi hG H A D (cls hG p) = ofPair H A Y :=
  chi_special hG H A p Y.base hy

/-- The fibres used in the elliptic expansion are precisely the fibres of the
parameter on any given representative set. -/
theorem above_iff (C : PairExpansion.Comparisons.{u}) {P : Set (AdmissiblePair D)}
    (Y : P) (Z : SpecialData D) :
    PairExpansion.project hG C Y = PairExpansion.cls hG C Z ↔
      ofPair H A Y.val = ofSpecial H A Z := by
  rw [ofPair, ofSpecial_eq hG]
  exact Quotient.eq

end MW
end Langlands.Stabilization.TwistedElliptic
