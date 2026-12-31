import Langlands.Stabilization.TwistedElliptic.OrbitalAverage
import Langlands.Stabilization.TwistedElliptic.MWPrenormRealizationProof
import Langlands.Global.AdelicTestFunctionCompactAverage

/-! # Twisted elliptic stabilization with rational sources for missing parameters -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer GaloisH1 Adelic OrbitalAverage

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

namespace Corrected

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {D : TwistedInnerForm θ L}
  {hG : IsConnectedReductive G} {ω : Character G} {J : MW.Frame L}
  {ha : EndoscopicAutomorphismStatement.{u}} {B : EllipticEndoscopy L}
  {Q : Set (EllipticEndoscopy L)}

/-- An ordinary prenorm in an elliptic torus. The same transporter gives the
point, the cochain and the ambient embedding of the rational resolution. -/
structure Marking (D : TwistedInnerForm θ L) (p : EllipticPoint hG θ)
    (R : Kappa.Resolution p) (T : EndoscopicTorus L) where
  X : LPair D
  x : Geom L.group
  point : D.translate x (geometricPoint p.val) = X.point
  cochain : D.translatedCochain x = X.a
  toral : ∀ σ, X.a σ ∈ T.incl.range
  elliptic : T.Elliptic
  c : T.Target
  represents : T.Represents X.point c
  rational : T.Rational D c
  torus : T.R.T.toGrp ≅ R.T.toGrp
  sc : T.R.Tsc.toGrp ≅ R.Tsc.toGrp
  quotient : T.R.V.toGrp ≅ R.V.toGrp
  square : T.R.r ≫ torus.hom = sc.hom ≫ R.r
  overQuotient : T.R.v ≫ quotient.hom = torus.hom ≫ R.v
  ambient : ∀ t : T.Points, T.incl t =
    x * geomIso D.groupIso (onPoints R.t (onPoints torus.hom t)) * x⁻¹

namespace Marking

variable {p : EllipticPoint hG θ} {R : Kappa.Resolution p} {T : EndoscopicTorus L}
  (a : Marking D p R T)

theorem prenorm : a.X.IsPrenorm p.val := ⟨a.x, a.point, a.cochain⟩

theorem commutes : (T.R.r ≫ T.R.v) ≫ a.quotient.hom = a.sc.hom ≫ R.r ≫ R.v := by
  rw [Category.assoc, a.overQuotient, ← Category.assoc, a.square, Category.assoc]

/-- Restriction uses the stable centralizer at the rational point itself. -/
def inclusion : T.R.tori.classes.Map R.tori.classes where
  a := 1
  b := classMap a.sc.hom
  c := classMap a.quotient.hom
  actA := by intros; simp
  actB := classMap_action _
  actC := classMap_action _
  squareF x := by
    rw [T.trivial_classes x, map_one, map_one]
    exact (map_one _).symm
  squareG x := by exact classMap_square a.commutes x

def toRational : T.R.ClassH0 →* R.ClassH0 := a.inclusion.onH0

end Marking

/-- The old part is selected by *whole* parameters admitting an elliptic
admissible triple, independently of the bracket and the test function. -/
def Covered (J : MW.Frame L) (X : LPair D) : Prop :=
  ∃ U : AdmissibleTriple D, MW.parameter mwAssociation J X =
    MW.parameter mwAssociation J U.pair.base.special.choose

/-- An endoscopic extension of the actual rational orbital character. -/
structure Lift (D : TwistedInnerForm θ L) (ω : Character G) where
  p : EllipticPoint hG θ
  R : Kappa.Resolution p
  κ : Kappa.Matching p R ω
  A : EllipticEndoscopy L
  a : Marking D p R A.E.torus
  restricts : ∀ z, κ.val (a.toRational z) = A.E.character z
  bracket : A.Matches D ω

namespace Lift

variable (v : Lift (hG := hG) D ω)

def point : v.A.M.FPoints D :=
  ⟨v.A.M.incl v.a.c, (v.A.M.rational_incl D v.a.c).mpr v.a.rational⟩

def Links (B : EllipticEndoscopy L) (q : B.M.FPoints D) : Prop :=
  v.A.Links B D v.point q

def orbital (N : StableMeasures hG θ) (f : Test G) : ℂ :=
  Kappa.orbital v.p v.R (N.dx v.p) v.κ.val f

end Lift

/-- A link from an omitted parameter to a stable class in the central form. -/
def Additional (hG : IsConnectedReductive G) (D : TwistedInnerForm θ L) (ω : Character G)
    (J : MW.Frame L) (B : EllipticEndoscopy L) (q : B.M.FPoints D) : Prop :=
  ∃ v : Lift (hG := hG) D ω, ¬ Covered J v.a.X ∧ v.Links B q

abbrev Extra (hG : IsConnectedReductive G) (D : TwistedInnerForm θ L) (ω : Character G)
    (J : MW.Frame L) (B : EllipticEndoscopy L) (ha : EndoscopicAutomorphismStatement.{u}) :=
  {z : B.Classes D ha // Additional hG D ω J B z.out}

/-- These are conclusions of the proposed comparison, including existence before
any character is chosen and realization for *every* matching character. -/
structure Indexing (hG : IsConnectedReductive G) (D : TwistedInnerForm θ L) (ω : Character G)
    (J : MW.Frame L) (Q : Set (EllipticEndoscopy L))
    (ha : EndoscopicAutomorphismStatement.{u}) : Prop where
  system : IsEndoscopicSystem D ω Q
  realize : ∀ p : EllipticPoint hG θ, ∃ (R : Kappa.Resolution p) (T : EndoscopicTorus L)
    (_ : Marking D p R T), ∀ κ : Kappa.Matching p R ω,
    ∃ (A : EllipticEndoscopy L) (a : Marking D p R A.E.torus)
      (hr : ∀ z, κ.val (a.toRational z) = A.E.character z) (hm : A.Matches D ω),
      ∃ (B : Q) (z : B.val.Classes D ha),
        (Lift.mk p R κ A a hr hm).Links B.val z.out
  separate : ∀ (B : Q) (v : Lift (hG := hG) D ω) (z : B.val.Classes D ha),
    v.Links B.val z.out → (B.val.Relevant D ha z ↔ Covered J v.a.X)
  unique : ∀ (B : Q) (v w : Lift (hG := hG) D ω) (z : B.val.Classes D ha),
    v.Links B.val z.out → w.Links B.val z.out →
    MW.parameter mwAssociation J v.a.X = MW.parameter mwAssociation J w.a.X
  orbits : ∀ (B : Q) (q : B.val.M.FPoints D), Additional hG D ω J B.val q →
    Nonempty (B.val.OrbitalData D q)

/-- Extend the normalized data without altering any of their Haar measures. -/
structure Measures (hG : IsConnectedReductive G) (D : TwistedInnerForm θ L) (ω : Character G)
    (J : MW.Frame L) (B : EllipticEndoscopy L) (ha : EndoscopicAutomorphismStatement.{u}) where
  base : B.Measures D ha
  extra : ∀ z : Extra hG D ω J B ha, B.OrbitalData D z.val.out

namespace Measures

variable (m : Measures hG D ω J B ha) (M : EllipticMeasures hG θ) (N : StableMeasures hG θ)
  (f : Test G) (g : B.FunctionSpace D)

def value (z : Extra hG D ω J B ha) : ℂ := (m.extra z).orbital (B.average D m.base.dz g)

def term (z : Extra hG D ω J B ha) : ℂ := m.value g z / B.classIndex D ha z.val

/-- The two sets of stable classes have the same Tamagawa factor. -/
def ST : ℂ := m.base.ST g + (m.base.tau : ℂ) * ∑' z, m.term g z

/-- The *same* functions must match on the old and additional conorms. -/
def Matches : Prop :=
  MatchesTranslates m.base f g ∧
  ∀ (t : positiveTwistedCentre θ) (v : Lift (hG := hG) D ω), ¬ Covered J v.a.X →
    ∀ q : B.M.FPoints D, v.Links B q → ∀ r : B.OrbitalData D q,
      r.orbital (shift B D (m.base.n t) g) = v.orbital N (translate t f)

def Averaged : Prop :=
  m.base.AveragedMatching M g f ∧
  ∀ (z : Extra hG D ω J B ha) (v : Lift (hG := hG) D ω), ¬ Covered J v.a.X →
    v.Links B z.val.out → m.value g z = (m.base.ratio M : ℂ) * v.orbital N (fixedAverage M.dz f)

end Measures

variable (M : EllipticMeasures hG θ) (N : StableMeasures hG θ)
    (m : (B : Q) → Measures hG D ω J B.val ha) (f : Test G) (g : (B : Q) → B.val.FunctionSpace D)
    (Γ : Set (EllipticPoint hG θ))

def Matched : Prop := IsTest hG f ∧ (∀ B : Q, B.val.TestFunction D (g B)) ∧
  ∀ B : Q, (m B).Matches N f (g B)

def Identity : Prop :=
  (∀ B : Q, Summable ((m B).base.term (g B)) ∧ Summable ((m B).term (g B))) ∧
  (Summable fun B : Q => ((m B).base.coefficient M N : ℂ) * (m B).ST (g B)) ∧
  M.ellipticTrace Γ ω f = ∑' B : Q, ((m B).base.coefficient M N : ℂ) * (m B).ST (g B)

/-- The local interface for applications with a specified matched family. -/
def Comparison : Prop :=
  (∀ B : Q, (m B).Averaged M N f (g B)) ∧
  (Summable fun p : Γ => M.term ω f p.val) ∧ Identity M N m f g Γ

/-- Even without a coverage hypothesis, retain any specified old measures. -/
def Indexing.extend (H : Indexing hG D ω J Q ha) (B : Q) (b : B.val.Measures D ha) :
    Measures hG D ω J B.val ha :=
  ⟨b, fun z => (H.orbits B z.val.out z.property).some⟩

theorem Indexing.disjoint (H : Indexing hG D ω J Q ha) (B : Q)
    (z : Extra hG D ω J B.val ha) : ¬ B.val.Relevant D ha z.val := by
  obtain ⟨v, hv, hl⟩ := z.property
  exact fun h => hv ((H.separate B v z.val hl).mp h)

/-- Sufficiency of the original endpoints on all rational elliptic parameters. -/
def Sufficient (hG : IsConnectedReductive G) (D : TwistedInnerForm θ L) (J : MW.Frame L) : Prop :=
  ∀ (p : EllipticPoint hG θ) (X : LPair D), X.IsPrenorm p.val → Covered J X

theorem Sufficient.empty (h : Sufficient hG D J) : IsEmpty (Extra hG D ω J B ha) := by
  constructor
  intro z
  obtain ⟨v, hv, _⟩ := z.property
  exact hv (h v.p v.a.X v.a.prenorm)

theorem Sufficient.matches_iff (h : Sufficient hG D J) (b : Measures hG D ω J B ha)
    (k : B.FunctionSpace D) : b.Matches N f k ↔ MatchesTranslates b.base f k := by
  exact ⟨And.left, fun e => ⟨e, fun _ v hv => (hv (h v.p v.a.X v.a.prenorm)).elim⟩⟩

theorem Sufficient.st (h : Sufficient hG D J) (b : Measures hG D ω J B ha)
    (k : B.FunctionSpace D) : b.ST k = b.base.ST k := by
  let : IsEmpty (Extra hG D ω J B ha) := h.empty
  simp [Measures.ST]

theorem Comparison.original (H : Comparison M N m f g Γ) (h : Sufficient hG D J) :
    (∀ B : Q, (m B).base.AveragedMatching M (g B) f) ∧
    (Summable fun p : Γ => M.term ω f p.val) ∧
    EndoscopicExpansion.Identity M N (fun B : Q => (m B).base) f g Γ ω := by
  refine ⟨fun B => (H.1 B).1, H.2.1, fun B => (H.2.2.1 B).1, ?_⟩
  simpa only [h.st] using H.2.2.2

private theorem zero_target {q : B.M.FPoints D} (r : B.OrbitalData D q) :
    r.orbital 0 = 0 := by
  simp [EllipticEndoscopy.OrbitalData.orbital, Kappa.orbital, Kappa.integrand,
    EllipticEndoscopy.pull]

private theorem zero_special (U : AdmissibleTriple D) : U.pair.orbital 0 = 0 := by
  simp [AdmissiblePair.orbital, Enlargement.Volume.orbital, Enlargement.integrand]

private theorem zero_source (v : Lift (hG := hG) D ω) : v.orbital N 0 = 0 := by
  simp [Lift.orbital, Kappa.orbital, Kappa.integrand]

/-- The fixed-family input is inhabited for any specified measures, independently
of the proposed global theorem. This only checks the zero input. -/
theorem zero_family : Matched N m 0 0 ∧ Comparison M N m 0 0 Γ := by
  have avg : fixedAverage M.dz 0 = 0 := by ext; simp [fixedAverage]
  have eq (B : Q) : B.val.average D (m B).base.dz 0 = 0 := by
    funext y
    simp [EllipticEndoscopy.average]
  have rat (p : Γ) : M.term ω 0 p.val = 0 := by
    simp [EllipticMeasures.term, avg, EllipticMeasures.orbital, orbitIntegrand]
  have old (B : Q) (z : B.val.ConormClasses D ha) : (m B).base.value 0 z = 0 := by
    rw [EllipticEndoscopy.Measures.value, eq, zero_target]
  have add (B : Q) (z : Extra hG D ω J B.val ha) : (m B).value 0 z = 0 := by
    rw [Measures.value, eq, zero_target]
  refine ⟨⟨?_, ?_, fun B => ⟨?_, ?_⟩⟩, fun B => ⟨?_, ?_⟩, ?_, fun B => ?_, ?_, ?_⟩
  · let := hG.isAffineHom
    let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    exact AdelicGroupPoints.isAdelicTestFunction_zero
  · intro B
    let := B.val.M.reductive.isAffineHom
    let : IsAffine B.val.M.group.X.left := isAffine_of_isAffineHom B.val.M.group.X.hom
    intro y
    exact AdelicGroupPoints.isAdelicTestFunction_zero
  · intro t U q _ r
    exact (zero_target r).trans (zero_special U).symm
  · intro t v _ q _ r
    exact (zero_target r).trans (zero_source N v).symm
  · intro z U _
    change (m B).base.value 0 z = _
    rw [old, avg, zero_special, mul_zero]
  · intro z v _ _
    change (m B).value 0 z = _
    rw [add, avg, zero_source, mul_zero]
  · simp [rat]
  · constructor
    · change Summable (fun z => (m B).base.term 0 z)
      simp [EllipticEndoscopy.Measures.term, old]
    · change Summable (fun z => (m B).term 0 z)
      simp [Measures.term, add]
  · simp [Measures.ST, EllipticEndoscopy.Measures.ST, Measures.term,
      EllipticEndoscopy.Measures.term, old, add]
  · simp [EllipticMeasures.ellipticTrace, rat, Measures.ST, EllipticEndoscopy.Measures.ST,
      Measures.term, EllipticEndoscopy.Measures.term, old, add]

end Corrected

open Corrected

/-- A proposed replacement for V.4.2. Existence and separation of the indices
are asserted regardless of whether a particular test admits transfer. -/
def CorrectedEllipticStabilizationStatement : Prop :=
  ∃ ha : EndoscopicAutomorphismStatement.{u},
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L), IsQuasiSemisimple θ 1 → SplitRegular θ →
    ∀ (ω : Character G), TrivialOnRational ω → (∀ t : positiveCentre G, ω t.val = 1) →
      Nonempty (EllipticMeasures hG θ) ∧ Nonempty (StableMeasures hG θ) ∧
      (∃ Γ, IsGamma hG θ Γ) ∧ Nonempty (MW.Frame L) ∧ (∃ Q, IsEndoscopicSystem D ω Q) ∧
      ∀ (J : MW.Frame L) (Q : Set (EllipticEndoscopy L)), IsEndoscopicSystem D ω Q →
      Indexing hG D ω J Q ha ∧ Nonempty ((B : Q) → Measures hG D ω J B.val ha) ∧
      ∀ (M : EllipticMeasures hG θ) (N : StableMeasures hG θ)
        (m : (B : Q) → Measures hG D ω J B.val ha) (Γ : Set (EllipticPoint hG θ)),
        IsGamma hG θ Γ →
        (∀ B : Q, 0 < (m B).base.coefficient M N ∧ 0 < (m B).base.ratio M ∧
          (∀ z : B.val.ConormClasses D ha, 0 < B.val.classIndex D ha z.val) ∧
          ∀ z : Extra hG D ω J B.val ha, 0 < B.val.classIndex D ha z.val) ∧
        ∀ (f : Test G) (g : (B : Q) → B.val.FunctionSpace D),
          Matched N m f g → Comparison M N m f g Γ

end Langlands.Stabilization.TwistedElliptic
