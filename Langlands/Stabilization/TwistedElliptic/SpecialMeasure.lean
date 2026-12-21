import Langlands.Stabilization.TwistedElliptic.SpecialTransport
import Langlands.Stabilization.TwistedElliptic.HomogeneousMeasure

/-! # Tamagawa measure on the space of transporters to a special point -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer QuotientIntegration

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q r : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {N : StableModel L r} {S : TorusResolution N.i}
  (D : TwistedInnerForm θ L)

/-- Equivalence of special points with a specified conjugator `y`. -/
def TwistedInnerForm.Identifies (q r y : Geom L.group) : Prop :=
  (geomChart L.twist).conj y q = r ∧
    ∃ A B : LPair D, A.point = q ∧ B.point = r ∧ A.Special ∧ B.Special ∧
      ∀ σ : Gal F, y * B.a σ * (σ • y)⁻¹ * (A.a σ)⁻¹ ∈ L.I q

theorem TwistedInnerForm.stable_iff_identifies :
    D.StablyConjugateSpecial q r ↔ ∃ y, D.Identifies q r y := by
  constructor
  · rintro ⟨A, B, rfl, rfl, ha, hb, y, hy, h⟩
    exact ⟨y, hy, A, B, rfl, rfl, ha, hb, h⟩
  · rintro ⟨y, hy, A, B, rfl, rfl, ha, hb, h⟩
    exact ⟨A, B, rfl, rfl, ha, hb, y, hy, h⟩

namespace Enlargement

variable (P : Enlargement M R) (Q : Enlargement N S)

/-- Topology and Borel measure on the special space. -/
structure Volume (P : Enlargement M R) (D : TwistedInnerForm θ L) where
  topology : TopologicalSpace (P.Space D)
  measure : @Measure (P.Space D) (@borel _ topology)

namespace Inner

variable {D P} (Y : P.Inner D)

abbrev Orbit (x : WidePoints P.H) := LeftQuotient (Y.stabilizer x)

def orbitMap (x : WidePoints P.H) (g : AdelicGroupPoints F Y.B) : Y.Orbit x :=
  Quotient.mk _ g

/-- Right translation of the representative in the enlarged inner group. -/
def acts (x : WidePoints P.H) (g : AdelicGroupPoints F Y.B) : WidePoints P.H :=
  x * Y.wide (extend Y.B g)

/-- The orbit is open with quotient measure given by the Weil formula. -/
def MeasuredOrbit (dx : P.Volume D) (db : AdelicMeasure Y.B) (x : WidePoints P.H) : Prop :=
  letI := dx.topology
  letI := Y.reductive.isAffineHom
  letI : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  letI := borel (Y.Orbit x)
  letI : BorelSpace (Y.Orbit x) := ⟨rfl⟩
  ∃ (m : Measure (Y.stabilizer x)) (dq : Measure (Y.Orbit x))
    (e : Y.Orbit x → P.Space D) (_h : m.IsMulRightInvariant),
    Y.IsTransport x m ∧ IsOpenEmbedding e ∧
    (∀ g, (e (Y.orbitMap x g)).val = Quotient.mk _ (Y.acts x g)) ∧
    IsCompatible (Y.stabilizer x) db m dq ∧
    ∀ s, MeasurableSet s → dq s = dx.measure (e '' s)

/-- Countably many open orbits with the indicated quotient normalizations. -/
def Measures (dx : P.Volume D) : Prop :=
  (∃ T : Set (WidePoints P.H), T.Countable ∧ (∀ x ∈ T, P.Admissible D x) ∧
    ∀ a : P.Space D, ∃ x ∈ T, ∃ g, a.val = Quotient.mk _ (Y.acts x g)) ∧
  ∃ db : AdelicMeasure Y.B, IsConnectedTamagawa db ∧
    ∀ x : WidePoints P.H, P.Admissible D x → Y.MeasuredOrbit dx db x

end Inner

/-- Membership in an enlarged coset of a section in the original quasi-split
group over a scheme above the geometric adeles. -/
def Section (x : WidePoints P.H) {U : Over (Spec (CommRingCat.of F))}
    (u : U ⟶ (algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F (GeomAdeles F))))
    (g : U ⟶ L.group.X) : Prop :=
  (g ≫ P.j.hom.hom) * (u ≫ x)⁻¹ ∈ (SubgroupFunctor.range P.i).carrier U

/-- The comparison `x ↦ y⁻¹ x` tested on the original group, so that the
two enlargements may be unrelated. -/
def Related (y : Geom L.group) (a : P.Space D) (b : Q.Space D) : Prop :=
  ∀ (x : WidePoints P.H) (z : WidePoints Q.H),
    Quotient.mk _ x = a.val → Quotient.mk _ z = b.val →
    ∀ (U : Over (Spec (CommRingCat.of F)))
      (u : U ⟶ (algSpec (CommRingCat.of F)).obj (Opposite.op (CommAlgCat.of F (GeomAdeles F))))
      (g : U ⟶ L.group.X),
      Q.Section z u g ↔ P.Section x u ((u ≫ diagonal L.group y) * g)

namespace Volume

variable {P Q D} (dx : P.Volume D)

def Tamagawa : Prop := ∃ Y : P.Inner D, Y.Measures dx

def Regular : Prop :=
  letI := dx.topology
  letI := borel (P.Space D)
  T2Space (P.Space D) ∧ LocallyCompactSpace (P.Space D) ∧
    SecondCountableTopology (P.Space D) ∧ dx.measure.Regular ∧
    IsFiniteMeasureOnCompacts dx.measure ∧ dx.measure.IsOpenPosMeasure

/-- Independence of the representative and the enlargement. -/
def Compare (dz : Q.Volume D) (y : Geom L.group) : Prop :=
  letI := dx.topology
  letI := dz.topology
  letI := borel (P.Space D)
  letI := borel (Q.Space D)
  ∃ e : P.Space D ≃ₜ Q.Space D, MeasurePreserving e dx.measure dz.measure ∧
    (∀ a b, Related D P Q y a b ↔ e a = b) ∧
    ∀ a, Q.endpoint D (e a) = P.endpoint D a

/-- The rational change of base point identifies the two Tamagawa measures. -/
def AtRational {hG : IsConnectedReductive G} {p : rationalPoints G}
    (dc : CosetMeasure (stableι hG θ p)) (w : Geom L.group) : Prop :=
  letI := dx.topology
  letI := dc.topology
  letI := borel (P.Space D)
  letI := borel (AdelicCoset (stableι hG θ p))
  ∃ e : AdelicCoset (stableι hG θ p) ≃ₜ P.Space D,
    MeasurePreserving e dc.measure dx.measure ∧
    (∀ c x, Quotient.mk _ x = (e c).val ↔ P.Corresponds D w c x) ∧
    ∀ c δ, c.HasEndpoint θ p δ ↔ P.endpoint D (e c) = δ

end Volume
end Enlargement

/-- The normalization of the special space in V.3, including compatibility
with the ordinary homogeneous measure at rational prenorms. -/
def SpecialMeasureStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) {q : Geom L.group} {M : StableModel L q}
    {R : TorusResolution M.i} (P : Enlargement M R), D.IsSpecialPoint q →
    (∃! dx : P.Volume D, dx.Tamagawa) ∧
    ∀ dx : P.Volume D, dx.Tamagawa → dx.Regular ∧ (∀ Y : P.Inner D, Y.Measures dx) ∧
      (∀ {r : Geom L.group} {N : StableModel L r} {S : TorusResolution N.i}
        (Q : Enlargement N S) (dz : Q.Volume D) (y : Geom L.group),
        dz.Tamagawa → D.Identifies q r y → dx.Compare dz y) ∧
      ∀ (p : rationalPoints G) (w : Geom L.group),
        IsQuasiSemisimple θ p → D.translate w (geometricPoint p) = q →
        (∃ A : LPair D, A.point = q ∧ A.Special ∧ D.translatedCochain w = A.a) →
        ∀ dc : CosetMeasure (stableι hG θ p), IsCosetTamagawa dc → dx.AtRational dc w

end Langlands.Stabilization.TwistedElliptic
