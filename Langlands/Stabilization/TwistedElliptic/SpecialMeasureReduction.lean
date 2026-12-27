import Langlands.Stabilization.TwistedElliptic.SpecialMeasure
import Langlands.Stabilization.TwistedElliptic.InnerTransportTests
import Langlands.Analysis.Local.QuotientKernelCancellation

/-! # Group and cochain inputs for the Tamagawa measure of a special space -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer QuotientIntegration TraceDensity

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q r : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {N : StableModel L r} {S : TorusResolution N.i}
  {D : TwistedInnerForm θ L} {P : Enlargement M R} {Q : Enlargement N S}

namespace Enlargement

/-- Geometric adelic cochains with the prescribed defect and central cosets. -/
def Cochain (P : Enlargement M R) (D : TwistedInnerForm θ L)
    (c : Gal F → WidePoints P.H) : Prop :=
  IsLocallyConstant c ∧
    (∀ σ τ, c σ * action P.H σ (c τ) * (c (σ * τ))⁻¹ = P.constantPoint (defect D.u σ τ)) ∧
    ∃ b : Gal F → Geom L.group, IsLocallyConstant b ∧ D.Descent q b ∧
      (∀ σ, b σ ∈ L.centerJ q) ∧
      ∀ σ, (P.constantPoint (b σ))⁻¹ * c σ ∈ (wideMap P.i).range

/-- Change of cochain by an enlarged geometric stabilizer point. -/
def cochainClass (P : Enlargement M R) (c : Gal F → WidePoints P.H) :
    Set (Gal F → WidePoints P.H) :=
  {d | ∃ i ∈ (wideMap P.i).range, ∀ σ, d σ = i * c σ * (action P.H σ i)⁻¹}

end Enlargement

/-- Countability before imposing trivialization by an ambient transporter. -/
def SpecialDiscrepancyCountStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (_hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) {q : Geom L.group} {M : StableModel L q}
    {R : TorusResolution M.i} (P : Enlargement M R), D.IsSpecialPoint q →
      (P.cochainClass '' {c | P.Cochain D c}).Countable

namespace Enlargement

/-- A common adelic group presenting two stabilizers as the same inverse image.
The two Weil formulas for each projection must use the same kernel measure. -/
def CommonProjection (e : P.Space D ≃ Q.Space D) (Y : P.Inner D) (Z : Q.Inner D)
    (x : WidePoints P.H) (z : WidePoints Q.H)
    (db : AdelicMeasure Y.B) (db' : AdelicMeasure Z.B)
    (m : Measure (Y.stabilizer x)) (m' : Measure (Z.stabilizer z)) : Prop :=
  letI := Y.reductive.isAffineHom
  letI := Z.reductive.isAffineHom
  letI : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  letI : IsAffine Z.B.X.left := isAffine_of_isAffineHom Z.B.X.hom
  ∃ (C : GroupScheme (Spec (CommRingCat.of F))) (hC : IsConnectedReductive C),
    letI := hC.isAffineHom
    letI : IsAffine C.X.left := isAffine_of_isAffineHom C.X.hom
    ∃ (J : Subgroup (AdelicGroupPoints F C)) (p : OpenProjection J (Y.stabilizer x))
      (s : OpenProjection J (Z.stabilizer z)) (dc : AdelicMeasure C) (dj : Measure J),
      dj.IsHaarMeasure ∧ dj.IsMulRightInvariant ∧
      p.SameKernel dc dj db m ∧ s.SameKernel dc dj db' m' ∧
      ∀ (c : AdelicGroupPoints F C) (a : P.Space D) (b : Q.Space D),
        a.val = Quotient.mk _ (Y.acts x (p.hom c)) →
        b.val = Quotient.mk _ (Z.acts z (s.hom c)) → e a = b

end Enlargement

/-- Algebraic change of special point and common projections at corresponding representatives. -/
def SpecialEnlargementProjectionStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (_hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) {q : Geom L.group} {M : StableModel L q}
    {R : TorusResolution M.i} (P : Enlargement M R), D.IsSpecialPoint q →
    ∀ {r : Geom L.group} {N : StableModel L r} {S : TorusResolution N.i}
      (Q : Enlargement N S) (y : Geom L.group), D.Identifies q r y →
    ∃ e : P.Space D ≃ Q.Space D,
      (∀ a b, Enlargement.Related D P Q y a b ↔ e a = b) ∧
      (∀ a, Q.endpoint D (e a) = P.endpoint D a) ∧
      ∀ (Y : P.Inner D) (Z : Q.Inner D) (a : P.Space D) (x : WidePoints P.H) (z : WidePoints Q.H),
        Quotient.mk _ x = a.val → Quotient.mk _ z = (e a).val →
        ∀ (db : AdelicMeasure Y.B) (db' : AdelicMeasure Z.B)
          (m : Measure (Y.stabilizer x)) (m' : Measure (Z.stabilizer z)),
          IsConnectedTamagawa db → IsConnectedTamagawa db' → Y.IsTransport x m →
          Z.IsTransport z m' → Enlargement.CommonProjection e Y Z x z db db' m m'

namespace Enlargement.Inner

/-- The rational subgroup is carried to `P.I` by the geometric inner isomorphism
followed by conjugation by `w`. The induced descent on this subgroup is inner. -/
def BaseIdentification (Y : P.Inner D) (w : Geom L.group)
    {A : GroupScheme (Spec (CommRingCat.of F))} (a : A ⟶ Y.B) : Prop :=
  Y.stabilizer (P.constantPoint w) = adelicImage a ∧
    ∃ f : overClosure A ≅ overClosure P.I,
      (∀ g : Geom A, GaloisH1.onPoints P.i (geomIso f g) =
        GaloisH1.onPoints P.j w * geomIso Y.e (GaloisH1.onPoints a g) *
          (GaloisH1.onPoints P.j w)⁻¹) ∧
      ∀ σ : Gal F, ∃ k : Geom P.I, ∀ g : Geom A,
        geomIso f (σ • g) = k * (σ • geomIso f g) * k⁻¹

end Enlargement.Inner

/-- Inner-form comparison for Haar measures on groups. The exceptional-place
factor is the product of trace density ratios in the given test. -/
def InnerTamagawaDensityStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (_hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) {q : Geom L.group} {M : StableModel L q}
    {R : TorusResolution M.i} (P : Enlargement M R), D.IsSpecialPoint q →
    ∀ (Y : P.Inner D) (w : Geom L.group), P.Admissible D (P.constantPoint w) →
    ∀ {A : GroupScheme (Spec (CommRingCat.of F))} (hA : IsConnectedReductive A) (a : A ⟶ Y.B),
      IsClosedSubgroup a → Y.BaseIdentification w a →
    ∀ (da : AdelicMeasure A) (di : AdelicMeasure P.I) (v u : ℝ),
      IsCovolume da v → HasConnectedOrder hA v → IsCovolume di u → HasConnectedOrder P.connected u →
    ∀ (m : Measure (Y.stabilizer (P.constantPoint w))) (t : Y.TransportTest (P.constantPoint w)),
      m.IsHaarMeasure → t.HasLimit m di (∏ p ∈ t.s, t.a p) →
      m.map Subtype.val = da.map (AdelicGroupPoints.map F A Y.B a)

namespace Enlargement

variable {hG : IsConnectedReductive G} {p : rationalPoints G}
  {T : TorusResolution (stableι hG θ p)} {O : AdelicPair T}

/-- An ambient inner isomorphism with source the chosen ordinary enlargement. -/
structure RationalFrame (P : Enlargement M R) (D : TwistedInnerForm θ L) (O : AdelicPair T) where
  e : overClosure O.H ≅ overClosure P.H
  descent : ∀ (σ : Gal F) (g : Geom O.H),
    let u := GaloisH1.onPoints P.j (D.u σ)
    geomIso e (σ • g) = u * (σ • geomIso e g) * u⁻¹

namespace RationalFrame

variable (W : RationalFrame P D O)

def model : P.Inner D := ⟨O.H, O.reductive, W.e, W.descent⟩

def lift (w : Geom L.group) (x : O.Rep) : WidePoints P.H :=
  P.constantPoint w * W.model.wide x.val

/-- Compatibility on the rational stabilizer, on geometric adelic subgroups
and on sections of the ordinary cosets. -/
def Realizes (w : Geom L.group) : Prop :=
  W.model.BaseIdentification w O.a ∧
  (∀ g : WidePoints O.H, g ∈ (wideMap O.a).range ↔
    P.constantPoint w * W.model.wide g * (P.constantPoint w)⁻¹ ∈ (wideMap P.i).range) ∧
  ∀ (x : O.Rep) (g : AdelicGroupPoints F O.H) (c : AdelicCoset (stableι hG θ p)),
    O.Presents c (x.val * extend O.H g) → P.Corresponds D w c (W.model.acts (W.lift w x) g)

/-- The transported stabilizer measure viewed on the ordinary ambient group. -/
def push (w : Geom L.group) (x : O.Rep) (m : Measure (W.model.stabilizer (W.lift w x))) :
    AdelicMeasure W.model.B := m.map Subtype.val

end RationalFrame
end Enlargement

/-- Realize the enlarged pair at a rational prenorm in the same geometric coordinates. -/
def SpecialRationalFrameStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) {q : Geom L.group} {M : StableModel L q}
    {R : TorusResolution M.i} (P : Enlargement M R), D.IsSpecialPoint q →
    ∀ (p : rationalPoints G) (w : Geom L.group),
      IsQuasiSemisimple θ p → D.translate w (geometricPoint p) = q →
      (∃ A : LPair D, A.point = q ∧ A.Special ∧ D.translatedCochain w = A.a) →
      ∃ (T : TorusResolution (stableι hG θ p)) (O : AdelicPair T)
        (W : Enlargement.RationalFrame P D O), W.Realizes w

/-- Compare the transported group densities for representatives with the same
stabilizer off one place, using the ordinary ambient representation. -/
def SpecialOnePlaceDensityStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) {q : Geom L.group} {M : StableModel L q}
    {R : TorusResolution M.i} (P : Enlargement M R), D.IsSpecialPoint q →
    ∀ (p : rationalPoints G) (w : Geom L.group) (T : TorusResolution (stableι hG θ p))
      (O : AdelicPair T) (W : Enlargement.RationalFrame P D O), W.Realizes w →
    ∀ (x y : O.Rep) (v : Place F), away (O.stab x) v = away (O.stab y) v →
    ∀ (m : Measure (W.model.stabilizer (W.lift w x))) (m' : Measure (W.model.stabilizer (W.lift w y))),
      W.model.IsTransport (W.lift w x) m → W.model.IsTransport (W.lift w y) m' →
    ∀ (n : ℕ) (ρ : MatrixRepresentation O.H (Fin n)), IsClosedSubgroup ρ →
    ∀ C : Set (away (O.stab x) v), IsCompact C → C ∈ 𝓝 1 →
      Compare ρ (atOnly (O.stab x) v) (atOnly (O.stab y) v) (Subtype.val '' C)
        (W.push w x m) (W.push w y m') v

/-- Reduction of the full special-space normalization, including rational comparison. -/
def SpecialMeasureReductionStatement : Prop :=
  ConnectedTamagawaStatement.{u} → SpecialSpaceStatement.{u} → SpecialTransportStatement.{u} →
  HomogeneousMeasureStatement.{u} → AdelicTransportStatement.{u} →
  SpecialDiscrepancyCountStatement.{u} → SpecialEnlargementProjectionStatement.{u} →
  InnerTamagawaDensityStatement.{u} → SpecialRationalFrameStatement.{u} →
  SpecialOnePlaceDensityStatement.{u} → SpecialMeasureStatement.{u}

end Langlands.Stabilization.TwistedElliptic
