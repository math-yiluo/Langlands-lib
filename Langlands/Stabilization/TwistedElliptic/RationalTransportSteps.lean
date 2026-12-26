import Langlands.Stabilization.TwistedElliptic.InducedTransport
import Langlands.Stabilization.TwistedElliptic.SpecialPrenorm

/-! # The steps of the canonical comparison for a rational prenorm -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer GaloisH1

universe u

/-- The hypotheses of IV.2.1 for `p`, the transporter `w` and the special
point `q`, together with the two consequences of III.4.9 used below: `p` is
quasi-semisimple and `Int(w) ψ` identifies the stable centralizers with
inner Galois discrepancy. -/
def RationalPrenormData {F : Type u} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} (hG : IsConnectedReductive G) {θ : G ≅ G}
    {L : QuasiSplitChart F} (D : TwistedInnerForm θ L) (q : Geom L.group)
    (p : rationalPoints G) (w : Geom L.group) : Prop :=
  D.translate w (geometricPoint p) = q ∧
    (∃ A : LPair D, A.point = q ∧ A.Special ∧ D.translatedCochain w = A.a) ∧
    IsQuasiSemisimple θ p ∧ D.IdentifiesInner hG p q w

/-- A rational point whose translate is the point of an `L`-pair is
quasi-semisimple: the inner twist carries a preserved Borel pair back. -/
def RationalQuasiSemisimpleStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {θ : G ≅ G} {L : QuasiSplitChart F} (D : TwistedInnerForm θ L)
    (p : rationalPoints G) (w : Geom L.group) (A : LPair D),
    D.translate w (geometricPoint p) = A.point → IsQuasiSemisimple θ p

/-- Ellipticity of `p θ` agrees with that of the descended special centralizer. -/
def RationalEllipticStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) {q : Geom L.group} (M : StableModel L q)
    (p : rationalPoints G) (w : Geom L.group),
    RationalPrenormData hG D q p w → (IsElliptic hG θ p ↔ M.Elliptic)

/-- Alignments exist for the comparison `g ↦ w ψ(g) w⁻¹`. -/
def RationalAlignmentStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) {q : Geom L.group} (M : StableModel L q)
    (p : rationalPoints G) (w : Geom L.group), RationalPrenormData hG D q p w →
    ∀ (T : TorusResolution (stableι hG θ p)) (R : TorusResolution M.i),
      Nonempty (T.Alignment R (fun g => w * geomIso D.groupIso g * w⁻¹))

/-- Every alignment for `g ↦ w ψ(g) w⁻¹` admits a correction. -/
def RationalCorrectionStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) {q : Geom L.group} (M : StableModel L q)
    (p : rationalPoints G) (w : Geom L.group), RationalPrenormData hG D q p w →
    ∀ (T : TorusResolution (stableι hG θ p)) (R : TorusResolution M.i)
      (A : T.Alignment R (fun g => w * geomIso D.groupIso g * w⁻¹)),
      Nonempty A.Correction

/-- Any two transports induced by alignments and corrections for
`g ↦ w ψ(g) w⁻¹` are homotopic. -/
def RationalHomotopyStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) {q : Geom L.group} (M : StableModel L q)
    (p : rationalPoints G) (w : Geom L.group), RationalPrenormData hG D q p w →
    ∀ (T : TorusResolution (stableι hG θ p)) (R : TorusResolution M.i)
      (A A' : T.Alignment R (fun g => w * geomIso D.groupIso g * w⁻¹))
      (B : A.Correction) (B' : A'.Correction)
      (φ φ' : T.tori.classes.Transport R.tori.classes),
      A.Induces B φ → A'.Induces B' φ' → Nonempty (φ.Homotopy φ')

/-- An induced transport for `g ↦ w ψ(g) w⁻¹` is continuous and open on
degree-zero classes. -/
def RationalContinuityStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) {q : Geom L.group} (M : StableModel L q)
    (p : rationalPoints G) (w : Geom L.group), RationalPrenormData hG D q p w →
    ∀ (T : TorusResolution (stableι hG θ p)) (R : TorusResolution M.i)
      (A : T.Alignment R (fun g => w * geomIso D.groupIso g * w⁻¹))
      (B : A.Correction) (φ : T.tori.classes.Transport R.tori.classes),
      A.Induces B φ →
        Continuous (φ.onH0 : T.ClassH0 → R.ClassH0) ∧
          IsOpenMap (φ.onH0 : T.ClassH0 → R.ClassH0)

/-- An induced transport carries the ambient abelianization of `g` to the
abelianization of `ψ(g)` with the inner cochain. -/
def RationalAmbientCompatibilityStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) {q : Geom L.group} (M : StableModel L q)
    (p : rationalPoints G) (w : Geom L.group), RationalPrenormData hG D q p w →
    ∀ (T : TorusResolution (stableι hG θ p)) (R : TorusResolution M.i)
      (A : T.Alignment R (fun g => w * geomIso D.groupIso g * w⁻¹))
      (B : A.Correction) (φ : T.tori.classes.Transport R.tori.classes),
      A.Induces B φ → ∀ g z z', T.HasAmbientAb g z → R.HasInnerAb D g z' →
        φ.onH0 (T.ambientToClasses z) = R.ambientToClasses z'

/-- An induced transport carries the class of an adelic coset to the class
of the corresponding point of the space of an enlargement. -/
def RationalClassCompatibilityStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) {q : Geom L.group} (M : StableModel L q)
    (p : rationalPoints G) (w : Geom L.group), RationalPrenormData hG D q p w →
    ∀ (T : TorusResolution (stableι hG θ p)) (R : TorusResolution M.i)
      (A : T.Alignment R (fun g => w * geomIso D.groupIso g * w⁻¹))
      (B : A.Correction) (φ : T.tori.classes.Transport R.tori.classes),
      A.Induces B φ → ∀ (P : Enlargement M R) (c : AdelicCoset (stableι hG θ p))
        (a : P.Space D) z,
        (∀ x, Quotient.mk _ x = a.val ↔ P.Corresponds D w c x) → T.HasAb c z →
        φ.onH0 (T.tori.projection.onH0 z) = P.classOf D a

/-- III.4.9 and the steps above give `RationalTransportStatement`. -/
def RationalTransportReductionStatement : Prop :=
  SpecialPrenormStatement.{u} → RationalQuasiSemisimpleStatement.{u} →
    RationalEllipticStatement.{u} → RationalAlignmentStatement.{u} →
    RationalCorrectionStatement.{u} → TorusResolution.InducedTransportStatement.{u} →
    RationalHomotopyStatement.{u} → TorusResolution.InducedBijectiveStatement.{u} →
    RationalContinuityStatement.{u} → RationalAmbientCompatibilityStatement.{u} →
    RationalClassCompatibilityStatement.{u} → RationalTransportStatement.{u}

end Langlands.Stabilization.TwistedElliptic
