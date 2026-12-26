import Langlands.Stabilization.TwistedElliptic.InducedTransport

/-! # Inner comparisons with a descended stable centralizer -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic GaloisH1

universe u

/-- A geometric identification of pairs with inner Galois discrepancy on both
ambient group and subgroup. The two conjugators need only agree in their
action on the image of the subgroup. -/
def InnerComparison {F : Type u} [Field F] [NumberField F]
    {G I : GroupScheme (Spec (CommRingCat.of F))} (i : I ⟶ G) {L : QuasiSplitChart F}
    (q : Geom L.group) (e : overClosure G ≅ overClosure L.group) : Prop :=
  L.SemiSpecial q ∧
  SubgroupFunctor.range ((GroupScheme.baseChange (toAlgebraicClosure F)).map i ≫ e.hom) =
    SubgroupFunctor.range (L.stableInclusion q) ∧
  (∃ d : Gal F → Geom L.group, IsLocallyConstant d ∧
    ∀ (σ : Gal F) (g : Geom G),
      geomIso e (σ • g) = d σ * (σ • geomIso e g) * (d σ)⁻¹) ∧
  ∃ c : Gal F → Geom L.group, IsLocallyConstant c ∧ (∀ σ, c σ ∈ L.I q) ∧
    ∀ (σ : Gal F) (g : Geom G), g ∈ (onPoints i).range →
      geomIso e (σ • g) = c σ * (σ • geomIso e g) * (c σ)⁻¹

/-- An inner comparison admits an alignment of the resolutions. -/
def InnerAlignmentStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G I : GroupScheme (Spec (CommRingCat.of F))}
    [Smooth I.X.hom] [IsAffineHom I.X.hom] (_hG : IsConnectedReductive G) {i : I ⟶ G}
    {L : QuasiSplitChart F} {q : Geom L.group} (M : StableModel L q)
    (e : overClosure G ≅ overClosure L.group), InnerComparison i q e →
    ∀ (T : TorusResolution i) (R : TorusResolution M.i),
      Nonempty (T.Alignment R (geomIso e))

/-- Every such alignment admits a correction. -/
def InnerCorrectionStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G I : GroupScheme (Spec (CommRingCat.of F))}
    [Smooth I.X.hom] [IsAffineHom I.X.hom] (_hG : IsConnectedReductive G) {i : I ⟶ G}
    {L : QuasiSplitChart F} {q : Geom L.group} (M : StableModel L q)
    (e : overClosure G ≅ overClosure L.group), InnerComparison i q e →
    ∀ (T : TorusResolution i) (R : TorusResolution M.i)
      (A : T.Alignment R (geomIso e)), Nonempty A.Correction

/-- The transports obtained from any two choices are homotopic. -/
def InnerHomotopyStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G I : GroupScheme (Spec (CommRingCat.of F))}
    [Smooth I.X.hom] [IsAffineHom I.X.hom] (_hG : IsConnectedReductive G) {i : I ⟶ G}
    {L : QuasiSplitChart F} {q : Geom L.group} (M : StableModel L q)
    (e : overClosure G ≅ overClosure L.group), InnerComparison i q e →
    ∀ (T : TorusResolution i) (R : TorusResolution M.i)
      (A A' : T.Alignment R (geomIso e)) (B : A.Correction) (B' : A'.Correction)
      (φ φ' : T.tori.classes.Transport R.tori.classes),
      A.Induces B φ → A'.Induces B' φ' → Nonempty (φ.Homotopy φ')

/-- Every induced transport is continuous and open on degree-zero classes. -/
def InnerContinuityStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G I : GroupScheme (Spec (CommRingCat.of F))}
    [Smooth I.X.hom] [IsAffineHom I.X.hom] (_hG : IsConnectedReductive G) {i : I ⟶ G}
    {L : QuasiSplitChart F} {q : Geom L.group} (M : StableModel L q)
    (e : overClosure G ≅ overClosure L.group), InnerComparison i q e →
    ∀ (T : TorusResolution i) (R : TorusResolution M.i)
      (A : T.Alignment R (geomIso e)) (B : A.Correction)
      (φ : T.tori.classes.Transport R.tori.classes), A.Induces B φ →
        Continuous (φ.onH0 : T.ClassH0 → R.ClassH0) ∧
          IsOpenMap (φ.onH0 : T.ClassH0 → R.ClassH0)

/-- An inner comparison gives a canonical topological isomorphism. -/
def InnerCanonicalStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G I : GroupScheme (Spec (CommRingCat.of F))}
    [Smooth I.X.hom] [IsAffineHom I.X.hom] (_hG : IsConnectedReductive G) {i : I ⟶ G}
    {L : QuasiSplitChart F} {q : Geom L.group} (M : StableModel L q)
    (e : overClosure G ≅ overClosure L.group), InnerComparison i q e →
    ∀ (T : TorusResolution i) (R : TorusResolution M.i),
      ∃ C : T.ClassH0 ≃ₜ* R.ClassH0, T.Canonical R (geomIso e) C

/-- Reduction to geometry, homotopy, topology and the general transport results. -/
def InnerCanonicalReductionStatement : Prop :=
  InnerAlignmentStatement.{u} → InnerCorrectionStatement.{u} →
    TorusResolution.InducedTransportStatement.{u} → InnerHomotopyStatement.{u} →
    TorusResolution.InducedBijectiveStatement.{u} → InnerContinuityStatement.{u} →
    InnerCanonicalStatement.{u}

end Langlands.Stabilization.TwistedElliptic
