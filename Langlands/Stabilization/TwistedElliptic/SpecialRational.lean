import Langlands.Stabilization.TwistedElliptic.SpecialDescent
import Langlands.Stabilization.TwistedElliptic.EnlargementContinuity
import Langlands.Stabilization.TwistedElliptic.EnlargementConjugation
import Langlands.Stabilization.TwistedElliptic.AdelicChartDescentProof
import Langlands.Stabilization.TwistedElliptic.EnlargementCoverPoints
import Langlands.Stabilization.TwistedElliptic.EnlargementCoverKernel
import Langlands.Stabilization.TwistedElliptic.EnlargementCentreProof
import Langlands.Stabilization.TwistedElliptic.EnlargementToralLift
import Langlands.Stabilization.TwistedElliptic.EnlargementAdelicFactors
import Langlands.Stabilization.TwistedElliptic.RationalBasePointProof
import Langlands.Stabilization.TwistedElliptic.RationalCosetCorrespondenceProof
import Langlands.Stabilization.TwistedElliptic.RationalCosetEndpointProof

/-! # Descent of the special adelic space and comparison at a rational prenorm -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer

universe u

namespace SpecialRational

open TransporterConcrete

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {L : QuasiSplitChart F} {q : Geom L.group} {M : StableModel L q}
  {R : TorusResolution M.i}

/-- The inputs of the comparison at a rational prenorm `p` with translating point `w`. -/
structure ComparisonInputs (P : Enlargement M R) (D : TwistedInnerForm θ L) (hG : IsConnectedReductive G)
    (p : rationalPoints G) (w : Geom L.group) : Prop where
  base_transporter : P.IsTransporter D (adelicPoint p) (P.constantPoint w)
  base_class : ∃ B : P.Factorization D (P.constantPoint w), B.Represents 1
  exists_point : ∀ c : AdelicCoset (stableι hG θ p),
    ∃ x : WidePoints P.H, P.Admissible D x ∧ P.Corresponds D w c x
  corresponds_iff : ∀ (c : AdelicCoset (stableι hG θ p)) (x x' : WidePoints P.H),
    P.Corresponds D w c x → (P.Corresponds D w c x' ↔
      Quotient.mk (QuotientGroup.rightRel (wideMap P.i).range) x' = Quotient.mk _ x)
  exists_coset : ∀ x : WidePoints P.H, P.Admissible D x →
    ∃ c : AdelicCoset (stableι hG θ p), P.Corresponds D w c x
  coset_unique : ∀ (c c' : AdelicCoset (stableι hG θ p)) (x : WidePoints P.H),
    P.Corresponds D w c x → P.Corresponds D w c' x → c = c'
  endpoint_iff : ∀ (c : AdelicCoset (stableι hG θ p)) (x : WidePoints P.H)
    (δ : Lie.AffinePoints G 𝔸[F]), P.Corresponds D w c x →
      (c.HasEndpoint θ p δ ↔ P.IsTransporter D δ x)

variable {P : Enlargement M R} {D : TwistedInnerForm θ L} {hG : IsConnectedReductive G}
  {p : rationalPoints G} {w : Geom L.group}

/-- The comparison at a rational prenorm, from the geometric inputs. -/
theorem rationalComparison_of_inputs (hin : TransporterConcrete.Inputs P)
    (hD : SpecialDescent.Inputs P D) (hq : D.IsSpecialPoint q) (hC : ComparisonInputs P D hG p w) :
    P.RationalComparison D hG p w := by
  have hdesc := SpecialDescent.descent_of_inputs hin hD hq
  refine ⟨?_, ?_⟩
  · obtain ⟨a, ha⟩ := (hdesc.1 _).mp (hdesc.2.1 _ _ hC.base_transporter)
    obtain ⟨hδ, B, hB⟩ := (hdesc.2.2 a).2 _ ha
    refine ⟨a, ha, ((hδ _).mp hC.base_transporter).symm, ?_⟩
    obtain ⟨B', hB'⟩ := hC.base_class
    obtain ⟨-, e, he⟩ := transporter_class_of_inputs hin D _ _ hq hC.base_transporter
    exact (((he B).1 _).mp hB).trans (((he B').1 _).mp hB').symm
  · choose x hxa hxc using hC.exists_point
    choose a ha using fun c => (hdesc.1 (x c)).mp (hxa c)
    choose k hk using fun b : P.Space D => hC.exists_coset _ (b.2 _ (Quotient.out_eq _))
    refine ⟨⟨a, k, fun c => ?_, fun b => ?_⟩, fun c x' => ?_, fun c δ => ?_⟩
    · exact hC.coset_unique _ _ _ (hk (a c))
        ((hC.corresponds_iff c (x c) _ (hxc c)).mpr ((Quotient.out_eq _).trans (ha c).symm))
    · exact Subtype.ext ((ha _).symm.trans
        (((hC.corresponds_iff _ _ _ (hk b)).mp (hxc _)).trans (Quotient.out_eq _)))
    · change Quotient.mk _ x' = (a c).val ↔ _
      rw [← ha c]
      exact (hC.corresponds_iff _ _ _ (hxc c)).symm
    · change _ ↔ P.endpoint D (a c) = δ
      rw [hC.endpoint_iff c (x c) δ (hxc c), ((hdesc.2.2 (a c)).2 (x c) (ha c)).1 δ, eq_comm]

end SpecialRational

/-- The statement of the special adelic space, from the geometric inputs of descent and
of the comparison. -/
theorem specialSpace_of_inputs
    (hT : ∀ {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F} {q : Geom L.group}
      {M : StableModel L q} {R : TorusResolution M.i} (P : Enlargement M R),
      TransporterConcrete.Inputs P)
    (hS : ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
      {θ : G ≅ G} {L : QuasiSplitChart F} {q : Geom L.group} {M : StableModel L q}
      {R : TorusResolution M.i} (P : Enlargement M R) (D : TwistedInnerForm θ L),
      SpecialDescent.Inputs P D)
    (hC : ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
      (hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
      (D : TwistedInnerForm θ L) {q : Geom L.group} {M : StableModel L q}
      {R : TorusResolution M.i} (P : Enlargement M R), D.IsSpecialPoint q →
      ∀ (p : rationalPoints G) (w : Geom L.group),
        IsQuasiSemisimple θ p → D.translate w (geometricPoint p) = q →
        (∃ A : LPair D, A.point = q ∧ A.Special ∧ D.translatedCochain w = A.a) →
        SpecialRational.ComparisonInputs P D hG p w) :
    SpecialSpaceStatement.{u} := by
  intro F _ _ G hG θ L D q M R P hq
  exact ⟨SpecialDescent.descent_of_inputs (hT P) (hS P D) hq, fun p w hp ht hA =>
    SpecialRational.rationalComparison_of_inputs (hT P) (hS P D) hq
      (hC hG D P hq p w hp ht hA)⟩

/-- The statement of the special adelic space, from the input statements. -/
theorem specialSpaceStatement_of_statements
    (hT : EnlargementToralLiftStatement.{u})
    (hA : EnlargementAdelicFactorizationStatement.{u})
    (sB : RationalBasePointStatement.{u})
    (sK : RationalCosetCorrespondenceStatement.{u})
    (sE : RationalCosetEndpointStatement.{u}) :
    SpecialSpaceStatement.{u} := by
  refine specialSpace_of_inputs
    (fun P => TransporterConcrete.Inputs.of_statements enlargementCoverKernel hT
      enlargementStablePreimage enlargementCentre coverGaloisContinuity
      geometricCoverFactorization hA P)
    ?_ ?_
  · intro F _ _ G θ L q M R P D
    obtain ⟨h1, h2, h3⟩ := enlargementWideContinuity P
    obtain ⟨h4, h5⟩ := enlargementTwistedConjugation P
    obtain ⟨h6, h7, h8, h9⟩ := adelicChartDescent D
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  · intro F _ _ G hG θ L D q M R P hq p w hp ht hA'
    obtain ⟨b1, b2⟩ := sB D P hq p w hp ht hA'
    obtain ⟨k1, k2, k3, k4⟩ := sK hG D P hq p w hp ht hA'
    exact ⟨b1, b2, k1, k2, k3, k4, sE hG D P hq p w hp ht hA'⟩

/-- Descent of the special adelic space, with its base point and its
endpoint-preserving rational comparison at every rational prenorm. -/
theorem specialSpaceStatement : SpecialSpaceStatement.{u} :=
  specialSpaceStatement_of_statements enlargementToralLift enlargementAdelicFactorization
    rationalBasePoint rationalCosetCorrespondence rationalCosetEndpoint

end Langlands.Stabilization.TwistedElliptic
