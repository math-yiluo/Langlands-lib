import Langlands.Stabilization.TwistedElliptic.CriterionRational
import Langlands.Stabilization.TwistedElliptic.LanglandsCriterion

/-! # The two cohomological steps of the Langlands criterion -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme

universe u

/-- Triviality in the cokernel means that some transporter has a
factorization representing a class from the original ambient group. -/
theorem Enlargement.one_mem_obs_iff
    {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {θ : G ≅ G} {L : QuasiSplitChart F} (D : TwistedInnerForm θ L)
    {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
    (P : Enlargement M R) (δ : Lie.AffinePoints G 𝔸[F]) :
    1 ∈ P.obs D δ ↔ ∃ x : WidePoints P.H, P.IsTransporter D δ x ∧
      ∃ (A : P.Factorization D x) (z : R.AmbientH0), A.Represents (R.ambientToClasses z) := by
  constructor
  · rintro ⟨c, ⟨x, hx, A, hA⟩, hc⟩
    have hmem : c ∈ R.ambientToClasses.range := (QuotientGroup.eq_one_iff _).mp hc
    obtain ⟨z, hz⟩ := hmem
    exact ⟨x, hx, A, z, hz.symm ▸ hA⟩
  · rintro ⟨x, hx, A, z, hA⟩
    exact ⟨_, ⟨x, hx, A, hA⟩, (QuotientGroup.eq_one_iff _).mpr ⟨z, rfl⟩⟩

/-- The exactness and globalization step of Labesse IV.2.2. A transporter
whose class comes from the ambient group can be replaced by a product of
a geometric point and an inverse adelic point, with geometric discrepancy
in `Z(J_q) I_q`. -/
def TrivialObstructionTransporterStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))},
    IsConnectedReductive G →
    ∀ {θ : G ≅ G} {L : QuasiSplitChart F} (D : TwistedInnerForm θ L)
      {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
      (P : Enlargement M R) (δ : Lie.AffinePoints G 𝔸[F]),
      D.IsSpecialPoint q → ∀ x : WidePoints P.H, P.IsTransporter D δ x →
      ∀ (A : P.Factorization D x) (z : R.AmbientH0), A.Represents (R.ambientToClasses z) →
      ∃ (x₀ : Geom L.group) (y : Lie.AffinePoints G 𝔸[F]),
        P.IsTransporter D δ (P.prenormTransporter D x₀ y) ∧
        ∀ σ, ∃ b ∈ L.centerJ q, ∃ c ∈ L.I q, D.translatedCochain x₀ σ = b * c

/-- The class calculation for the global-to-local direction of Labesse
IV.2.2. A transporter of the indicated form admits a factorization
representing an ambient class. -/
def GlobalPrenormObstructionStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))},
    IsConnectedReductive G →
    ∀ {θ : G ≅ G} {L : QuasiSplitChart F} (D : TwistedInnerForm θ L)
      {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
      (P : Enlargement M R) (δ : Lie.AffinePoints G 𝔸[F]),
      D.IsSpecialPoint q → ∀ (x₀ : Geom L.group) (y : Lie.AffinePoints G 𝔸[F]),
      P.IsTransporter D δ (P.prenormTransporter D x₀ y) →
      (∀ σ, ∃ b ∈ L.centerJ q, ∃ c ∈ L.I q, D.translatedCochain x₀ σ = b * c) →
      ∃ (A : P.Factorization D (P.prenormTransporter D x₀ y)) (z : R.AmbientH0),
        A.Represents (R.ambientToClasses z)

/-- Reduction of IV.2.2 to the two cohomological steps and two geometric
facts about the stable centralizer inside `J_q`. -/
theorem langlandsCriterion_of_transporters
    (hcentre : ∀ {F : Type u} [Field F] [NumberField F] (L : QuasiSplitChart F)
      (q : Geom L.group), Nonempty (L.PreservedPair q) →
        L.I q ≤ L.J q ∧
        ∀ b ∈ L.J q, (∀ t ∈ L.I q, b * t = t * b) → b ∈ L.centerJ q)
    (hforward : TrivialObstructionTransporterStatement.{u})
    (hback : GlobalPrenormObstructionStatement.{u}) : LanglandsCriterionStatement.{u} := by
  intro F _ _ G hG θ L D q M R P δ hloc
  have hq : Nonempty (L.PreservedPair q) := by
    obtain ⟨A, rfl, _⟩ := hloc.1
    exact A.quasiSemisimple
  obtain ⟨hIJ, hcent⟩ := hcentre L q hq
  rw [P.one_mem_obs_iff D δ]
  constructor
  · rintro ⟨x, hx, A, z, hA⟩
    obtain ⟨x₀, y, ht, hc⟩ := hforward hG D P δ hloc.1 x hx A z hA
    exact D.hasGlobalPrenorm_of_geometric hG hloc.1 hIJ
      (P.diagonal_of_prenormTransporter D ht) hc
  · rintro ⟨p, y, hy, A, hAq, hA, hp⟩
    obtain ⟨x₀, ht, hc⟩ := P.isTransporter_of_prenorm hG D hy hAq hA hp hIJ hcent
    exact ⟨_, ht, hback hG D P δ hloc.1 x₀ y ht hc⟩

end Langlands.Stabilization.TwistedElliptic
