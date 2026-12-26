import Langlands.Stabilization.TwistedElliptic.RestrictionComparison
import Langlands.Stabilization.TwistedElliptic.TamagawaComparison
import Langlands.Stabilization.TwistedElliptic.NormalizedExpansion
import Langlands.Stabilization.TwistedElliptic.SplitCentreProof
import Langlands.Stabilization.TwistedElliptic.EllipticStabilization

/-! # The coefficient and distribution comparisons from the character diagram -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Global.AdelicGroupPoints Centralizer Endoscopy Endoscopy.Data
  Endoscopy.Parameter Endoscopy.Generic Coefficient CoefficientConversion OrbitalAverage

universe u

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {hG : IsConnectedReductive G} {L : QuasiSplitChart F}
  {D : TwistedInnerForm θ L} {ha : EndoscopicAutomorphismStatement.{0}}
  {W : Type u} [Group W] [TopologicalSpace W] {B : TwistedMatrixLGroup W}
  {b : W → ComplexGL B.n} {U : EndoscopicDatum B b} {A : EllipticEndoscopy L}
  {m : A.Measures D ha} {C : GlobalData F U}

namespace CoefficientConversion

/-- Arithmetic and geometric comparisons for one datum. The resolution can
be chosen at any one rational elliptic point. -/
structure ComparisonWitness (hG : IsConnectedReductive G) (m : A.Measures D ha)
    (C : GlobalData F U) : Prop where
  diagonal : HasDiagonalCartan U.dual
  pairing : Nonempty (RationalPairing θ C)
  ambient : CentreDuality hG C.G.ρ C.G.smooth
  endoscopic : CentreDuality A.M.reductive C.H.ρ C.H.smooth
  lifts : ∃ (P : Type) (_ : Group P), Nonempty (AutomorphismLifts A U P)
  conorm : Nonempty (ConormIdentification m)
  diagram : ∃ (p : EllipticPoint hG θ) (R : Kappa.Resolution p) (T : Type)
    (_ : AddGroup T), Nonempty (RestrictionIndices p R U T)

namespace ComparisonWitness

variable (h : ComparisonWitness hG m C) (M : EllipticMeasures hG θ) (N : StableMeasures hG θ)

include h

theorem orders (ht : ConnectedTamagawaStatement.{0}) : Invariants m M C := by
  obtain ⟨P,_,⟨a⟩⟩ := h.lifts
  exact invariants m M C ht h.ambient h.endoscopic a

theorem indices (hB : B.toMatrixLGroup.IsReductiveModel)
    (hm : SplitMeasureStatement.{0}) (hi : EllipticIndexStatement.{0}) :
    IndexEquality (U := U) m M N := by
  obtain ⟨_,_,_,_,_,_,_,_,hq,_⟩ := automorphismIndices C hB h.diagonal
  obtain ⟨E⟩ := h.pairing
  obtain ⟨H⟩ := h.conorm
  obtain ⟨p,R,T,_,⟨P⟩⟩ := h.diagram
  rw [IndexEquality, E.coordinates.jacobian_eq]
  exact restriction_comparison m M N C splitCentreStatement hm hi hq E.lattice
    E.lattice_adjoint H p R P

theorem formulas (hB : B.toMatrixLGroup.IsReductiveModel)
    (ht : ConnectedTamagawaStatement.{0}) (hm : SplitMeasureStatement.{0})
    (hi : EllipticIndexStatement.{0}) :
    jacobian θ = (j C : ℝ) ∧ 0 < jacobian θ ∧
    m.coefficient M N = (ksCoefficient C : ℝ) ∧
    (ksCoefficient C : ℝ) = jacobian θ * (mwCoefficient C : ℝ) ∧
    m.coefficient M N / jacobian θ = (mwCoefficient C : ℝ) ∧
    (m.coefficient M N = (mwCoefficient C : ℝ) ↔ jacobian θ = 1) := by
  obtain ⟨E⟩ := h.pairing
  have hI := h.orders M ht
  have hJ := h.indices M N hB hm hi
  have hd := N.index_pos hi
  have hc := (m.ratio_spec M splitCentreStatement).1
  exact ⟨E.coordinates.jacobian_eq, E.coordinates.positive,
    (ks_iff hI hB h.diagonal hd hc).mpr hJ,
    ks_eq_jacobian_mul_mw E.coordinates hB h.diagonal,
    (mw_iff E.coordinates hI hB h.diagonal hd hc).mpr hJ,
    raw_eq_iff E.coordinates hI hB h.diagonal hd hc hJ⟩

end ComparisonWitness

end CoefficientConversion

namespace NormalizedExpansion

variable {Q : Set (EllipticEndoscopy L)} (Y : Family B Q)
  (M : EllipticMeasures hG θ) (N : StableMeasures hG θ)
  (meas : (A : Q) → A.val.Measures D ha)

theorem compatible_of_witnesses (hB : B.toMatrixLGroup.IsReductiveModel)
    (ht : ConnectedTamagawaStatement.{0}) (hm : SplitMeasureStatement.{0})
    (hi : EllipticIndexStatement.{0})
    (h : ∀ A : Q, ComparisonWitness hG (meas A) (Y.model A)) :
    Compatible Y M N meas :=
  ⟨hB, fun A => (h A).diagonal, fun A => (h A).pairing,
   fun A => (h A).orders M ht, fun A => (h A).indices M N hB hm hi⟩

theorem of_matching (he : EllipticStabilizationStatement.{0})
    (hB : B.toMatrixLGroup.IsReductiveModel)
    (ht : ConnectedTamagawaStatement.{0}) (hm : SplitMeasureStatement.{0})
    (hi : EllipticIndexStatement.{0}) (hθ : IsQuasiSemisimple θ 1) (hr : SplitRegular θ)
    {ω : Character G} (hw : TrivialOnRational ω) (hQ : IsEndoscopicSystem D ω Q)
    (h : ∀ A : Q, ComparisonWitness hG (meas A) (Y.model A))
    {Γ : Set (EllipticPoint hG θ)} (hΓ : IsGamma hG θ Γ)
    {f : Test G} {g : (A : Q) → A.val.FunctionSpace D}
    (hf : IsTest hG f) (hg : ∀ A : Q, A.val.TestFunction D (g A))
    (hx : ∀ A : Q, MatchesTranslates (meas A) f (g A)) :
    (∀ A : Q, (meas A).AveragedMatching M (g A) f) ∧ Identity Y M meas f g Γ ω := by
  obtain ⟨_,H⟩ := he
  have S := H hG D hθ hr ω hw
  obtain ⟨N'⟩ := S.2.1
  have H' := (S.2.2.2.2 Q hQ).2 M N' meas Γ hΓ
  obtain ⟨ha',hp,hs⟩ := H'.2 f g hf hg hx
  exact ⟨ha', convert Y (compatible_of_witnesses Y M N' meas hB ht hm hi h)
    splitCentreStatement hi hr hp hs⟩

end NormalizedExpansion

end Langlands.Stabilization.TwistedElliptic
