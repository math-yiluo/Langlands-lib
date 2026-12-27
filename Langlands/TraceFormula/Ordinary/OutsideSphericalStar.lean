import Langlands.TraceFormula.Ordinary.OutsideSpherical
import Langlands.TraceFormula.Ordinary.OutsideInverse
import Langlands.TraceFormula.Ordinary.RadiusSelection
import Langlands.Stabilization.Spectral.AdelicLabelTransfer
import Langlands.Stabilization.Spectral.FixedRadius

/-! # Unitary Frobenius classes from the involution of the spherical transform -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical ComplexConjugate
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.Stabilization.Global Langlands.Stabilization.Spectral

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.Satake

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {V : Finset (FinitePlace F)} {U : HeckeSpectrum F G}
  {p : U.Family V}

/-- The inverse adjoint of a Frobenius representative corresponds to taking
complex conjugates after inversion on the degree-normalized double cosets. -/
def HermitianTransform (U : HeckeSpectrum F G) : Prop :=
  ∀ v ∉ U.bad, ∀ c : FrobeniusClass (U.L v).toMatrixLGroup,
    ∃ x y : FrobeniusLift (U.L v).toMatrixLGroup,
      Quotient.mk _ x = c ∧ y.val = (star x.val)⁻¹ ∧ ∀ g, ∃ s t,
        IsDoubleCosetTransversal (U.K v).toSubgroup g s ∧
        IsDoubleCosetTransversal (U.K v).toSubgroup g⁻¹ t ∧
        (t.card : ℂ) * U.eval v (Quotient.mk _ y) g = s.card * conj (U.eval v c g⁻¹)

theorem Spherical.unitary (hp : Spherical p) (hU : HermitianTransform U) : Unitary p := by
  intro v hv
  have hb := fun h => hv (p.good h)
  obtain ⟨x, y, hx, hy, e⟩ := hU v hb (p.value v hv)
  have hxy : (Quotient.mk _ y : FrobeniusClass (U.L v).toMatrixLGroup) = Quotient.mk _ x := by
    rw [hx]
    apply U.separates v hb
    funext g
    obtain ⟨s, t, hs, ht, he⟩ := e g
    apply mul_left_cancel₀ (show (t.card : ℂ) ≠ 0 by exact_mod_cast (degree_pos ht).ne')
    exact he.trans ((hp v hv g s hs).2 t ht).symm
  obtain ⟨u, hu⟩ := Quotient.exact hxy
  refine ⟨x, hx, u, ?_⟩
  rw [← hy]
  exact hu

variable [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {d : ℕ} {hs : SmoothOfRelativeDimension d G.X.hom}
  {hG : IsConnectedReductive G} {π : UnitaryClass.{0,0} (normOneSubgroup F G)}
  {L : AdelicLevels F G} {c : L.Character V} {ν : CanonicalInfinitesimalCharacter F G hs}

theorem spherical_of_realizes
    (hl : π.HasLabel hG L.L V (heckeLabel hs V (L.away V) (ν, c)))
    (hr : AdelicLevels.Realizes c p) : Spherical p := by
  obtain ⟨x, hx, hn, hK, -⟩ := hl.2.1
  have hc := hl.2.2.2
  rw [hr.level] at hc hK
  exact spherical_of_selected (π.model.inflated_norm hG) hc hx hn hK hr.single

theorem unitary_of_realizes (hU : HermitianTransform U)
    (hl : π.HasLabel hG L.L V (heckeLabel hs V (L.away V) (ν, c)))
    (hr : AdelicLevels.Realizes c p) : Unitary p :=
  (spherical_of_realizes hl hr).unitary hU

theorem exists_unitary_of_hasLabel (hU : HermitianTransform U) (hS : U.SatakeSurjective)
    (hg : U.bad ⊆ V) (hK : L.L = U.K)
    (hl : π.HasLabel hG L.L V (heckeLabel hs V (L.away V) (ν, c))) :
    ∃ q : U.Family V, Spherical q ∧ Unitary q ∧
      ∀ v (hv : v ∉ V) g, AdelicLevels.localValue c v g = U.eval v (q.value v hv) g := by
  obtain ⟨x, hx, hn, hf, -⟩ := hl.2.1
  have hc := hl.2.2.2
  rw [hK] at hc hf
  obtain ⟨q, hq, he⟩ := exists_spherical hS hg (π.model.inflated_norm hG) hc hx hn hf
  exact ⟨q, hq, hq.unitary hU, he⟩

end Langlands.TraceFormula.Ordinary.OutsideRatios.Satake
