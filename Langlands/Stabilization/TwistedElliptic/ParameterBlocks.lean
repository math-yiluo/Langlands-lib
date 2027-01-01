import Langlands.Stabilization.TwistedElliptic.SpecialParameter
import Langlands.Stabilization.TwistedElliptic.SpecialPairsProof
import Langlands.Stabilization.TwistedElliptic.EllipticIndexProof
import Langlands.Stabilization.TwistedElliptic.PairExpansionFiniteSupportProof

/-! # Special pairs and rational blocks over the same parameter -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000

namespace MW

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {hG : IsConnectedReductive G} {L : QuasiSplitChart F}
  {D : TwistedInnerForm θ L} (A : Frame L)
  {P : Set (AdmissiblePair D)} {Γ S : Set (EllipticPoint hG θ)}

/-- The sum over the whole fibre, with the original pair indices. -/
def pairValue (P : Set (AdmissiblePair D)) (f : Test G) (t : Stab A D) : ℂ :=
  ∑' B : {B : P // specialLabel A B.val.base = t}, B.val.val.term f

theorem pairValue_eq_block (hG : IsConnectedReductive G) (H : PairExpansion.Comparisons.{u})
    (P : Set (AdmissiblePair D)) (f : Test G) (Y : SpecialData D) :
    pairValue A P f (specialLabel A Y) =
      PairExpansion.block hG H P f (PairExpansion.cls hG H Y) := by
  exact (Equiv.subtypeEquivRight fun B : P => (project_eq_cls_iff A hG H B Y).symm).tsum_eq
    (fun B => B.val.val.term f)

variable (D) (M : EllipticMeasures hG θ) (N : StableMeasures hG θ) (ω : Character G) (f : Test G)

/-- Normalization inside the common twisted Tamagawa factor. Every term of the
rational fibre retains its own centralizer, orbital measure and denominator. -/
def normalizedValue (Γ : Set (EllipticPoint hG θ)) (t : Stab A D) : ℂ :=
  rationalValue D A M ω f Γ t / ((M.ambientTau : ℂ) / N.index)

theorem normalizedValue_eq_zero (Γ : Set (EllipticPoint hG θ)) (t : Stab A D)
    (h : ∀ p : EllipticPoint hG θ, ellipticLabel D A p ≠ t) :
    normalizedValue D A M N ω f Γ t = 0 := by
  have : IsEmpty (RationalFibre D A Γ t) := ⟨fun q => h q.val.val q.property⟩
  rw [normalizedValue, rationalValue, tsum_empty, zero_div]

theorem normalizedValue_summable (hθ : IsQuasiSemisimple θ 1) (hs : SplitRegular θ)
    (hΓ : IsGamma hG θ Γ) (hw : TrivialOnRational ω) (hf : IsTest hG f) :
    Summable (normalizedValue D A M N ω f Γ) :=
  (hasSum_rationalValue D A M ω f hθ hs hΓ hw hf).summable.div_const _

theorem trace_eq_normalizedValue (hθ : IsQuasiSemisimple θ 1) (hs : SplitRegular θ)
    (hΓ : IsGamma hG θ Γ) (hw : TrivialOnRational ω) (hf : IsTest hG f) :
    M.ellipticTrace Γ ω f = (M.twistedTau N : ℂ) * ∑' t, normalizedValue D A M N ω f Γ t := by
  have hn : (N.index : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (N.index_pos ellipticIndex).ne'
  have ht : (M.ambientTau : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr M.ambient_pos.ne'
  unfold normalizedValue EllipticMeasures.ellipticTrace EllipticMeasures.twistedTau
  rw [tsum_div_const, (hasSum_rationalValue D A M ω f hθ hs hΓ hw hf).tsum_eq,
    Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast]
  field_simp

theorem normalizedValue_eq_characterBlock (he : OrbitalSignStatement.{u})
    (hp : OrbitalPoissonStatement.{u}) (hθ : IsQuasiSemisimple θ 1) (hs : SplitRegular θ)
    (hΓ : IsGamma hG θ Γ) (hS : IsSigma hG θ S) (hw : TrivialOnRational ω)
    (hf : IsTest hG f) (p : S) :
    normalizedValue D A M N ω f Γ (ellipticLabel D A p.val) = M.characterBlock N ω f p.val := by
  obtain ⟨r, hr, _⟩ := (ellipticClasses hG θ).2.2.2 Γ S hΓ hS
  have hn : (N.index : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (N.index_pos ellipticIndex).ne'
  have ht : (M.ambientTau : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr M.ambient_pos.ne'
  rw [normalizedValue, rationalValue_eq_block D A M ω f hθ hs hΓ hS hr hw hf p,
    M.block_eq N ellipticIndex he hp hθ hs r hr ω f hw hf p,
    mul_div_cancel_left₀ _ (div_ne_zero ht hn)]

variable {D ω}

/-- Transport the rational orbital sum to the special pair sum on a single
elliptic special label. Labels with no rational representative give zero on both sides. -/
theorem normalizedValue_eq_pairValue (hm : SpecialMeasureStatement.{u})
    (he : OrbitalSignStatement.{u}) (hp : OrbitalPoissonStatement.{u})
    (hθ : IsQuasiSemisimple θ 1) (hs : SplitRegular θ) (hΓ : IsGamma hG θ Γ)
    (hP : IsPairSystem ω P) (hw : TrivialOnRational ω) (hf : IsTest hG f)
    (Y : SpecialData D) (hy : Y.Elliptic) (hc : Y.dx.Comparison ω (fixedAverage M.dz f) hG) :
    normalizedValue D A M N ω f Γ (specialLabel A Y) =
      pairValue A P (fixedAverage M.dz f) (specialLabel A Y) := by
  let H : PairExpansion.Comparisons.{u} := ⟨specialPairs, specialIndex, specialBracket, hm⟩
  rw [pairValue_eq_block A hG H, PairExpansion.block_eq hG H hP _ Y hy hc.1]
  by_cases h : ∃ p : EllipticPoint hG θ, ellipticLabel D A p = specialLabel A Y
  · obtain ⟨p, hpY⟩ := h
    obtain ⟨S, hS⟩ := (ellipticClasses hG θ).2.2.1
    obtain ⟨q, hq, _⟩ := hS p
    have eq := ((ellipticLabel_eq_iff D A _ _).mpr hq).symm.trans hpY
    have hqY := (ellipticLabel_eq_specialLabel_iff D A q.val Y).mp eq
    rw [← eq, normalizedValue_eq_characterBlock D A M N ω f he hp hθ hs hΓ hS hw hf q,
      SpecialData.index_rational hG specialIndex _ _ hqY,
      Enlargement.Volume.averaged_eq _ _ _ M N hc q.val hqY]
    rfl
  · have hz : Y.dx.characterSum ω (fixedAverage M.dz f) = 0 := by
      by_contra hn
      obtain ⟨p, hpY⟩ := hc.2.1 hn
      exact h ⟨p, (ellipticLabel_eq_specialLabel_iff D A p Y).mpr hpY⟩
    rw [hz, zero_div]
    exact normalizedValue_eq_zero D A M N ω f Γ _ (not_exists.mp h)

end MW
end Langlands.Stabilization.TwistedElliptic
