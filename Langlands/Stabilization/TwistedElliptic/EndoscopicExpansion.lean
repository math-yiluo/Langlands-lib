import Langlands.Stabilization.TwistedElliptic.EndoscopicMeasure
import Langlands.Stabilization.TwistedElliptic.EndoscopicSum

/-! # Stabilization from matching after central averaging -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer EndoscopicPartition

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [NumberField F] {L : QuasiSplitChart F}
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {D : TwistedInnerForm θ L}
  {hG : IsConnectedReductive G} {ha : EndoscopicAutomorphismStatement.{u}}
  {Q : Set (EllipticEndoscopy L)} {ω : Character G} {Γ : Set (EllipticPoint hG θ)}

namespace EllipticEndoscopy.Measures

variable {A : EllipticEndoscopy L} (m : A.Measures D ha)
  (M : EllipticMeasures hG θ) (N : StableMeasures hG θ) (g : A.FunctionSpace D)

/-- The stable integral with the split Haar ratio removed. -/
def normalized (z : A.ConormClasses D ha) : ℂ := m.value g z / (m.ratio M : ℂ)

/-- Matching of the central averages in the proof of V.4.2. -/
def AveragedMatching (f : Test G) : Prop :=
  ∀ (z : A.ConormClasses D ha) (U : AdmissibleTriple D), U.A.Links A D U.point z.val.out →
    m.value g z = (m.ratio M : ℂ) * U.pair.orbital (fixedAverage M.dz f)

theorem ratio_ne (hs : SplitCentreStatement.{u}) : (m.ratio M : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr (show (m.ratio M : ℝ) > 0 from (m.ratio_spec M hs).1).ne'

theorem normalized_eq (hs : SplitCentreStatement.{u}) {f : Test G}
    (h : m.AveragedMatching M g f) (z : A.ConormClasses D ha) (U : AdmissibleTriple D)
    (hu : U.A.Links A D U.point z.val.out) :
    m.normalized M g z = U.pair.orbital (fixedAverage M.dz f) := by
  rw [normalized, h z U hu, mul_div_cancel_left₀ _ (m.ratio_ne M hs)]

theorem weighted_eq (z : A.ConormClasses D ha) :
    weighted D ha A (m.normalized M g) z =
      ((A.outerIndex : ℂ) * (m.ratio M : ℂ))⁻¹ * m.term g z := by
  simp only [weighted, normalized, term, div_eq_mul_inv, mul_inv_rev]
  ring

theorem summable_term (hs : SplitCentreStatement.{u}) (hy : EndoscopicWeylStatement.{u})
    (h : Summable fun z => weighted D ha A (m.normalized M g) z) :
    Summable (m.term g) := by
  have hn : (A.outerIndex : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (A.outerIndex_pos hy).ne'
  apply (summable_mul_left_iff (inv_ne_zero (mul_ne_zero hn (m.ratio_ne M hs)))).mp
  exact h.congr (m.weighted_eq M g)

theorem cancel_measures :
    (m.coefficient M N : ℂ) * m.ST g =
      (M.twistedTau N : ℂ) * ∑' z, weighted D ha A (m.normalized M g) z := by
  have ht := Complex.ofReal_ne_zero.mpr m.tau_pos.ne'
  simp_rw [m.weighted_eq M g]
  rw [tsum_mul_left, coefficient, ST, Complex.ofReal_div, Complex.ofReal_mul,
    Complex.ofReal_mul, Complex.ofReal_natCast, div_eq_mul_inv, mul_inv_rev]
  calc
    _ = (M.twistedTau N : ℂ) * (((A.outerIndex : ℂ) * (m.ratio M : ℂ))⁻¹ *
          ∑' z, m.term g z) * ((m.tau : ℂ)⁻¹ * m.tau) := by ring
    _ = _ := by rw [inv_mul_cancel₀ ht, mul_one]

end EllipticEndoscopy.Measures

namespace EndoscopicExpansion

variable (M : EllipticMeasures hG θ) (N : StableMeasures hG θ)
    (m : (B : Q) → B.val.Measures D ha) (f : Test G) (g : (B : Q) → B.val.FunctionSpace D)

/-- Convergence of the stable sums and the outer sum, and the elliptic identity. -/
def Identity (Γ : Set (EllipticPoint hG θ)) (ω : Character G) : Prop :=
  (∀ B : Q, Summable ((m B).term (g B))) ∧
  (Summable fun B : Q => ((m B).coefficient M N : ℂ) * (m B).ST (g B)) ∧
  M.ellipticTrace Γ ω f = ∑' B : Q, ((m B).coefficient M N : ℂ) * (m B).ST (g B)

theorem of_averaged_matching (H : EndoscopicPartition.Inputs.{u})
    (hi : EndoscopicIndexStatement.{u}) (hy : EndoscopicWeylStatement.{u})
    (hs : SplitCentreStatement.{u}) (hp : PairExpansionStatement.{u})
    (hθ : IsQuasiSemisimple θ 1) (hr : SplitRegular θ) (hw : TrivialOnRational ω)
    (hΓ : IsGamma hG θ Γ) (hQ : IsEndoscopicSystem D ω Q) (hf : IsTest hG f)
    (hm : ∀ B : Q, (m B).AveragedMatching M (g B) f) :
    Identity M N m f g Γ ω := by
  obtain ⟨R⟩ := exists_arrangement hG H hQ
  obtain ⟨hsum,htrace⟩ := (hp hG D hθ hr ω hw).2 M N Γ R.P hΓ R.system f hf
  let O := fun B : Q => (m B).normalized M (g B)
  have hag : Agrees ha (fixedAverage M.dz f) O :=
    fun B => (m B).normalized_eq M (g B) hs (hm B)
  obtain ⟨habs,he⟩ := R.reindex hG H ha hi hy hQ hag hsum
  refine ⟨fun B => (m B).summable_term M (g B) hs hy (habs.sigma_factor B), ?_, ?_⟩
  · apply (habs.sigma.mul_left (M.twistedTau N : ℂ)).congr
    exact fun B => ((m B).cancel_measures M N (g B)).symm
  · rw [htrace, he, ← tsum_mul_left]
    exact tsum_congr fun B => ((m B).cancel_measures M N (g B)).symm

end EndoscopicExpansion
end Langlands.Stabilization.TwistedElliptic
