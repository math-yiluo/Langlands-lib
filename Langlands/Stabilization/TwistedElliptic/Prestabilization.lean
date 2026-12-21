import Langlands.Stabilization.TwistedElliptic.OrbitalPoisson
import Langlands.Stabilization.TwistedElliptic.RationalBlocks

/-! # The first stabilization of the twisted elliptic trace -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer Kappa

universe u

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {hG : IsConnectedReductive G} {θ : G ≅ G}

/-- A resolution and the normalized homogeneous measure for each elliptic point. -/
structure StableMeasures (hG : IsConnectedReductive G) (θ : G ≅ G) where
  resolution : ∀ p : EllipticPoint hG θ, Resolution p
  dx : ∀ p : EllipticPoint hG θ, Volume p
  normalized : ∀ p, IsCosetTamagawa (dx p)

namespace StableMeasures

theorem exists_of_measures (h : HomogeneousMeasureStatement.{u})
    (hG : IsConnectedReductive G) (θ : G ≅ G) : Nonempty (StableMeasures hG θ) := by
  have H (p : EllipticPoint hG θ) : ∃ dx : Volume p, IsCosetTamagawa dx :=
    (h hG θ p.val p.property.1).1.exists
  choose dx hd using H
  exact ⟨⟨fun p => (hd p).choose, dx, hd⟩⟩

variable (N : StableMeasures hG θ)

open Classical in
/-- The common degree-one index `d(L)`. The empty expansion uses one. -/
def index : ℕ :=
  if h : Nonempty (EllipticPoint hG θ) then (N.resolution h.some).d else 1

theorem index_eq (h : EllipticIndexStatement.{u}) (p : EllipticPoint hG θ)
    (R : Resolution p) : N.index = R.d := by
  have hn : Nonempty (EllipticPoint hG θ) := ⟨p⟩
  rw [index, dite_eq_left hn]
  exact (h hG θ hn.some.val hn.some.property.1 (N.resolution hn.some)).2
    hn.some.property p.val p.property R

theorem index_pos (h : EllipticIndexStatement.{u}) : 0 < N.index := by
  by_cases hn : Nonempty (EllipticPoint hG θ)
  · let p := hn.some
    let R := N.resolution p
    have : Finite R.DegreeOneCokernel := (h hG θ p.val p.property.1 R).1
    rw [N.index_eq h p R]
    exact Nat.card_pos
  · rw [index, dite_eq_right hn]
    exact Nat.one_pos

end StableMeasures

namespace EllipticMeasures

variable (M : EllipticMeasures hG θ) (N : StableMeasures hG θ)

def ambientTau : ℝ := M.ambient.choose_spec.choose

theorem ambient_covolume : IsCovolume M.dg M.ambientTau :=
  M.ambient.choose_spec.choose_spec.1

theorem ambient_pos : 0 < M.ambientTau := M.ambient_covolume.2.1

/-- `τ(L) = J(L) τ(G) / d(L)`. -/
def twistedTau : ℝ := jacobian θ * M.ambientTau / N.index

theorem twistedTau_pos (hs : SplitRegular θ) (hi : 0 < N.index) :
    0 < M.twistedTau N :=
  div_pos (mul_pos (jacobian_pos θ hs) M.ambient_pos) (Nat.cast_pos.mpr hi)

/-- Inner character sum on a stable class. -/
def characterSum (ω : Character G) (f : Test G) (p : EllipticPoint hG θ) : ℂ :=
  fourierSum p (N.resolution p) (N.dx p) M ω f

/-- Stable summand, including the stable component index. -/
def characterBlock (ω : Character G) (f : Test G) (p : EllipticPoint hG θ) : ℂ :=
  M.characterSum N ω f p / (tildeIota hG θ p.val : ℂ)

variable {Γ S : Set (EllipticPoint hG θ)}

theorem block_eq (hi : EllipticIndexStatement.{u}) (he : OrbitalSignStatement.{u})
    (hp : OrbitalPoissonStatement.{u}) (hθ : IsQuasiSemisimple θ 1) (hs : SplitRegular θ)
    (r : GroupedClasses hG θ S → Γ) (hr : IsClassMap hG θ r)
    (ω : Character G) (f : Test G) (hw : TrivialOnRational ω) (hf : IsTest hG f) (p : S) :
    M.rationalBlock r ω f p =
      ((M.ambientTau : ℂ) / N.index) * M.characterBlock N ω f p.val := by
  let q (k : RationalKernel hG θ p.val.val) := (r ⟨p, k⟩).val
  have H := ((hp hG θ hθ hs p.val (N.resolution p.val)).2 (N.dx p.val)
    (N.normalized p.val) M M.ambientTau M.ambient_covolume q
    (fun k => (hr ⟨p, k⟩ _).mp rfl) ω f hw hf).2.tsum_eq
  have E (k : RationalKernel hG θ p.val.val) :
      M.kernelTerm r ω f ⟨p, k⟩ = signedTerm M ω f (q k) := by
    have hq := he hG θ (q k).val (q k).property.1
    exact (signedTerm_eq M ω f (q k) hq.1 hq.2.1).symm
  unfold rationalBlock characterBlock characterSum
  rw [tsum_congr E, H, N.index_eq hi p.val (N.resolution p.val), mul_div_assoc]

end EllipticMeasures

/-- Labesse (2004), Theorem V.2.1, including both summability assertions. -/
def PrestabilizationStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G),
    IsQuasiSemisimple θ 1 → SplitRegular θ →
    Nonempty (StableMeasures hG θ) ∧
    ∀ (M : EllipticMeasures hG θ) (N : StableMeasures hG θ),
      0 < M.twistedTau N ∧
      ∀ (Γ S : Set (EllipticPoint hG θ)), IsGamma hG θ Γ → IsSigma hG θ S →
      ∀ (ω : Character G) (f : Test G), TrivialOnRational ω → IsTest hG f →
        (∀ p : S, Summable (fourierTerm p.val (N.resolution p.val) (N.dx p.val) M ω f)) ∧
        Summable (fun p : S => M.characterBlock N ω f p.val) ∧
        M.ellipticTrace Γ ω f =
          (M.twistedTau N : ℂ) * ∑' p : S, M.characterBlock N ω f p.val

/-- Assemble the first stabilization from regrouping and the single-class identity. -/
theorem prestabilization_of_poisson
    (hm : HomogeneousMeasureStatement.{u}) (hi : EllipticIndexStatement.{u})
    (hc : EllipticClassesStatement.{u}) (hb : RationalBlocksStatement.{u})
    (he : OrbitalSignStatement.{u}) (hp : OrbitalPoissonStatement.{u}) :
    PrestabilizationStatement.{u} := by
  intro F _ _ G hG θ hθ hs
  refine ⟨StableMeasures.exists_of_measures hm hG θ, ?_⟩
  intro M N
  have hn := N.index_pos hi
  refine ⟨M.twistedTau_pos N hs hn, ?_⟩
  intro Γ S hΓ hS ω f hw hf
  obtain ⟨r, hr, _⟩ := (hc hG θ).2.2.2 Γ S hΓ hS
  obtain ⟨_, _, _, hsumm, htrace⟩ := hb hG θ hθ hs M Γ S hΓ hS r hr ω f hw hf
  have hfun : M.rationalBlock r ω f =
      fun p => ((M.ambientTau : ℂ) / N.index) * M.characterBlock N ω f p.val :=
    funext (M.block_eq N hi he hp hθ hs r hr ω f hw hf)
  rw [hfun] at hsumm htrace
  refine ⟨?_, ?_, ?_⟩
  · intro p
    exact ((hp hG θ hθ hs p.val (N.resolution p.val)).2 (N.dx p.val) (N.normalized p.val)
      M M.ambientTau M.ambient_covolume (fun k => (r ⟨p, k⟩).val)
      (fun k => (hr ⟨p, k⟩ _).mp rfl) ω f hw hf).1
  · have ht : (M.ambientTau : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr M.ambient_pos.ne'
    exact (summable_mul_left_iff (div_ne_zero ht (Nat.cast_ne_zero.mpr hn.ne'))).mp hsumm
  · rw [htrace, tsum_mul_left, ← mul_assoc, ← mul_div_assoc]
    simp [EllipticMeasures.twistedTau]

end Langlands.Stabilization.TwistedElliptic
