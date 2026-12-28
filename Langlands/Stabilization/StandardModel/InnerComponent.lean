import Langlands.Stabilization.StandardModel.ComponentCentralizer

/-! The sigma comparison for components inducing inner automorphisms. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.InnerComponent

open Endoscopy.Parameter Coefficient SigmaRecursion CentralQuotientReduction
  SigmaMatrixReduction ConnectedTransversal

variable {n : ℕ} {G : Subgroup (ComplexGL n)} {z : ComplexGL n}

def Sample (G : Subgroup (ComplexGL n)) (S : Set (ComplexGL n)) : Prop :=
  ∃ D : WeylFibre G S, ∃ R, EllReps G S R ∧ iWeight D = eWeight constants G R

theorem connected_sample (hr : Reductive G) (hc : neutral G = G) : Sample G G := by
  rcases finite_or_infinite (Subgroup.center G) with h | h
  · let C := system connected
    have hG : Eligible G := ⟨hr,hc,h⟩
    exact ⟨C.weyl G hG,C.reps G hG,C.elliptic G hG,comparison C hG⟩
  · obtain ⟨D⟩ := MaximalTorus.exists_weyl hr
    refine ⟨D,∅,⟨by simp,fun x hx he => False.elim ?_⟩,?_⟩
    · exact InfiniteCenter.not_elliptic TorusTransport.conjugacy
        (fun _ ha => MaximalTorus.exists_weyl ha) hr hc hx he
    · simp [iWeight,weylWeight,InfiniteCenter.singular D,eWeight]

def Commutes (G : Subgroup (ComplexGL n)) (z : ComplexGL n) : Prop :=
  ∀ x ∈ neutral G, z*x = x*z

theorem mem (hc : Commutes G z) {x} (hx : x ∈ neutral G) : z*x ∈ Component G z := by
  change z*x*z⁻¹ ∈ neutral G
  rwa [hc _ hx,mul_inv_cancel_right]

theorem decompose (hc : Commutes G z) {x} (hx : x ∈ Component G z) :
    ∃ y ∈ neutral G, x = z*y := by
  refine ⟨x*z⁻¹,hx,?_⟩
  rw [hc _ hx,inv_mul_cancel_right]

theorem centralizer (hc : Commutes G z) (x) : cent G (z*x) = cent (neutral G) x := by
  rw [ComponentCentralizer.cent_neutral]
  ext y
  simp only [cent,Subgroup.mem_inf,Subgroup.mem_centralizer_singleton_iff]
  exact and_congr_right fun hy => by rw [← mul_assoc,← hc y hy,mul_assoc,mul_assoc,mul_left_cancel_iff]

theorem ell (ha : Algebraic G) (hz : z ∈ G) (hc : Commutes G z) {x} (hx : x ∈ neutral G) :
    Elliptic G (z*x) ↔ Elliptic (neutral G) x := by
  rw [ComponentCentralizer.elliptic ha (G.mul_mem hz (neutral_le_self G hx)),
    ComponentCentralizer.elliptic ha.neutral hx,centralizer hc]

theorem reps (ha : Algebraic G) (hz : z ∈ G) (hc : Commutes G z)
    {R} (hR : EllReps (neutral G) (neutral G) R) :
    EllReps G (Component G z) (R.image (z * ·)) := by
  constructor
  · intro s hs
    obtain ⟨r,hr,rfl⟩ := Finset.mem_image.mp hs
    obtain ⟨hm,he⟩ := hR.1 r hr
    exact ⟨mem hc hm,(ell ha hz hc hm).mpr he⟩
  · intro s hs he
    obtain ⟨x,hx,rfl⟩ := decompose hc hs
    obtain ⟨r,⟨hr,a,ha',heq⟩,hu⟩ := hR.2 x hx ((ell ha hz hc hx).mp he)
    rw [neutral_idem] at ha'
    refine ⟨z*r,⟨Finset.mem_image_of_mem _ hr,a,ha',?_⟩,?_⟩
    · rw [← mul_assoc,← hc a ha',mul_assoc z,mul_assoc z,heq]
    · rintro y ⟨hy,b,hb,hby⟩
      obtain ⟨u,hu',rfl⟩ := Finset.mem_image.mp hy
      rw [← mul_assoc,← hc b hb,mul_assoc z,mul_assoc z,mul_left_cancel_iff] at hby
      exact congrArg (z * ·) (hu u ⟨hu',b,by rwa [neutral_idem],hby⟩)

theorem weight (hc : Commutes G z) (R : Finset (ComplexGL n)) :
    eWeight constants G (R.image (z * ·)) = eWeight constants (neutral G) R := by
  unfold eWeight
  rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel h)]
  exact Finset.sum_congr rfl fun x _ => congrArg (fun H : Subgroup (ComplexGL n) =>
    (componentOrder H : ℝ)⁻¹ * constants (neutral H)) (centralizer hc x)

def base (P : BasedTorus (neutral G)) : BasedTorus G where
  T := P.T
  chart := P.chart
  le := by simpa only [neutral_idem] using P.le
  maximal := by simpa only [neutral_idem] using P.maximal
  positive := P.positive
  chamber := by simpa only [neutral_idem] using P.chamber

theorem normalizes (hc : Commutes G z) (P : BasedTorus G) :
    z ∈ Subgroup.normalizer (P.T : Set _) := by
  apply Subgroup.mem_normalizer_iff.mpr
  intro x
  constructor
  · intro hx
    rwa [hc x (P.le hx),mul_inv_cancel_right]
  · intro hx
    have he := hc _ (P.le hx)
    rw [inv_mul_cancel_right] at he
    have h : z*x*z⁻¹ = x := mul_left_cancel he
    rwa [h] at hx

def fibre (hc : Commutes G z) (D : WeylFibre (neutral G) (neutral G)) :
    WeylFibre G (Component G z) where
  base := base D.base
  W := D.W
  finite := D.finite
  rep w := z * D.rep w
  mem w := ⟨mem hc (D.mem w).1,Subgroup.mul_mem _ (normalizes hc (base D.base)) (D.mem w).2⟩
  complete := by
    intro x hx hn
    obtain ⟨y,hy,rfl⟩ := decompose hc hx
    have h : y ∈ Subgroup.normalizer ((base D.base).T : Set _) := by
      simpa using Subgroup.mul_mem _ (Subgroup.inv_mem _ (normalizes hc (base D.base))) hn
    simp only [mul_inv_rev,mul_assoc,inv_mul_cancel_left]
    exact D.complete y hy h
  action := D.action
  induced := by
    intro w α u v h
    rw [← mul_assoc ((base D.base).chart.coord u).val,← hc _
      ((base D.base).le ((base D.base).chart.coord u).property),mul_assoc z,mul_assoc z,
      mul_left_cancel_iff] at h
    exact D.induced w α u v h

theorem sample (hr : Reductive G) (hz : z ∈ G) (hc : Commutes G z) :
    Sample G (Component G z) := by
  obtain ⟨D,R,hR,h⟩ := connected_sample (TorusCentralizer.neutral_reductive hr) (neutral_idem G)
  exact ⟨fibre hc D,_,reps hr.1 hz hc hR,h.trans (weight hc R).symm⟩

def Outer : Prop :=
  ∀ {m : ℕ} (H : Subgroup (ComplexGL m)), Reductive H →
    ¬Nonempty (TorusChart (neutral H)) → ∀ g ∈ H,
    (∀ z ∈ Component H g, ¬Commutes H z) → Sample H (Component H g)

theorem reduce (t : TorusComparisonStatement) (ho : Outer) : SigmaStatement := by
  apply QuotientComponents.reduce t
  intro m H hr _ hn g hg
  by_cases h : ∀ z ∈ Component H g, ¬Commutes H z
  · exact ho H hr hn g hg h
  push Not at h
  obtain ⟨z,hz,hc⟩ := h
  have hm : z ∈ H := by
    simpa using H.mul_mem (neutral_le_self H (show z*g⁻¹ ∈ neutral H from hz)) hg
  rw [← SigmaUnionReduction.same.mpr hz]
  exact sample hr hm hc

end Langlands.Stabilization.StandardModel.InnerComponent
