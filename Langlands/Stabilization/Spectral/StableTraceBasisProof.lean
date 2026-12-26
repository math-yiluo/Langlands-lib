import Langlands.Stabilization.Spectral.StableTraceBasis
import Langlands.Stabilization.Spectral.AdelicTraceBasesProof

/-! # Stability and cuspidal separation in an orthogonal expansion -/

noncomputable section
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Module
open scoped CategoryTheory.MonObj InnerProductSpace

namespace Langlands.Stabilization.Spectral

open Global AdelicTwist.Stability TraceBasis

universe j e l z

/-- A character occurring at only one point in the support can be isolated. -/
private theorem central_isolation {J : Type j} {Z : Type z} [Group Z]
    (χ : J → Z →* ℂ) (u : J → ℂ) (hu : (Function.support u).Finite)
    (hz : ∀ r : Z, HasSum (fun k => u k * χ k r) 0)
    (i : J) (hi : ∀ k, χ k = χ i → k ≠ i → u k = 0) : u i = 0 := by
  classical
  by_contra hn
  let s := hu.toFinset
  have him : i ∈ s := hu.mem_toFinset.mpr hn
  let w (c : Z →* ℂ) := ∑ k ∈ s with χ k = c, u k
  have hw : w (χ i) = 0 := by
    apply linearIndependent_iff'.mp (linearIndependent_monoidHom Z ℂ)
      (s.image χ) w _ (χ i) (Finset.mem_image_of_mem χ him)
    funext r
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, w, Finset.sum_mul]
    have hp : ∀ k ∈ s, χ k ∈ s.image χ := fun _ => Finset.mem_image_of_mem χ
    calc
      _ = ∑ c ∈ s.image χ, ∑ k ∈ s with χ k = c, u k * χ k r := by
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun k hk => ?_
        rw [(Finset.mem_filter.mp hk).2]
      _ = ∑ k ∈ s, u k * χ k r := Finset.sum_fiberwise_of_maps_to hp _
      _ = 0 := by
        rw [← (hz r).tsum_eq]
        exact (tsum_eq_sum (s := s) (fun k hk => by
          have he : u k = 0 := by simpa [s, Function.mem_support] using hk
          rw [he, zero_mul])).symm
  unfold w at hw
  have him' : i ∈ s.filter (fun k => χ k = χ i) := Finset.mem_filter.mpr ⟨him, rfl⟩
  rw [Finset.sum_eq_single_of_mem i him'
    (fun k hk hki => hi k (Finset.mem_filter.mp hk).2 hki)] at hw
  exact hn hw

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {D : AdelicTwist F G} {A : D.Stability}
  {K : AdelicLevels F G} {V : Finset (FinitePlace F)} {J : Type j}
  {ψ : J → D.Test → ℂ} {a : J → ℂ}

private theorem finite_on_test
    (ha : FiniteAtTypes (AdelicSpectrum.displayedTypes D K V) ψ a) (t : D.Test) :
    (Function.support fun k => a k * ψ k t).Finite := by
  obtain ⟨T, hT⟩ := AdelicSpectrum.exists_displayedTypes D K V t
  apply (ha T).subset
  intro i hi
  obtain ⟨hx, hy⟩ := mul_ne_zero_iff.mp (Function.mem_support.mp hi)
  exact ⟨hx, t, hT, hy⟩

private theorem sum_on_nullSpan
    (ha : FiniteAtTypes (AdelicSpectrum.displayedTypes D K V) ψ a)
    (hs : A.StableAt K V (TraceBasis.trace ψ a))
    {x : J → ℂ} (hx : x ∈ A.nullSpan K V ψ) : HasSum (fun k => a k * x k) 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    rw [← hs f hf]
    exact (summable_of_hasFiniteSupport (finite_on_test ha f)).hasSum
  | zero => simp
  | add x y _ _ hx hy => simpa only [Pi.add_apply, mul_add, add_zero] using hx.add hy
  | smul c x _ hx =>
    simpa only [Pi.smul_apply, smul_eq_mul, mul_left_comm (a _) c, mul_zero] using hx.mul_left c

private theorem eval_on_nullSpan {i : J} (h : ∀ f ∈ A.nullTests K V, ψ i f = 0)
    {x : J → ℂ} (hx : x ∈ A.nullSpan K V ψ) : x i = 0 := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨f, hf, rfl⟩ := hx
    exact h f hf
  | zero => rfl
  | add x y _ _ hx hy => simp [hx, hy]
  | smul c x _ hx => simp [hx]

/-- Vanishing on null products detects the stable terms, level by level. -/
theorem stableTraceBasis : StableTraceBasisStatement.{j,e,l,z} := by
  classical
  intro F _ _ G _ _ D A K V J E _ _ L Q d horth hzero hprod B levi level Z _ χ cusp H a ha
  let φ := tests L Q
  have hvan : ∀ i, A.StableFactors K V (d i) → ∀ f ∈ A.nullTests K V, φ i f = 0 := by
    intro i hi f hf
    obtain ⟨h, hh, u, hu, hn⟩ := hf
    by_cases he : f.val = 0
    · exact hzero f he i
    rw [show φ i f = _ from hprod h f hh he i]
    exact Finset.prod_eq_zero hu (hi h f hh he u hu hn)
  constructor
  · intro hs
    suffices h : ∀ n, ∀ i, level (levi i) = n → a i ≠ 0 → A.StableFactors K V (d i) from
      fun i => h _ i rfl
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro i hlevel hai
      by_contra hi
      obtain ⟨t, ht, hpair⟩ := H.pairing (levi i) (χ i) (Q i)
      let u (k : J) := if levi k = levi i ∧ ¬A.StableFactors K V (d k) then a k * φ k t else 0
      have hu : (Function.support u).Finite := by
        apply (finite_on_test ha t).subset
        intro k hk
        change u k ≠ 0 at hk
        unfold u at hk
        split at hk
        · exact hk
        · exact (hk rfl).elim
      have hz : ∀ r : Z, HasSum (fun k => u k * χ k r) 0 := by
        intro r
        obtain ⟨f, g, hfg, hoff, hf, hg⟩ := H.projection (levi i) t ht r
        have eq : (fun k => u k * χ k r) = (fun k => a k * (φ k f - φ k g)) := by
          funext k
          by_cases hk : A.StableFactors K V (d k)
          · have hz' : φ k f - φ k g = 0 := eval_on_nullSpan (hvan k hk) hfg
            simp [u, hk, hz']
          by_cases he : levi k = levi i
          · simp only [u, ite_eq_left (And.intro he hk), φ, hf k he, hg k he hk, sub_zero]
            ring
          by_cases hlt : level (levi k) < level (levi i)
          · have h0 : a k = 0 := by
              by_contra hne
              exact hk (ih _ (hlt.trans_eq hlevel) k rfl hne)
            simp [u, h0]
          · obtain ⟨h1, h2⟩ := hoff k (le_of_not_gt hlt) he
            simp [u, he, φ, h1, h2]
        rw [eq]
        exact sum_on_nullSpan ha hs hfg
      have hui : u i = 0 := by
        apply central_isolation χ u hu hz i
        intro k hχ hki
        by_cases he : levi k = levi i
        · have h0 : φ k t = 0 := (hpair k he hχ).trans (horth (Ne.symm hki))
          simp [u, h0]
        · simp [u, he]
      have hn : φ i t ≠ 0 := by
        rw [show φ i t = _ from hpair i rfl rfl]
        exact inner_self_ne_zero.mpr (Q.ne_zero i)
      exact mul_ne_zero hai hn (by simpa [u, hi] using hui)
  · intro hs f hf
    unfold TraceBasis.trace
    refine (tsum_congr (g := fun _ : J => (0 : ℂ)) ?_).trans tsum_zero
    intro i
    by_cases hi : a i = 0
    · rw [hi, zero_mul]
    · change a i * φ i f = 0
      rw [hvan i (hs i hi) f hf, mul_zero]

end Langlands.Stabilization.Spectral
