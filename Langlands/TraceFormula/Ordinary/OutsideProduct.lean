import Langlands.TraceFormula.Ordinary.OutsidePartial
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! # Euler products on a right half-plane and uniqueness after finite deletion -/

noncomputable section
set_option autoImplicit false
open Langlands.GMFamily Filter Classical
open scoped Topology ComplexConjugate

namespace Langlands.TraceFormula.Ordinary.OutsideRatios
open OutsideEstimate

variable {V : Type*} {A : Set V} {B : V → EulerBlock} {f g : ℂ → ℂ}

/-- `A` indexes the places included in the product. In a right half-plane
finite subproducts converge to the stated nonzero value. -/
def HasEulerProduct (A : Set V) (B : V → EulerBlock) (f : ℂ → ℂ) : Prop :=
  ∃ σ : ℝ, ∀ z : ℂ, σ < z.re →
    HasProd (A.mulIndicator fun v => (B v).factor z 0) (f z) ∧ f z ≠ 0

private theorem right_nhds (σ : ℝ) : ∀ᶠ z in 𝓝[≠] ((σ + 1 : ℝ) : ℂ), σ < z.re := by
  apply eventually_nhdsWithin_of_eventually_nhds
  exact (isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp)

/-- The nonzero germ follows from the product on its half-plane of convergence. -/
def PartialL.ofEulerProduct (k : ℝ) (hk : k ≠ 0) (hf : MeromorphicOn f Set.univ)
    (hp : HasEulerProduct A B f) : PartialL where
  scale := k
  hs := hk
  value := f
  mero := hf
  nontrivial := by
    obtain ⟨σ, hσ⟩ := hp
    exact ⟨_, (right_nhds σ).mono fun z hz => (hσ z hz).2⟩

namespace HasEulerProduct

/-- Twisting every local factor translates the argument of the partial function. -/
theorem twist {F : PartialL} (hf : HasEulerProduct A B F.value)
    (hk : ∀ v ∈ A, (B v).scale = F.scale) :
    ∃ σ : ℝ, ∀ z : ℂ, σ < z.re → ∀ t : ℝ,
      HasProd (A.mulIndicator fun v => (B v).factor z t) (F.value (F.line z t)) ∧
        F.value (F.line z t) ≠ 0 := by
  obtain ⟨σ, hσ⟩ := hf
  refine ⟨σ, fun z hz t => ?_⟩
  obtain ⟨hp, hn⟩ := hσ (F.line z t) (by simpa [PartialL.line] using hz)
  refine ⟨hp.congr_fun fun v => ?_, hn⟩
  by_cases hv : v ∈ A
  · simp [hv, EulerBlock.factor, EulerBlock.denominator, EulerBlock.argument_eq, hk v hv,
      PartialL.line]
  · simp [hv]

/-- The product away from finitely many additional places has the predicted
value throughout the original half-plane of convergence. -/
theorem deplete {F : PartialL} (hf : HasEulerProduct A B F.value)
    {T : Finset V} (hT : (T : Set V) ⊆ A) :
    HasEulerProduct (A \ (T : Set V)) B (F.deplete T B).value := by
  obtain ⟨σ, hσ⟩ := hf
  refine ⟨σ, fun z hz => ?_⟩
  obtain ⟨hp, hn⟩ := hσ z hz
  have hne (v : V) (hv : v ∈ T) : (B v).denominator z 0 ≠ 0 := by
    intro he
    exact hn (hp.unique (hasProd_zero_of_exists_eq_zero ⟨v, by
      rw [Set.mulIndicator_of_mem (hT hv)]
      simp [EulerBlock.factor, he]⟩))
  let d := (T : Set V).mulIndicator fun v => (B v).denominator z 0
  have hd : HasProd d (∏ v ∈ T, (B v).denominator z 0) := by
    have he : (∏ v ∈ T, d v) = ∏ v ∈ T, (B v).denominator z 0 :=
      Finset.prod_congr rfl fun v hv => Set.mulIndicator_of_mem (show v ∈ (T : Set V) from hv) _
    rw [← he]
    exact hasProd_prod_of_ne_finset_one fun v hv => Set.mulIndicator_of_notMem hv _
  refine ⟨(hp.mul hd).congr_fun fun v => ?_, mul_ne_zero hn (Finset.prod_ne_zero_iff.mpr hne)⟩
  by_cases hv : v ∈ T
  · have hvA := hT hv
    simp [d, hv, hvA, EulerBlock.factor, hne v hv]
  · by_cases hvA : v ∈ A <;> simp [d, hv, hvA]

/-- Two meromorphic continuations of the same product agree as punctured
neighborhood germs, without a convention about their values at poles. -/
theorem germ (hf : HasEulerProduct A B f) (hg : HasEulerProduct A B g)
    (hm : MeromorphicOn f Set.univ) (hn : MeromorphicOn g Set.univ) (z : ℂ) :
    f =ᶠ[𝓝[≠] z] g := by
  obtain ⟨σ, hσ⟩ := hf
  obtain ⟨τ, hτ⟩ := hg
  have hz : meromorphicOrderAt (f - g) ((max σ τ + 1 : ℝ) : ℂ) = ⊤ := by
    apply meromorphicOrderAt_eq_top_iff.mpr
    filter_upwards [right_nhds (max σ τ)] with w hw
    exact sub_eq_zero.mpr ((hσ w (max_lt_iff.mp hw).1).1.unique (hτ w (max_lt_iff.mp hw).2).1)
  have h := (hm.sub hn).meromorphicOrderAt_eq_top_of_isPreconnected isPreconnected_univ
    (Set.mem_univ _) (Set.mem_univ z) hz
  filter_upwards [meromorphicOrderAt_eq_top_iff.mp h] with w hw
  exact sub_eq_zero.mp hw

theorem ratio_eq {F G : PartialL} (hf : HasEulerProduct A B F.value)
    (hg : HasEulerProduct A B G.value) (hk : F.scale = G.scale)
    {t : ℝ} (ht : t ∈ F.domain ∩ G.domain) : F.ratio t = G.ratio t := by
  have he (s : ℂ) (h : t ∈ F.good s) (h' : t ∈ G.good s) :
      F.value (F.line s t) = G.value (G.line s t) := by
    have heq : G.line s t = F.line s t := by simp [PartialL.line, hk]
    have ha := h'.1
    rw [heq] at ha ⊢
    exact tendsto_nhds_unique_of_eventuallyEq
      (h.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
      (ha.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (hf.germ hg F.mero G.mero _)
  exact congrArg₂ (· / ·) (he 0 ht.1.1 ht.2.1) (he 1 ht.1.2 ht.2.2)

end HasEulerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {R P : Finset E} {a : Submodule ℝ E} {p q : Coefficients a}

/-- The enlarged set of omitted places may have its own choice of meromorphic
continuation and corresponding regular domain. -/
theorem change_product (T : Finset V) (b : V → E → EulerBlock) (F G : E → PartialL)
    (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hT : (T : Set V) ⊆ A) (hb : ∀ β ∈ P, ∀ v ∈ T, (b v β).scale = (F β).scale)
    (hk : ∀ β ∈ P, (F β).scale = (G β).scale)
    (hF : ∀ β ∈ P, HasEulerProduct A (fun v => b v β) (F β).value)
    (hG : ∀ β ∈ P, HasEulerProduct (A \ (T : Set V)) (fun v => b v β) (G β).value)
    (hp : Extends R a (fun β => (F β).domain) (raw R a P (partialRatios F)) p)
    (hq : Extends R a (fun β => (G β).domain) (raw R a P (partialRatios G)) q)
    {L : Submodule ℝ E} (hL : L ∈ leviSpaces R a) :
    p L = combine R a q (finiteCoefficient T b R a P) L := by
  let D := fun β => (depleted T b F β).domain ∩ (G β).domain
  have ho (β : E) : IsOpen (D β) := (depleted T b F β).open_domain.inter (G β).open_domain
  have hd (β : E) : Dense (D β) := (depleted T b F β).dense_domain.inter_of_isOpen_right
    (G β).dense_domain (G β).open_domain
  refine change_unramified T b hR ha hP (D' := D)
    (fun β _ => ⟨(F β).open_domain, (F β).dense_domain⟩)
    (fun β _ => ⟨ho β, hd β⟩) (regular_partial F) hp ?_ hL
  intro W hW
  have he := hq.restrict (D' := D) (fun _ _ ht => ht.2) W hW
  refine ⟨he.1, Set.EqOn.trans (raw_congr hP ((mem_leviSpaces_iff hR ha W).mp hW).1
    (fun β _ => ho β) ?_) he.2⟩
  intro β hβ t ht
  have hnew := ((hF β hβ).deplete hT).ratio_eq (hG β hβ) (hk β hβ) ht
  have heq := ((F β).ratio_deplete T (fun v => b v β) (hb β hβ) t).symm.trans hnew
  refine ⟨heq, ?_⟩
  simpa only [Factors.remove, Factors.prod, partialRatios, unramified,
    map_div₀, map_prod] using congrArg (starRingEnd ℂ) heq

end Langlands.TraceFormula.Ordinary.OutsideRatios
