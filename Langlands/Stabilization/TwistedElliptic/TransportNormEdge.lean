import Langlands.Stabilization.TwistedElliptic.CochainTransport
import Mathlib.Topology.Algebra.Group.Neighborhood

/-! # Edge classes represented by finite norms -/

noncomputable section

open Filter Topology

namespace Langlands.Stabilization.TwistedElliptic.CoeffComplex.Transport

universe u

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {D E : CoeffComplex Γ}

/-- Two edge classes are represented by the norms of `z` and `φ.c z` along
the same list of group elements. Left multiplication can be absorbed into
a permutation of the list when evaluating the two correction terms. -/
def NormEdge (φ : D.Transport E) (x : D.H0) (y : E.H0) : Prop :=
  ∃ (ι : Type u) (_ : Fintype ι) (s : ι → Γ) (z : D.C) (p : D.cycles) (q : E.cycles),
    D.classOf p = x ∧ E.classOf q = y ∧
    p.val = (1, 1, ∏ i, D.γ (s i) z) ∧
    q.val = (1, 1, ∏ i, E.γ (s i) (φ.c z)) ∧
    ∀ σ, ∃ e : ι ≃ ι, ∀ i, φ.V (σ * s i) z = φ.V (s (e i)) z ∧
      ∀ τ, φ.W τ (σ * s i) z = φ.W τ (s (e i)) z

omit [Group Γ] in
private theorem lc_prod {ι M : Type u} [CommGroup M] (f : ι → Γ → M)
    (hf : ∀ i, IsLocallyConstant (f i)) (t : Finset ι) :
    IsLocallyConstant (fun σ => ∏ i ∈ t, f i σ) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact IsLocallyConstant.const (1 : M)
  | @insert i t hi ih =>
    simp only [Finset.prod_insert hi]
    exact (hf i).mul ih

/-- The corrections on the norm of a point are a total boundary. -/
theorem NormEdge.onH0 {φ : D.Transport E} {x : D.H0} {y : E.H0}
    (h : φ.NormEdge x y) : φ.onH0 x = y := by
  obtain ⟨ι, inst, s, z, p, q, rfl, rfl, hp, hq, hperm⟩ := h
  have hV (σ : Γ) : (∏ i, φ.V (σ * s i) z) = ∏ i, φ.V (s i) z := by
    obtain ⟨e, he⟩ := hperm σ
    exact (Finset.prod_congr rfl (fun i _ => (he i).1)).trans
      (Equiv.prod_comp e (fun i => φ.V (s i) z))
  have hW (σ τ : Γ) : (∏ i, φ.W σ (τ * s i) z) = ∏ i, φ.W σ (s i) z := by
    obtain ⟨e, he⟩ := hperm τ
    exact (Finset.prod_congr rfl (fun i _ => (he i).2 σ)).trans
      (Equiv.prod_comp e (fun i => φ.W σ (s i) z))
  have hlc : IsLocallyConstant (fun σ => (∏ i, φ.W σ (s i) z)⁻¹) :=
    (lc_prod (fun i σ => φ.W σ (s i) z) (fun i =>
      (φ.lcW z).comp_continuous (continuous_id.prodMk (continuous_const (y := s i))))
      Finset.univ).inv
  change (QuotientGroup.mk (φ.cycles p) : E.H0) = QuotientGroup.mk q
  rw [QuotientGroup.eq]
  change ∃ t, E.boundary t = (φ.triples p.val)⁻¹ * q.val
  rw [hp, hq]
  refine ⟨(⟨_, hlc⟩, ∏ i, φ.V (s i) z), ?_⟩
  ext a
  · rcases a with ⟨σ, τ⟩
    simp only [CoeffComplex.boundary, triples, MonoidHom.coe_mk, OneHom.coe_mk,
      LocallyConstant.coe_mk, Prod.fst_mul, Prod.fst_inv, Pi.mul_apply, Pi.inv_apply,
      Pi.one_apply, map_one, one_mul, mul_one, map_inv, map_prod, φ.actW,
      Finset.prod_div_distrib, Finset.prod_mul_distrib, hW]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_inv]
    abel
  · simp only [CoeffComplex.boundary, triples, MonoidHom.coe_mk, OneHom.coe_mk,
      LocallyConstant.coe_mk, Prod.snd_mul, Prod.fst_mul, Prod.snd_inv, Prod.fst_inv,
      Pi.mul_apply, Pi.inv_apply, Pi.one_apply, map_one, one_mul, mul_one, map_inv,
      map_prod, φ.actV, Finset.prod_div_distrib, Finset.prod_mul_distrib, hV]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div, ofMul_inv]
    abel
  · simp only [CoeffComplex.boundary, triples, MonoidHom.coe_mk, OneHom.coe_mk,
      Prod.snd_mul, Prod.snd_inv, map_prod, φ.actC, Finset.prod_mul_distrib,
      inv_mul_cancel_left]

/-- A common open parametrization of norm edges suffices for continuity
and openness, even if the parametrizations are not surjective. -/
theorem continuous_open_of_normEdge [TopologicalSpace D.H0] [IsTopologicalGroup D.H0]
    [TopologicalSpace E.H0] [IsTopologicalGroup E.H0] (φ : D.Transport E)
    {P : Type*} [TopologicalSpace P] (p : P) (f : P → D.H0) (g : P → E.H0)
    (hf : f p = 1) (hg : g p = 1)
    (cf : Continuous f) (of' : IsOpenMap f) (cg : Continuous g) (og : IsOpenMap g)
    (h : ∀ t, φ.NormEdge (f t) (g t)) :
    Continuous φ.onH0 ∧ IsOpenMap φ.onH0 := by
  have hf' : Filter.map f (𝓝 p) = 𝓝 (1 : D.H0) := by
    rw [← hf]
    exact le_antisymm (cf.tendsto p) (of'.nhds_le p)
  have hg' : Filter.map g (𝓝 p) = 𝓝 (1 : E.H0) := by
    rw [← hg]
    exact le_antisymm (cg.tendsto p) (og.nhds_le p)
  have hmap : Filter.map φ.onH0 (𝓝 1) = 𝓝 1 := by
    rw [← hf', Filter.map_map, show φ.onH0 ∘ f = g from funext fun t => (h t).onH0, hg']
  exact ⟨continuous_of_tendsto_nhds_one φ.onH0 hmap.le,
    IsTopologicalGroup.isOpenMap_iff_nhds_one.mpr hmap.ge⟩

end Langlands.Stabilization.TwistedElliptic.CoeffComplex.Transport
