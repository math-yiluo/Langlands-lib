import Langlands.Stabilization.TwistedElliptic.ToralInterpolation
import Langlands.Stabilization.TwistedElliptic.ToralCosets
import Langlands.Global.GeometricLocalTensor

/-! # Continuous extension of a local neutralization -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Filter NumberField
open scoped CategoryTheory.MonObj TensorProduct NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic.Neutralization

open Global GroupScheme Elliptic.AdelicLocalization Adelic
open Approximation (Level res lc onto)
open scoped Approximation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

variable {F : Type u} [Field F] [NumberField F]

open GaloisCohomology.Local
open scoped _root_.Topology

variable (v : FinPl F)
local notation "p" => (Sum.inl v : Pl F)

/-- The kernel of the decomposition homomorphism fixes every finite Galois
subextension of the local algebraic closure. -/
private theorem fixes (L : FiniteGaloisIntermediateField (K F p) (Ω F p))
    (σ : Γ F p) (hσ : down F p σ = 1) : σ ∈ L.toIntermediateField.fixingSubgroup := by
  let e : K F p ⊗[F] AlgebraicClosure F →ₐ[K F p] Ω F p :=
    Algebra.TensorProduct.lift (Algebra.ofId _ _) (emb F p) (fun _ _ => Commute.all _ _)
  have he (x : K F p ⊗[F] AlgebraicClosure F) : σ (e x) = e x := by
    induction x with
    | tmul a b =>
      have h : σ (emb F p b) = emb F p b := by
        rw [← Galois.decompositionMonoidHom_apply (emb F p)]
        change emb F p (down F p σ b) = _
        rw [hσ]; rfl
      change σ (algebraMap (K F p) (Ω F p) a * emb F p b) = _
      rw [map_mul, σ.commutes, h]; rfl
    | add _ _ ha hb => rw [map_add, map_add, ha, hb]
  have hex (B : Type u) [Field B] [a : Algebra (K F p) B] [b : FiniteDimensional (K F p) B] :
      Nonempty (B →ₐ[K F p] K F p ⊗[F] AlgebraicClosure F) := by
    exact @GeometricLocalTensor.finite F _ _ v B _ a b
  obtain ⟨i⟩ := hex L
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have hr : x ∈ (e.comp i).fieldRange := by rw [AlgHom.fieldRange_of_normal]; exact hx
  obtain ⟨a,rfl⟩ := hr
  exact he (i a)

/-- The same global finite quotient can be used to record any given locally
constant local cochain. -/
theorem local_factors {Y : Type*} {a : Γ F p → Y} (ha : IsLocallyConstant a) :
    ∃ L : Level F, ∀ E : Level F, L ≤ E → ∀ σ τ,
      res E (down F p σ) = res E (down F p τ) → a σ = a τ := by
  obtain ⟨D, hD⟩ := exists_finiteGalois_rightInvariant (K F p) (Ω F p) ha
  let S := (D.toIntermediateField.fixingSubgroup : Set (Γ F p))ᶜ
  have hc : IsCompact S := D.toIntermediateField.fixingSubgroup_isOpen.isClosed_compl.isCompact
  have hd : Continuous (down F p) := Galois.continuous_decompositionMonoidHom (emb F p)
  have hn : (down F p '' S)ᶜ ∈ 𝓝 1 := by
    apply (hc.image hd).isClosed.isOpen_compl.mem_nhds
    rintro ⟨σ,hσ,h⟩
    exact hσ (fixes v D σ h)
  obtain ⟨L,hL⟩ := (InfiniteGalois.krullTopology_mem_nhds_one_iff_of_isGalois _).mp hn
  refine ⟨L, fun E hE σ τ he => ?_⟩
  have hm := IntermediateField.fixingSubgroup_le
    (show L.toIntermediateField ≤ E.toIntermediateField from hE)
  have h : σ⁻¹ * τ ∈ D.toIntermediateField.fixingSubgroup := by
    by_contra hh
    exact hL (hm (inv_mul_mem_fixingSubgroup F (AlgebraicClosure F) he))
      ⟨σ⁻¹ * τ, hh, by rw [map_mul, map_inv]⟩
  have e := hD σ (σ⁻¹ * τ) h
  rw [mul_inv_cancel_left] at e
  exact e.symm

/-- Factor the two input cochains and a local solution through a common finite
level. The compatibility identities force the conjugate data to descend too. -/
theorem extend_local {M : Type*} [Group M] [MulDistribMulAction (Γ F p) M]
    (U : Gal F → MulAut M) (D : Gal F → Gal F → M)
    (B : Gal F → Gal F → MulAut M) (V : Gal F → Gal F → Gal F → M)
    (hU : ∀ g h x, U g (B g h x) * D g h = D g h * U (g * h) x)
    (hD : ∀ g h l, U g (V g h l) * D g (h * l) = D g h * D (g * h) l)
    (hB : ∀ (σ : Γ F p) g x, B (down F p σ) g (σ • x) = σ • U g x)
    (hV : ∀ (σ : Γ F p) g h, V (down F p σ) g h = σ • D g h)
    (hu : IsLocallyConstant U) (hd : IsLocallyConstant (Function.uncurry D))
    (a : Γ F p → M) (hl : IsLocallyConstant a)
    (ha : ∀ σ τ, a σ * U (down F p σ) (σ • a τ) * D (down F p σ) (down F p τ) = a (σ * τ)) :
    ∃ k : Gal F → Gal F → M, IsLocallyConstant k ∧ (∀ h, IsLocallyConstant (k h)) ∧
      (∀ (σ : Γ F p) g h, σ • k h g = k h (down F p σ * g)) ∧
      ∀ g h l, k h g * B g h (k l (g * h)) * V g h l = k (h * l) g := by
  obtain ⟨L,hL⟩ := factors hu
  obtain ⟨J,hJ⟩ := Endoscopy.Rigid.AnisotropicTorusH2.exists_finiteGalois_rightInvariant₂
    F (AlgebraicClosure F) hd
  obtain ⟨A,hA⟩ := local_factors v hl
  let E := (L ⊔ J) ⊔ A
  let r := (res E).comp (down F p)
  have fu := hL E (le_sup_left.trans le_sup_left)
  have fd (g g' h h') (hg : res E g = res E g') (hh : res E h = res E h') : D g h = D g' h' :=
    eq_of_restrictNormal_eq hJ E.toIntermediateField
      (IntermediateField.fixingSubgroup_le (show J.toIntermediateField ≤ E.toIntermediateField
        from le_sup_right.trans le_sup_left)) hg hh
  choose s hs using onto E
  let u (g) := U (s g)
  let d' (g h) := D (s g) (s h)
  let b (g h) := B (s g) (s h)
  let w (g h l) := V (s g) (s h) (s l)
  have eu (g) : u (res E g) = U g := fu _ _ (hs _)
  have ed (g h) : d' (res E g) (res E h) = D g h := fd _ _ _ _ (hs _) (hs _)
  have ub (g h x) : u g (b g h x) * d' g h = d' g h * u (g * h) x := by
    have eg := fu (s g * s h) (s (g*h)) (by rw [map_mul, hs, hs, hs])
    unfold u b d'
    rw [hU, eg]
  have dw (g h l) : u g (w g h l) * d' g (h * l) = d' g h * d' (g * h) l := by
    have es (i j) : res E (s (i*j)) = res E (s i * s j) := by rw [map_mul, hs, hs, hs]
    unfold u w d'
    rw [fd _ _ _ _ rfl (es h l), fd _ _ _ _ (es g h) rfl, hD]
  have eb (g h x) : b (res E g) (res E h) x = B g h x := by
    apply (U g).injective
    have e := ub (res E g) (res E h) x
    rw [eu, ed, ← map_mul, eu] at e
    exact mul_right_cancel (e.trans (hU g h x).symm)
  have ew (g h l) : w (res E g) (res E h) (res E l) = V g h l := by
    apply (U g).injective
    have e := dw (res E g) (res E h) (res E l)
    rw [eu, ← map_mul, ← map_mul, ed, ed, ed] at e
    exact mul_right_cancel (e.trans (hD g h l).symm)
  have eb' (σ : Γ F p) (g) (x : M) : b (r σ) g (σ • x) = σ • u g x := by
    obtain ⟨t,rfl⟩ := onto E g
    rw [MonoidHom.comp_apply, eb, hB, eu]
  have ew' (σ : Γ F p) (g h) : w (r σ) g h = σ • d' g h := by
    obtain ⟨t,rfl⟩ := onto E g
    obtain ⟨t',rfl⟩ := onto E h
    rw [MonoidHom.comp_apply, ew, hV, ed]
  obtain ⟨k,_,hk,hk'⟩ := extendNeutralization r u d' b w ub dw eb' ew' a
    (by intro σ τ; unfold r; rw [MonoidHom.comp_apply, MonoidHom.comp_apply, eu, ed, ha])
    (hA E le_sup_right) ⊤ (fun _ => trivial) (fun _ _ => trivial) (fun _ _ _ => trivial)
  refine ⟨fun h g => k (res E g) (res E h), (lc E).comp (fun t g => k (res E g) t),
    fun h => (lc E).comp (fun t => k t (res E h)), ?_, ?_⟩
  · intro σ g h
    beta_reduce
    rw [hk, map_mul]; rfl
  · intro g h l
    beta_reduce
    rw [map_mul, map_mul, ← eb, ← ew, hk']

end Langlands.Stabilization.TwistedElliptic.Neutralization
