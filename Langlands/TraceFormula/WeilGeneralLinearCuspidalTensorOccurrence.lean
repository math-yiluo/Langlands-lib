import Langlands.Automorphic.CuspidalSpectralPresentation
import Langlands.Representation.RestrictedTensor.LocalSeparation
import Langlands.TraceFormula.WeilGeneralLinearCuspidalLocalTensorTraceStatement

/-! # Finite tensor occurrence in a cuspidal realization -/

noncomputable section

open scoped Classical TensorProduct
open Langlands Langlands.Global Langlands.Automorphic
open Langlands.RestrictedTensor

namespace Langlands.TraceFormula

private lemma finiteStageOccurrence {k ι : Type*} [Field k]
    {G : ι → Type*} [∀ i, Group (G i)] {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] [∀ i, Nontrivial (V i)]
    (H : ∀ i, Subgroup (G i)) (ρ : ∀ i, Representation k (G i) (V i))
    (E A : Finset ι) (e : ∀ i, V i) (he : ∀ i ∉ E, ∀ g ∈ H i, ρ i g (e i) = e i)
    (hne : ∀ i ∉ E, e i ≠ 0) :
    ∃ f : Stage k V A →ₗ[k] Space k V E e, Function.Injective f ∧
      ∀ g : RestrictedGroup G H, (∀ i ∉ A, g i = 1) → ∀ x,
        f (PiTensorProduct.map (fun i : A => ρ i (g i)) x) =
          representation H ρ E e he g (f x) := by
  let U := Space k (fun i : Outside A => V i) (tailSet A E) (fun i => e i)
  have : Nontrivial U := space_nontrivial (tailSet A E) (fun i : Outside A => e i)
    (fun i hi => hne i (fun hiE => hi ((mem_tailSet A E i).mpr hiE)))
  obtain ⟨y, hy⟩ := exists_ne (0 : U)
  let b := (TensorProduct.mk k (Stage k V A) U).flip y
  let q := reassemble (K := k) E A e hne
  refine ⟨q.toLinearMap.comp b, ?_, ?_⟩
  · apply q.injective.comp
    obtain ⟨d, hd⟩ := Module.Projective.exists_dual_eq_one k hy
    let p : (Stage k V A ⊗[k] U) →ₗ[k] Stage k V A :=
      (TensorProduct.rid k (Stage k V A)).toLinearMap.comp
        (TensorProduct.map LinearMap.id d)
    have hb : Function.LeftInverse p b := by
      intro x
      change (TensorProduct.rid k (Stage k V A))
        (TensorProduct.map LinearMap.id d (x ⊗ₜ[k] y)) = x
      simp [hd]
    exact hb.injective
  · intro g hg x
    let l (i : ι) := ρ i (g i)
    have hfix := action_preserves H ρ E e he g
    have ht : (fun i : Outside A => l i) = fun i => LinearMap.id := by
      funext i
      change ρ i (g i) = 1
      rw [hg i i.2, map_one]
    have h := LinearMap.congr_fun
      (reassemble_natural E E A e e hne hne l hfix) (x ⊗ₜ[k] y)
    change q (PiTensorProduct.map (fun i : A => l i) x ⊗ₜ[k] y) =
      map E E e e l hfix (q (x ⊗ₜ[k] y))
    simpa only [q, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
      ht, Langlands.RestrictedTensor.map_id, LinearMap.id_apply] using h.symm

private lemma reindexCongr_map {I J : Type*} {V : I → Type*} {X : J → Type*}
    [∀ i, AddCommGroup (V i)] [∀ j, AddCommGroup (X j)]
    [∀ i, Module ℂ (V i)] [∀ j, Module ℂ (X j)]
    (η : I ≃ J) (c : ∀ j, X j ≃ₗ[ℂ] V (η.symm j))
    (a : ∀ j, X j →ₗ[ℂ] X j) (b : ∀ i, V i →ₗ[ℂ] V i)
    (hc : ∀ j x, c j (a j x) = b (η.symm j) (c j x))
    (x : ⨂[ℂ] j, X j) :
    let q := (PiTensorProduct.congr c).trans (PiTensorProduct.reindex ℂ V η).symm
    q (PiTensorProduct.map a x) = PiTensorProduct.map b (q x) := by
  have h : (PiTensorProduct.congr c).toLinearMap.comp (PiTensorProduct.map a) =
      (PiTensorProduct.map fun j => b (η.symm j)).comp (PiTensorProduct.congr c).toLinearMap := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro t
    simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      PiTensorProduct.map_tprod, PiTensorProduct.congr_tprod]
    exact congrArg (PiTensorProduct.tprod ℂ) (funext fun j => hc j (t j))
  dsimp only [LinearEquiv.trans_apply]
  rw [show PiTensorProduct.congr c (PiTensorProduct.map a x) =
      (PiTensorProduct.map fun j => b (η.symm j)) (PiTensorProduct.congr c x) from
    LinearMap.congr_fun h x]
  exact (PiTensorProduct.map_reindex_symm b η (PiTensorProduct.congr c x)).symm

section

open Langlands.Global.FiniteAdelicGL

variable {F : Type u} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {r : ℕ}

local instance : AddCommGroup (RationalInvariantFunctions F (r + 1)) := Submodule.addCommGroup _
local instance : AddCommGroup (ContinuousRationalFunctions F (r + 1)) := Submodule.addCommGroup _
local instance : AddCommGroup (FiniteSmoothRationalFunctions F (r + 1)) := Submodule.addCommGroup _
local instance : AddCommGroup (AutomorphicForms F (r + 1)) := Submodule.addCommGroup _
local instance : AddCommGroup (StableAutomorphicFunctions F (r + 1)) := Submodule.addCommGroup _
attribute [local instance] weilLocalTensorTraceLocalSpaceAddCommGroup
local instance (C : FiniteRealization F (r + 1)) : AddCommGroup C.Space := Submodule.addCommGroup _

set_option maxHeartbeats 2600000 in
set_option linter.auxLemma false in
/-- The tensor of the actual local components occurs in the full realization under every
finite adelic action supported on the selected places. -/
theorem cuspidalFiniteTensorOccurrence (R : CuspidalOperatorRealization F r)
    (D : CuspidalSpectralPresentation.{u, uV} R) {J : Type u} [Fintype J]
    (j : J → FinitePlace F) (hj : Function.Injective j) :
    ∃ f : (⨂[ℂ] i : J, (D.localComponent (j i)).Space) →ₗ[ℂ] R.Space,
      Function.Injective f ∧
      ∀ g : FiniteAdelicGL F (r + 1), (∀ w, (∀ i, j i ≠ w) → localProjection F (r + 1) w g = 1) →
        ∀ x, f (PiTensorProduct.map (fun i =>
          (D.localComponent (j i)).representation (localProjection F (r + 1) (j i) g)) x) =
            R.realization.finiteRepresentation g (f x) := by
  let V (w : FinitePlace F) : Type uV := D.localFactor w
  let _ : ∀ w, AddCommGroup (V w) := fun w => inferInstanceAs (AddCommGroup (D.localFactor w))
  let _ : ∀ w, Module ℂ (V w) := fun w => inferInstanceAs (Module ℂ (D.localFactor w))
  have : ∀ w, Nontrivial (V w) := fun w => by
    obtain ⟨x, hx⟩ := D.presentation.exists_nonzero_localFactor D.finiteSlice.nonzero w
    exact ⟨⟨x, 0, hx⟩⟩
  let je : J ↪ FinitePlace F := ⟨j, hj⟩
  let A := Finset.univ.map je
  let η : J ≃ A := Equiv.ofBijective (fun i => ⟨j i, Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩)
    ⟨fun i j' h => hj (congrArg Subtype.val h), fun a => by
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp a.2
      exact ⟨i, Subtype.ext hi⟩⟩
  let E := D.tensorExceptional
  let e := D.reference
  let ρ (w : FinitePlace F) := (D.localFactor w).representation
  obtain ⟨f, hf, hfg⟩ := finiteStageOccurrence (V := V)
    (fun w => (localIntegral F (r + 1) w).toSubgroup) ρ E A e
    D.reference_fixed D.presentation.reference_nonzero
  let c (i : J) := (D.presentation.localComponentEquiv D.finiteSlice.nonzero (j i)).symm
  let q := (PiTensorProduct.congr (fun i : J => (c i).toLinearEquiv)).trans
    (PiTensorProduct.reindex ℂ (fun w : A => V w) η.symm).symm
  let p := R.realization.finiteEquiv.symm.toIntertwiningMap.comp
    (D.finiteSlice.inclusion.comp D.presentation.equiv.toIntertwiningMap)
  refine ⟨p.toLinearMap.comp (f.comp q.toLinearMap),
    (R.realization.finiteEquiv.symm.injective.comp (D.finiteSlice.inclusion_injective.comp
      D.presentation.equiv.injective)).comp (hf.comp q.injective), ?_⟩
  intro g hg₀ x
  have hg : ∀ w ∉ A, localProjection F (r + 1) w g = 1 := fun w hw =>
    hg₀ w fun i hi => hw (Finset.mem_map.mpr ⟨i, Finset.mem_univ i, hi⟩)
  let a (i : J) := (D.localComponent (j i)).representation (localProjection F (r + 1) (j i) g)
  let a' (w : A) := ρ w (localProjection F (r + 1) w g)
  have hq (x : ⨂[ℂ] i : J, (D.localComponent (j i)).Space) :
      q (PiTensorProduct.map a x) = PiTensorProduct.map a' (q x) := by
    exact reindexCongr_map η.symm (fun i => (c i).toLinearEquiv) a a'
      (fun i t => LinearMap.congr_fun ((c i).isIntertwining'
        (localProjection F (r + 1) (j i) g)) t) x
  change p (f (q (PiTensorProduct.map a x))) = R.realization.finiteRepresentation g (p (f (q x)))
  calc
    _ = p (f (PiTensorProduct.map a' (q x))) := congrArg (fun z => p (f z)) (hq x)
    _ = p (tensorRepresentation F (r + 1) ρ E e D.reference_fixed g (f (q x))) :=
      congrArg (fun z => p z) (hfg (restrictedProductEquiv F (r + 1) g) hg (q x))
    _ = _ := LinearMap.congr_fun (p.isIntertwining' g) (f (q x))

end

end Langlands.TraceFormula
