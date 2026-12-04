import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.LocallyConstant.Basic

/-! # Local constancy from separating reductions -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Topology

open Set

variable {X G Y V : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
  [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [TopologicalSpace Y]
variable (U : OpenSubgroup G) (q : X × G → Y) (hq : Continuous q)
  {O : Set Y} (hO : IsOpen O)

include hq hO in
/-- A right-level-invariant function on the preimage of an open is locally constant
if its locally constant reductions separate values at each fixed right coordinate. -/
theorem isLocallyConstant_of_separatingReductions {f : q ⁻¹' O → V}
    (hf : ∀ (x y : q ⁻¹' O), x.1.1 = y.1.1 → (∃ k : U, y.1.2 = x.1.2 * k) → f y = f x)
    {T : ℕ → Type*} (r : ∀ n, q ⁻¹' O → T n) (hr : ∀ n, IsLocallyConstant (r n))
    (hsep : ∀ (x y : q ⁻¹' O), x.1.2 = y.1.2 → (∀ n, r n x = r n y) → f x = f y) :
    IsLocallyConstant f := by
  apply (IsLocallyConstant.iff_exists_open f).2
  intro x
  let g := x.1.2
  let B : Set X := (fun z => q (z, g)) ⁻¹' O
  have hB : IsOpen B := hO.preimage (hq.comp (continuous_id.prodMk continuous_const))
  have hxB : x.1.1 ∈ B := x.2
  obtain ⟨N, hNB, hN, hxN, hconn⟩ :=
    (locallyConnectedSpace_iff_subsets_isOpen_isConnected.mp inferInstance)
      x.1.1 B (hB.mem_nhds hxB)
  let W : Set G := (g * ·) '' (U : Set G)
  let V' : Set (q ⁻¹' O) := Subtype.val ⁻¹' (N ×ˢ W)
  have hW : IsOpen W := (isOpenMap_mul_left g) _ U.isOpen
  have hgW : g ∈ W := ⟨1, U.one_mem, mul_one _⟩
  let lift (z : N) : q ⁻¹' O := ⟨(z.1, g), hNB z.2⟩
  have hlift : Continuous lift := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  have hNconn : PreconnectedSpace N := isPreconnected_iff_preconnectedSpace.mp hconn.isPreconnected
  refine ⟨V', (hN.prod hW).preimage continuous_subtype_val, ⟨hxN, hgW⟩, ?_⟩
  intro y hy
  let z := lift ⟨y.1.1, hy.1⟩
  obtain ⟨k, hk, hky⟩ := hy.2
  have h₁ : f y = f z := hf z y rfl ⟨⟨k, hk⟩, hky.symm⟩
  have h₂ : f z = f x := hsep z x rfl fun n => by
    have hl := (hr n).comp_continuous hlift
    have hx : lift ⟨x.1.1, hxN⟩ = x := Subtype.ext (Prod.eta _)
    have he := hl.apply_eq_of_preconnectedSpace ⟨y.1.1, hy.1⟩ ⟨x.1.1, hxN⟩
    calc r n z = (r n ∘ lift) ⟨y.1.1, hy.1⟩ := rfl
      _ = (r n ∘ lift) ⟨x.1.1, hxN⟩ := he
      _ = r n x := by rw [Function.comp_apply, hx]
  exact h₁.trans h₂

end Langlands.Topology
