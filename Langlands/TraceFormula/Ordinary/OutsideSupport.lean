import Langlands.TraceFormula.Ordinary.OutsideLeviWeight

/-! # Outside products supported on a subset of chamber roots -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Filter Classical Langlands.GMFamily
open scoped CategoryTheory.MonObj Topology ComplexConjugate
open Langlands.Global Langlands.Stabilization.Global

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.Satake
open OutsideSplitting OutsideEstimate

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  {U : HeckeSpectrum F G} {V : Finset (FinitePlace F)} {p : U.Family V}

section Products
variable {J : Type*} {P S : Finset J} {D : P → Weight U} {f : J → PartialL}

/-- Use the original tests at precisely the selected indices. -/
def onSubset (D : P → Weight U) (hS : S ⊆ P) (β : S) : Weight U :=
  D ⟨β.val, hS β.property⟩

/-- Give the other indices the zero weight space in the dual Levi. -/
def supported (D : P → Weight U) (S : Finset J) (β : P) : Weight U :=
  if β.val ∈ S then D β else (D β).onLevi

/-- Extend the partial products to the full chamber at the prescribed scales. -/
def extendByOne (D : P → Weight U) (S : Finset J) (f : J → PartialL) (β : J) : PartialL :=
  if β ∈ S then f β else if h : β ∈ P then
    PartialL.unitProduct (D ⟨β, h⟩).scale (D ⟨β, h⟩).nonzero
  else PartialL.unitProduct 1 one_ne_zero

theorem Products.supported {hS : S ⊆ P} (hf : Products (onSubset D hS) p f) :
    Products (supported D S) p (extendByOne D S f) := by
  intro β
  by_cases hβ : β.val ∈ S
  · simpa only [Satake.supported, extendByOne, ite_eq_left hβ, onSubset] using hf ⟨β.val, hβ⟩
  · simpa only [Satake.supported, extendByOne, ite_eq_right hβ, dite_eq_left β.property] using
      hasL_onLevi (D β) p

theorem order_extendByOne (D : P → Weight U) (hf : ∀ β ∈ S, (f β).FiniteOrder) :
    ∀ β ∈ P, (extendByOne D S f β).FiniteOrder := by
  intro β hβ
  unfold extendByOne
  split
  · exact hf β ‹_›
  · exact PartialL.order_unitProduct _ _

theorem FiniteOrder.supported {hS : S ⊆ P} (hp : FiniteOrder (onSubset D hS) p) :
    FiniteOrder (supported D S) p := by
  obtain ⟨f, hf, ho⟩ := hp
  exact ⟨_, hf.supported, order_extendByOne D ho⟩

theorem value_extendByOne (D : P → Weight U) (hS : S ⊆ P) (T Q : Finset J)
    (f : J → PartialL) (t : J → ℝ) (s : ℂ) :
    Chamber.value (P ∩ T) (Chamber.select Q (extendByOne D S f)
      (fun β => (extendByOne D S f β).reflect)) t s =
    Chamber.value (S ∩ T) (Chamber.select Q f (fun β => (f β).reflect)) t s := by
  unfold Chamber.value
  have h : S ∩ T ⊆ P ∩ T := Finset.inter_subset_inter hS (Finset.Subset.refl T)
  rw [← Finset.prod_subset h]
  · refine Finset.prod_congr rfl fun β hβ => ?_
    simp only [Chamber.select, extendByOne, ite_eq_left (Finset.mem_inter.mp hβ).1]
  · intro β hβ hn
    obtain ⟨hP, hT⟩ := Finset.mem_inter.mp hβ
    have hs : β ∉ S := fun hb => hn (Finset.mem_inter.mpr ⟨hb, hT⟩)
    by_cases hq : β ∈ Q <;>
      simp [Chamber.select, hq, extendByOne, hs, hP, PartialL.unitProduct, PartialL.reflect]

end Products

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a L : Submodule ℝ E} {R P S : Finset E} {D : P → Weight U} {f : E → PartialL}

theorem family_extendByOne (D : P → Weight U) (hS : S ⊆ P) (T : Finset E)
    (a : Submodule ℝ E) (f : E → PartialL) (x : E) :
    family a (P ∩ T) (partialRatios (extendByOne D S f)) x =
      Chamber.halfShift a (S ∩ T) f (fun β => (f β).reflect) x := by
  let g := extendByOne D S f
  have he : pairedRatios g (fun β => (g β).reflect) = partialRatios g := by
    simp only [pairedRatios, partialRatios, show (fun β => (g β).reflect.ratio) =
      (fun β t => conj ((g β).ratio t)) from funext fun β => funext (g β).reflect_ratio]
  rw [← he, ← Chamber.halfShift_eq]
  funext Q Λ
  simp only [Chamber.halfShift, Chamber.ratio, g, value_extendByOne D hS]

variable [MeasurableSpace E] [BorelSpace E]

/-- Compute the full coefficient from a chamber product on the selected indices. -/
theorem supported_limit (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    {hS : S ⊆ P} (hp : FiniteOrder (onSubset D hS) p) (hL : L ∈ leviSpaces R a)
    (hf : Products (onSubset D hS) p f) {x : ↥(a ⊓ Lᗮ)}
    (hx : ∀ β ∈ S, (restrictedRoot a β : E) ∈ Lᗮ → coord a x β ∈ (f β).domain) :
    Tendsto (fun u : a => cM (subsystem R L) a
      (Chamber.halfShift a (S ∩ subsystem R L) f (fun β => (f β).reflect) x) (innerSL ℝ u))
      (approach (subsystem R L) a) (𝓝 (r R a (supported D S) p hp.supported L x)) := by
  rw [r_eq hR ha hP hp.supported hL hf.supported, ← family_extendByOne D hS]
  apply partial_limit hR ha hP (order_extendByOne D (hp.choose_spec.1.growth hf hp.choose_spec.2)) hL
  intro β _ _ hv
  simp only [extendByOne]
  split
  · exact hx β ‹_› hv
  · split <;> exact ⟨⟨analyticAt_const, one_ne_zero⟩, ⟨analyticAt_const, one_ne_zero⟩⟩

end Langlands.TraceFormula.Ordinary.OutsideRatios.Satake
