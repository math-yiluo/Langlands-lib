import Langlands.TraceFormula.Ordinary.OutsideDeterminantRatio

/-! # Chamber limits from determinants on the intersections of radicals -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Filter Classical Langlands.GMFamily
open scoped CategoryTheory.MonObj Topology RealInnerProductSpace
open Langlands.Global Langlands.Stabilization.Global
open Langlands.Stabilization.Local.WeightedCharacters

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.Satake
open OutsideSplitting Chamber

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {U : HeckeSpectrum F G} {V : Finset (FinitePlace F)} {p : U.Family V}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a L : Submodule ℝ E} {R P : Finset E} {k : E → ℝ} {W : Finset a}

/-- For each chamber of the subsystem use its opposite as the second index. -/
abbrev ChamberRadicals (R : Finset E) (k : E → ℝ) (L : Submodule ℝ E)
    (D : W → Weight U) (p : U.Family V) :=
  ∀ Q ∈ parabolics (subsystem R L) a, ∀ v : Outside V,
    RadicalPair D p (activeWeights W L) (Q.image (scaledRoot a k))
      (activeWeights W L \ Q.image (scaledRoot a k)) v

variable {D : W → Weight U} {f : a → PartialL}

/-- Quotient of the ordered normalizing factors at the half shift and at the base point. -/
def determinantFamily (Z : ∀ v : Outside V, TwistMap D p v)
    (hi : Function.Injective (signedVector D)) (N : ChamberRadicals R k L D p)
    (x : ↥(a ⊓ Lᗮ)) : Family a := fun Q Λ =>
  let t := innerSL ℝ (⟨x.val, x.property.1⟩ : a)
  if hQ : Q ∈ parabolics (subsystem R L) a then
    (orderedRatio Z hi (N Q hQ) t)⁻¹ * orderedRatio Z hi (N Q hQ) (t + (2 : ℝ)⁻¹ • Λ)
  else 1

theorem determinantFamily_eq (hf : Products D p f) (hs : StarCompatible D p) (hu : Unitary p)
    (Z : ∀ v : Outside V, TwistMap D p v) (hi : Function.Injective (signedVector D))
    (N : ChamberRadicals R k L D p) {x : ↥(a ⊓ Lᗮ)}
    (hx : ∀ w ∈ activeWeights W L, ⟪(w : E), (x : E)⟫ ∈ (f w).domain) :
    ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ a), ∀ Q ∈ parabolics (subsystem R L) a,
      determinantFamily Z hi N x Q Λ = pairFamily W k L f x Q Λ := by
  let t := innerSL ℝ (⟨x.val, x.property.1⟩ : a)
  have ht (w : a) : t w = ⟪(w : E), (x : E)⟫ := real_inner_comm _ _
  have h0 : ∀ w ∈ activeWeights W L, t w ∈ (f w).domain := fun w hw => by
    rw [ht]; exact hx w hw
  have he : ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ a), ∀ w ∈ activeWeights W L,
      (t + (2 : ℝ)⁻¹ • Λ) w ∈ (f w).domain := by
    refine (eventually_all_finset _).mpr fun w hw => ?_
    have hc : Continuous (fun Λ : StrongDual ℝ a => (t + (2 : ℝ)⁻¹ • Λ) w) := by fun_prop
    exact hc.continuousAt.eventually ((f w).open_domain.eventually_mem (by simpa using h0 w hw))
  filter_upwards [he] with Λ hΛ Q hQ
  simp only [determinantFamily, dite_eq_left hQ, pairFamily]
  have heq : ⇑(t + (2 : ℝ)⁻¹ • Λ) = fun w : a => ⟪(w : E), (x : E)⟫ + Λ w / 2 := by
    funext w
    simp only [add_apply, smul_apply, smul_eq_mul, ht, div_eq_inv_mul]
  rw [orderedRatio_eq hf hs hu Z hi (N Q hQ) h0, orderedRatio_eq hf hs hu Z hi (N Q hQ) hΛ,
    heq, (funext ht : ⇑t = _)]

variable [MeasurableSpace E] [BorelSpace E]

theorem determinant_limit (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hk : ∀ β, 0 < k β) {D : ↥(P.image (scaledRoot a k)) → Weight U} (hp : FiniteOrder D p)
    (hL : L ∈ leviSpaces R a) (hf : Products D p f) (hs : StarCompatible D p) (hu : Unitary p)
    (Z : ∀ v : Outside V, TwistMap D p v) (hi : Function.Injective (signedVector D))
    (N : ChamberRadicals R k L D p) {x : ↥(a ⊓ Lᗮ)}
    (hx : ∀ w ∈ activeWeights (P.image (scaledRoot a k)) L, ⟪(w : E), (x : E)⟫ ∈ (f w).domain) :
    Tendsto (fun u : a => cM (subsystem R L) a (determinantFamily Z hi N x) (innerSL ℝ u))
      (approach (subsystem R L) a) (𝓝 (distinct R hk D p hp L x)) := by
  apply (pair_limit hR ha hP hk hp hL hf hx).congr'
  have ht : Tendsto (innerSL ℝ : a → StrongDual ℝ a) (approach (subsystem R L) a) (𝓝 0) := by
    simpa using ((innerSL ℝ (E := a)).continuous.tendsto 0).mono_left
      (show approach (subsystem R L) a ≤ 𝓝 0 from nhdsWithin_le_nhds)
  filter_upwards [ht.eventually (determinantFamily_eq hf hs hu Z hi N hx)] with u hu'
  exact Finset.sum_congr rfl fun Q hQ => congrArg (· * _) (hu' Q hQ).symm

end Langlands.TraceFormula.Ordinary.OutsideRatios.Satake
