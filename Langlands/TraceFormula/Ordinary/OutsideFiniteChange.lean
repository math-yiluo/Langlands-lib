import Langlands.TraceFormula.Ordinary.OutsideFiniteDeterminant
import Langlands.TraceFormula.Ordinary.OutsideDeterminantChange

/-! # Changing the omitted places entirely in terms of ordered determinants -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Filter Classical Langlands.GMFamily
open scoped CategoryTheory.MonObj Topology RealInnerProductSpace
open Langlands.Global Langlands.Stabilization.Global
open Langlands.Stabilization.Local.WeightedCharacters

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.Satake
open OutsideSplitting OutsideEstimate Chamber

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {U : HeckeSpectrum F G} {V T : Finset (FinitePlace F)} {p : U.Family V}
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a L : Submodule ℝ E} {R P : Finset E} {k : E → ℝ} {W : Finset a}

section Family
variable {D : W → Weight U} (Z : ∀ v : Outside V, TwistMap D p v)
  (hi : Function.Injective (signedVector D)) (N : ChamberRadicals R k L D p) (h : Disjoint T V)

/-- Chamber family of half shifts for the finite product on the removed places. -/
def finiteFamily (x : ↥(a ⊓ Lᗮ)) : Family a := fun Q Λ =>
  let t := innerSL ℝ (⟨x.val, x.property.1⟩ : a)
  if hQ : Q ∈ parabolics (subsystem R L) a then
    (finiteRatio Z hi (N Q hQ) t h)⁻¹ * finiteRatio Z hi (N Q hQ) (t + (2 : ℝ)⁻¹ • Λ) h
  else 1

theorem finiteFamily_eq (hs : StarCompatible D p) (hu : Unitary p) (x : ↥(a ⊓ Lᗮ))
    {Q : Finset E} (hQ : Q ∈ parabolics (subsystem R L) a) (Λ : StrongDual ℝ a) :
    finiteFamily Z hi N h x Q Λ = pairFamily W k L (finiteProducts T D p) x Q Λ := by
  let t := innerSL ℝ (⟨x.val, x.property.1⟩ : a)
  have ht (w : a) : t w = ⟪(w : E), (x : E)⟫ := real_inner_comm _ _
  have heq : ⇑(t + (2 : ℝ)⁻¹ • Λ) = fun w : a => ⟪(w : E), (x : E)⟫ + Λ w / 2 := by
    funext w
    simp only [add_apply, smul_apply, smul_eq_mul, ht, div_eq_inv_mul]
  simp only [finiteFamily, dite_eq_left hQ, pairFamily]
  rw [finiteRatio_eq Z hi (N Q hQ) t h hs hu,
    finiteRatio_eq Z hi (N Q hQ) (t + (2 : ℝ)⁻¹ • Λ) h hs hu, heq, (funext ht : ⇑t = _)]

/-- Take the off-wall limit and then approach the base point generically. -/
def finiteDeterminantCoefficient : ↥(a ⊓ Lᗮ) → ℂ :=
  genericCoefficient (subsystem R L) a (finiteFamily Z hi N h)

def finiteDeterminants (N' : LeviRadicals R k D p) (h' : Disjoint T V) : Coefficients a :=
  fun M => if hM : M ∈ leviSpaces R a then finiteDeterminantCoefficient Z hi (N' M hM) h' else 0

end Family

variable [MeasurableSpace E] [BorelSpace E] {D : ↥(P.image (scaledRoot a k)) → Weight U}
  (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
  (hk : ∀ β, 0 < k β) (hs : StarCompatible D p) (hu : Unitary p)
  (Z : ∀ v : Outside V, TwistMap D p v) (hi : Function.Injective (signedVector D))

include hR ha hP hk hs hu in
theorem finiteDeterminant_limit (N : ChamberRadicals R k L D p) (h : Disjoint T V)
    (hL : L ∈ leviSpaces R a) {x : ↥(a ⊓ Lᗮ)}
    (hx : ∀ w ∈ activeWeights (P.image (scaledRoot a k)) L,
      ⟪(w : E), (x : E)⟫ ∈ (finiteProducts T D p w).domain) :
    Tendsto (fun u : a => cM (subsystem R L) a (finiteFamily Z hi N h x) (innerSL ℝ u))
      (approach (subsystem R L) a) (𝓝 (finiteCoefficient T (blocks (distinctWeights hk D) p) R a P L x)) := by
  rw [← distinct_onPlaces T p hk D hR ha hP hL]
  apply (pair_limit hR ha hP hk (order_onPlaces T D p) hL (products_onPlaces T D p) hx).congr'
  exact Eventually.of_forall fun u => Finset.sum_congr rfl fun Q hQ =>
    congrArg (· * _) (finiteFamily_eq Z hi N h hs hu x hQ (innerSL ℝ u)).symm

include hR ha hP hk hs hu in
theorem finiteDeterminantCoefficient_eq (N : ChamberRadicals R k L D p) (h : Disjoint T V)
    (hL : L ∈ leviSpaces R a) : finiteDeterminantCoefficient Z hi N h =
      finiteCoefficient T (blocks (distinctWeights hk D) p) R a P L := by
  apply genericCoefficient_eq
  · rw [← distinct_onPlaces T p hk D hR ha hP hL]
    exact (distinct_estimate hR ha hP hk (order_onPlaces T D p) hL).1.continuous
  exact (regular_weights hP hk (finiteProducts T D p) L).mono fun _ hx =>
    finiteDeterminant_limit hR ha hP hk hs hu Z hi N h hL hx

variable (N : LeviRadicals R k D p)

include hR ha hP hk hs hu in
theorem finiteDeterminants_eq (h : Disjoint T V) (hL : L ∈ leviSpaces R a) :
    finiteDeterminants Z hi N h L = finiteCoefficient T (blocks (distinctWeights hk D) p) R a P L := by
  rw [finiteDeterminants, dite_eq_left hL, finiteDeterminantCoefficient_eq hR ha hP hk hs hu Z hi
    (N L hL) h hL]

include hR ha hP hk hs hu in
theorem finiteDeterminants_estimate (h : Disjoint T V) (hL : L ∈ leviSpaces R a) :
    AnalyticEstimate (finiteDeterminants Z hi N h L) := by
  rw [finiteDeterminants_eq hR ha hP hk hs hu Z hi N h hL, ← distinct_onPlaces T p hk D hR ha hP hL]
  exact distinct_estimate hR ha hP hk (order_onPlaces T D p) hL

include hR ha hP hk hs hu in
theorem determinants_split (hp : FiniteOrder D p) (hL : L ∈ leviSpaces R a) (h : V ⊆ T) :
    determinants Z hi N L = combine R a
      (determinants (restrictTwists Z h) hi (restrictRadicals N h))
      (finiteDeterminants Z hi N (show Disjoint (T \ V) V from
        Finset.disjoint_left.mpr fun _ hv => (Finset.mem_sdiff.mp hv).2)) L := by
  rw [determinants_change hR ha hP hk hp hs hu Z hi N hL h]
  funext x
  unfold combine convolution values
  refine Finset.sum_congr rfl fun M _ => Finset.sum_congr rfl fun B hB => ?_
  rw [finiteDeterminants_eq hR ha hP hk hs hu Z hi N _ (subsystem_levi hR ha hL hB).1]

end Langlands.TraceFormula.Ordinary.OutsideRatios.Satake
