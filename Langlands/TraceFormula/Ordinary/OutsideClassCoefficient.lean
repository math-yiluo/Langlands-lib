import Langlands.TraceFormula.Ordinary.OutsideClassPolynomial
import Langlands.TraceFormula.Ordinary.OutsideFiniteChange
import Mathlib.Topology.Baire.BaireMeasurable

/-! # Parameter translation through the two limits of the outside coefficient -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Filter Classical Langlands.GMFamily
open scoped CategoryTheory.MonObj Topology RealInnerProductSpace
open Langlands.Global Langlands.Stabilization.Global
open Langlands.Stabilization.Local.WeightedCharacters

namespace Langlands.TraceFormula.Ordinary
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a L : Submodule ℝ E} {R P : Finset E} {k : E → ℝ} {W : Finset a}

namespace OutsideSplitting

theorem genericCoefficient_add {X : Type*} [NormedAddCommGroup X] (y x : X)
    {c d : X → Family a} (he : ∀ z, d z = c (y + z)) :
    genericCoefficient R a d x = genericCoefficient R a c (y + x) := by
  let e := Homeomorph.addLeft y
  have h : map e (𝓝 x ⊓ residual X) = 𝓝 (y + x) ⊓ residual X := by
    rw [map_inf e.injective, e.map_nhds_eq, e.residual_map_eq]
    rfl
  unfold genericCoefficient limUnder
  rw [← h, map_map]
  simp only [he]
  rfl

end OutsideSplitting

namespace OutsideRatios.Satake
open OutsideSplitting OutsideEstimate Chamber

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {U : HeckeSpectrum F G} {V T : Finset (FinitePlace F)} {p : U.Family V} {D : W → Weight U}
  (Z : ∀ v : Outside V, TwistMap D p v) (hi : Function.Injective (signedVector D))
  (y : a) (hy : ∀ v, star ((Z v).twist (innerSL ℝ y)).val = ((Z v).twist (innerSL ℝ y)).val⁻¹)
  (Z' : ∀ v : Outside V, TwistMap D (translated Z (innerSL ℝ y) hy) v)

/-- The base functional on the Levi space associated with a quotient parameter. -/
def basePoint (x : ↥(a ⊓ Lᗮ)) : StrongDual ℝ a := innerSL ℝ (⟨x.val, x.property.1⟩ : a)

theorem basePoint_add (x : ↥(a ⊓ Lᗮ)) {w : a} (hw : w ∈ activeWeights W L) :
    basePoint ((a ⊓ Lᗮ).orthogonalProjectionOnto (y : E) + x) w =
      (innerSL ℝ y + basePoint x) w := by
  let u : ↥(a ⊓ Lᗮ) := ⟨w.val, w.property, (Finset.mem_filter.mp hw).2⟩
  change ⟪((a ⊓ Lᗮ).orthogonalProjectionOnto (y : E) : E) + (x : E), (w : E)⟫ =
    ⟪(y : E), (w : E)⟫ + ⟪(x : E), (w : E)⟫
  rw [inner_add_left, real_inner_comm (w : E) _, real_inner_comm (w : E) (y : E)]
  exact congrArg (· + ⟪(x : E), (w : E)⟫) (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left u y)

theorem pairPolynomial_add {Q B : Finset a}
    (N : ∀ v : Outside V, RadicalPair D p (activeWeights W L) Q B v)
    (N' : ∀ v : Outside V, RadicalPair D (translated Z (innerSL ℝ y) hy) (activeWeights W L) Q B v)
    (x : ↥(a ⊓ Lᗮ)) (u : StrongDual ℝ a) :
    pairPolynomial Z' hi N' (basePoint x + u) = pairPolynomial Z hi N
      (basePoint ((a ⊓ Lᗮ).orthogonalProjectionOnto (y : E) + x) + u) := by
  trans pairPolynomial Z hi N (innerSL ℝ y + (basePoint x + u))
  · rw [← pairPolynomial_translated Z hi N (innerSL ℝ y) hy]
    exact pairPolynomial_congr _ _ _ _ _ (fun _ _ => rfl)
  · apply pairPolynomial_congr
    intro w hw
    rw [← add_assoc, add_apply, add_apply (basePoint _), basePoint_add y x hw]

variable (N : ChamberRadicals R k L D p)
  (N' : ChamberRadicals R k L D (translated Z (innerSL ℝ y) hy))

theorem determinantFamily_translated (x : ↥(a ⊓ Lᗮ)) :
    determinantFamily Z' hi N' x =
      determinantFamily Z hi N ((a ⊓ Lᗮ).orthogonalProjectionOnto (y : E) + x) := by
  funext Q Λ
  by_cases hQ : Q ∈ parabolics (subsystem R L) a
  · have he := pairPolynomial_add Z hi y hy Z' (N Q hQ) (N' Q hQ) x
    have h0 := he 0
    simp only [add_zero] at h0
    unfold basePoint at h0 he
    simp only [determinantFamily, dite_eq_left hQ, orderedRatio]
    rw [h0, he]
  · simp [determinantFamily, hQ]

theorem determinantCoefficient_translated (x : ↥(a ⊓ Lᗮ)) :
    determinantCoefficient Z' hi N' x =
      determinantCoefficient Z hi N ((a ⊓ Lᗮ).orthogonalProjectionOnto (y : E) + x) :=
  genericCoefficient_add _ x (determinantFamily_translated Z hi y hy Z' N N')

theorem finiteFamily_translated (h : Disjoint T V) (x : ↥(a ⊓ Lᗮ)) :
    finiteFamily Z' hi N' h x =
      finiteFamily Z hi N h ((a ⊓ Lᗮ).orthogonalProjectionOnto (y : E) + x) := by
  funext Q Λ
  by_cases hQ : Q ∈ parabolics (subsystem R L) a
  · have he := pairPolynomial_add Z hi y hy Z' (N Q hQ) (N' Q hQ) x
    have h0 := he 0
    simp only [add_zero] at h0
    unfold basePoint at h0 he
    simp only [finiteFamily, dite_eq_left hQ, finiteRatio, finiteValue]
    rw [h0, he]
  · simp [finiteFamily, hQ]

theorem finiteDeterminantCoefficient_translated (h : Disjoint T V) (x : ↥(a ⊓ Lᗮ)) :
    finiteDeterminantCoefficient Z' hi N' h x =
      finiteDeterminantCoefficient Z hi N h ((a ⊓ Lᗮ).orthogonalProjectionOnto (y : E) + x) :=
  genericCoefficient_add _ x (finiteFamily_translated Z hi y hy Z' N N' h)

end OutsideRatios.Satake
end Langlands.TraceFormula.Ordinary
