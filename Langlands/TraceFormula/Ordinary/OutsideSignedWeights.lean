import Langlands.TraceFormula.Ordinary.OutsideWeightFamily

/-! # The ordered pair of chambers on signed weight indices -/

noncomputable section
set_option autoImplicit false
open Classical CategoryTheory AlgebraicGeometry Filter Langlands.GMFamily
open scoped CategoryTheory.MonObj RealInnerProductSpace Topology
open Langlands.Global Langlands.Stabilization.Global

namespace Langlands.TraceFormula.Ordinary.OutsideRatios
open OutsideSplitting OutsideEstimate

variable {J : Type*} {W A : Finset J}

namespace Chamber

/-- The `true` copy uses the test on the opposite of the reference chamber. -/
def signed (W : Finset J) : Finset (Bool × J) := Finset.univ ×ˢ W

def signedL (f : J → PartialL) (j : Bool × J) : PartialL :=
  if j.1 then f j.2 else (f j.2).reflect

/-- The weights of the radical opposite to the chamber with directions `Q`. -/
def oppositeSide (A Q : Finset J) : Set (Bool × J) :=
  {j | j.2 ∈ A ∧ (j.1 = true ↔ j.2 ∈ Q)}

/-- Weights of the radical of `P` that occur in the opposite radical of `Q`. -/
def pairIndices (W A Q P : Finset J) : Finset (Bool × J) :=
  (signed W).filter fun j => j ∈ oppositeSide A Q ∩ oppositeSide A (A \ P)

theorem pair_subset (W A Q P : Finset J) : pairIndices W A Q P ⊆ signed W :=
  Finset.filter_subset _ _

/-- Partial product in the order $Q\mid P$. -/
def pairL (W A Q P : Finset J) (f : J → PartialL) (t : J → ℝ) : ℂ → ℂ :=
  value (pairIndices W A Q P) (signedL f) (fun j => t j.2)

theorem pairL_same (W A Q : Finset J) (f : J → PartialL) (t : J → ℝ) :
    pairL W A Q Q f t = 1 := by
  have he : pairIndices W A Q Q = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro j hj
    obtain ⟨_, ⟨ha, hq⟩, _, hp⟩ := Finset.mem_filter.mp hj
    have hn : j.2 ∉ Q := fun h => (Finset.mem_sdiff.mp (hp.mp (hq.mpr h))).2 h
    exact hn (hq.mp (hp.mpr (Finset.mem_sdiff.mpr ⟨ha, hn⟩)))
  funext s
  simp [pairL, value, he]

theorem pairL_opposite (hA : A ⊆ W) {Q P : Finset J}
    (hop : ∀ w ∈ A, w ∈ P ↔ w ∉ Q) (f : J → PartialL) (t : J → ℝ) :
    pairL W A Q P f t = value A (select Q f (fun w => (f w).reflect)) t := by
  funext s
  unfold pairL value
  refine Finset.prod_bij' (fun j _ => j.2) (fun w _ => (decide (w ∈ Q), w))
    (fun _ h => (Finset.mem_filter.mp h).2.1.1) ?_ ?_ (fun _ _ => rfl) ?_
  · intro w hw
    simp [pairIndices, signed, hA hw, oppositeSide, hw, hop w hw]
    exact Classical.em _
  · rintro ⟨b, w⟩ hj
    have hb : b = true ↔ w ∈ Q := (Finset.mem_filter.mp hj).2.1.2
    cases b <;> simp_all
  · intro j hj
    have hb : j.1 = true ↔ j.2 ∈ Q := (Finset.mem_filter.mp hj).2.1.2
    simp only [signedL, select, hb]

/-- Quotient of the ordered partial products at zero and one. -/
def pairRatio (W A Q P : Finset J) (f : J → PartialL) (t : J → ℝ) :=
  pairL W A Q P f t 0 / pairL W A Q P f t 1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a : Submodule ℝ E}

/-- The family built from the ordered pair of a chamber and its opposite. -/
def pairFamily (W : Finset a) (k : E → ℝ) (L : Submodule ℝ E) (f : a → PartialL)
    (x : E) : Family a := fun Q Λ =>
  let A := activeWeights W L
  let B := Q.image (scaledRoot a k)
  (pairRatio W A B (A \ B) f (fun w => ⟪(w : E), x⟫))⁻¹ *
    pairRatio W A B (A \ B) f (fun w => ⟪(w : E), x⟫ + Λ w / 2)

theorem pairFamily_eq (W : Finset a) (k : E → ℝ) (L : Submodule ℝ E)
    (f : a → PartialL) (x : E) : pairFamily W k L f x = weightFamily W k L f x := by
  funext Q Λ
  have hA : activeWeights W L ⊆ W := Finset.filter_subset _ _
  have hop (B : Finset a) (w : a) (hw : w ∈ activeWeights W L) :
      w ∈ activeWeights W L \ B ↔ w ∉ B := by simp [hw]
  simp only [pairFamily, pairRatio, pairL_opposite hA (hop _), weightFamily, ratio]

end Chamber

namespace Satake
open Chamber

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {U : HeckeSpectrum F G} {V : Finset (FinitePlace F)} {p : U.Family V}

/-- The tests for the two signs of the reference weights. -/
def signedWeights (D : W → Weight U) (j : signed W) : Weight U :=
  let d := D ⟨j.val.2, (Finset.mem_product.mp j.property).2⟩
  if j.val.1 then d else d.inverse

theorem Products.signed {D : W → Weight U} {f : J → PartialL} (hf : Products D p f)
    (hs : StarCompatible D p) (hu : Unitary p) : Products (signedWeights D) p (signedL f) := by
  rintro ⟨⟨b,w⟩, hj⟩
  have hw : w ∈ W := (Finset.mem_product.mp hj).2
  cases b
  · exact hf.inverse hs hu ⟨w, hw⟩
  · exact hf ⟨w, hw⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {a L : Submodule ℝ E} {R P : Finset E} {k : E → ℝ}
  {D : ↥(P.image (scaledRoot a k)) → Weight U}

theorem pair_limit (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
    (hk : ∀ β, 0 < k β) (hp : FiniteOrder D p) (hL : L ∈ leviSpaces R a)
    {f : a → PartialL} (hf : Products D p f) {x : ↥(a ⊓ Lᗮ)}
    (hx : ∀ w ∈ activeWeights (P.image (scaledRoot a k)) L, ⟪(w : E), (x : E)⟫ ∈ (f w).domain) :
    Tendsto (fun u : a => cM (subsystem R L) a
      (pairFamily (P.image (scaledRoot a k)) k L f x) (innerSL ℝ u))
      (approach (subsystem R L) a) (𝓝 (distinct R hk D p hp L x)) := by
  rw [pairFamily_eq]
  exact weight_limit hR ha hP hk hp hL hf hx

end Satake
end Langlands.TraceFormula.Ordinary.OutsideRatios
