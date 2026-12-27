import Langlands.TraceFormula.Ordinary.OutsideClassCoefficient
import Langlands.TraceFormula.Ordinary.OutsideIntertwining
import Langlands.TraceFormula.Ordinary.OutsideNormalizer

/-! # Partial products on actual translates of Frobenius classes -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Classical CategoryTheory AlgebraicGeometry Langlands.GMFamily
open scoped CategoryTheory.MonObj Matrix.Norms.Operator
open Langlands.Global Langlands.Stabilization.Global Langlands.LocalFactor
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open Langlands.Stabilization.Local.WeightedCharacters

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.Satake
open OutsideEstimate OutsideSplitting Chamber
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {U : HeckeSpectrum F G} {V : Finset (FinitePlace F)} {p : U.Family V}

section Product
variable
  {J : Type*} [NormedAddCommGroup J] [InnerProductSpace ℝ J]
  {W : Finset J} {D : W → Weight U} {f : J → PartialL}
  (Z : ∀ v : Outside V, TwistMap D p v) (t : StrongDual ℝ J)
  (ht : ∀ v, star ((Z v).twist t).val = ((Z v).twist t).val⁻¹)

/-- On each weight space the central element acts by the twisting scalar. -/
theorem intertwines_translated (j : W) (v : Outside V) :
    Intertwines (D j) (D j) p (translated Z t ht) (t j) 0 v := by
  let x := (p.value v.val v.property).out
  let z := (Z v).twist t
  have hx : Quotient.mk _ x = p.value v.val v.property := Quotient.out_eq _
  refine ⟨x, twistLift z (ht v) x, hx, congrArg (twistClass z (ht v)) hx,
    LinearEquiv.refl ℂ _, fun X => ?_⟩
  apply Subtype.ext
  change (block (D j) p v.val).argument 0 (t j) • matrixAd x.val X.val =
    (block (D j) (translated Z t ht) v.val).argument 0 0 • matrixAd (x.val * z.val) X.val
  have h0 : (block (D j) (translated Z t ht) v.val).argument 0 0 = 1 := by
    simp [EulerBlock.argument]
  rw [h0, one_smul, Adjoint.ad_mul, Adjoint.WeightEquiv.central_action z X, map_smul]
  exact congrArg (· • matrixAd x.val X.val) ((Z v).eval t j).symm

theorem factor_translated (j : W) (v : FinitePlace F) (hv : v ∉ V) (s : ℂ) :
    (block (D j) (translated Z t ht) v).factor s 0 =
      (block (D j) p v).factor (s + Complex.I * (D j).scale * t j) 0 := by
  simpa only [Complex.ofReal_zero, mul_zero, add_zero] using
    (intertwines_translated Z t ht j ⟨v,hv⟩).factor s

theorem Products.translated (hf : Products D p f) :
    Products D (Satake.translated Z t ht) (fun j => (f j).translate (t j)) := by
  intro j
  obtain ⟨hk, σ, hσ⟩ := hf j
  refine ⟨hk, σ, fun s hs => ?_⟩
  obtain ⟨hp, hn⟩ := hσ ((f j).line s (t j)) (by simpa [PartialL.line, mul_assoc] using hs)
  refine ⟨hp.congr_fun fun v => ?_, hn⟩
  by_cases hv : v ∉ V
  · simp [hv, factor_translated Z t ht j v hv, PartialL.line, hk]
  · simp [hv]

theorem FiniteOrder.translated (hp : FiniteOrder D p) : FiniteOrder D (Satake.translated Z t ht) := by
  obtain ⟨f, hf, hg⟩ := hp
  exact ⟨_, hf.translated Z t ht, fun j hj => (hg j hj).translate _⟩

theorem Unitary.translated (hu : Unitary p) : Unitary (Satake.translated Z t ht) :=
  unitary_twistFamily _ _ _ hu

theorem StarCompatible.translated (hs : StarCompatible D p) :
    StarCompatible D (Satake.translated Z t ht) := hs

end Product

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {a L : Submodule ℝ E} {R P : Finset E} {k : E → ℝ} {T : Finset (FinitePlace F)}

section Classes
variable {W : Finset a} {D : W → Weight U} (Z : ∀ v : Outside V, TwistMap D p v)
  (hi : Function.Injective (signedVector D)) (N : LeviRadicals R k D p)

def rebaseRadicals (q : U.Family V) : LeviRadicals R k D q :=
  fun M hM Q hQ v => (N M hM Q hQ v).rebase q

/-- The scalar outside coefficient on a family of classes, with no further shift. -/
def classValue (q : U.Family V) (M : Submodule ℝ E) : ℂ :=
  determinants (fun v => (Z v).rebase q) hi (rebaseRadicals N q) M 0

/-- The corresponding scalar for a finite set of included places. -/
def finiteClassValue (h : Disjoint T V) (q : U.Family V) (M : Submodule ℝ E) : ℂ :=
  finiteDeterminants (fun v => (Z v).rebase q) hi (rebaseRadicals N q) h M 0

theorem classValue_translated (y : a)
    (hy : ∀ v, star ((Z v).twist (innerSL ℝ y)).val = ((Z v).twist (innerSL ℝ y)).val⁻¹) :
    classValue Z hi N (translated Z (innerSL ℝ y) hy) = values a (determinants Z hi N) y := by
  funext M
  by_cases hM : M ∈ leviSpaces R a
  · simp only [classValue, values, determinants, dite_eq_left hM]
    rw [determinantCoefficient_translated Z hi y hy _ (N M hM) _ 0, add_zero]
  · simp [classValue, values, determinants, hM]

theorem finiteClassValue_translated (y : a)
    (hy : ∀ v, star ((Z v).twist (innerSL ℝ y)).val = ((Z v).twist (innerSL ℝ y)).val⁻¹)
    (h : Disjoint T V) :
    finiteClassValue Z hi N h (translated Z (innerSL ℝ y) hy) =
      values a (finiteDeterminants Z hi N h) y := by
  funext M
  by_cases hM : M ∈ leviSpaces R a
  · simp only [finiteClassValue, values, finiteDeterminants, dite_eq_left hM]
    rw [finiteDeterminantCoefficient_translated Z hi y hy _ (N M hM) _ h 0, add_zero]
  · simp [finiteClassValue, values, finiteDeterminants, hM]

end Classes

variable [MeasurableSpace E] [BorelSpace E] {D : ↥(P.image (scaledRoot a k)) → Weight U}
  (hR : IsRootSet R) (ha : IsLeviSpace R a) (hP : P ∈ parabolics R a)
  (hk : ∀ β, 0 < k β) (hp : FiniteOrder D p) (hs : StarCompatible D p) (hu : Unitary p)
  (Z : ∀ v : Outside V, TwistMap D p v) (hi : Function.Injective (signedVector D))
  (N : LeviRadicals R k D p)

include hR ha hP hk hp hs hu in
theorem classValue_split (t : StrongDual ℝ a)
    (ht : ∀ v, star ((Z v).twist t).val = ((Z v).twist t).val⁻¹)
    (hL : L ∈ leviSpaces R a) (h : V ⊆ T) :
    classValue Z hi N (translated Z t ht) L = convolution (subsystem R L) a
      (classValue (restrictTwists Z h) hi (restrictRadicals N h) ((translated Z t ht).restrict h))
      (finiteClassValue Z hi N (show Disjoint (T \ V) V from
        Finset.disjoint_left.mpr fun _ hv => (Finset.mem_sdiff.mp hv).2) (translated Z t ht)) := by
  let q := translated Z t ht
  have e := congrFun (determinants_split hR ha hP hk (hs.translated Z t ht) (hu.translated Z t ht)
    (fun v => (Z v).rebase q) hi (rebaseRadicals N q) (hp.translated Z t ht) hL h) 0
  unfold combine values at e
  simp only [Submodule.coe_zero, map_zero] at e
  exact e

include hR ha hP hk hp hs hu in
theorem classValue_estimate (hL : L ∈ leviSpaces R a)
    (ht : ∀ (x : ↥(a ⊓ Lᗮ)) v, star ((Z v).twist (basePoint x)).val =
      ((Z v).twist (basePoint x)).val⁻¹) :
    AnalyticEstimate (fun x : ↥(a ⊓ Lᗮ) => classValue Z hi N (translated Z (basePoint x) (ht x)) L) := by
  have he : (fun x : ↥(a ⊓ Lᗮ) => classValue Z hi N (translated Z (basePoint x) (ht x)) L) =
      determinants Z hi N L := by
    funext x
    exact (congrFun (classValue_translated Z hi N ⟨x.val, x.property.1⟩ (ht x)) L).trans
      (values_self _ x)
  rw [he, determinants_eq hR ha hP hk hp hs hu Z hi N hL]
  exact distinct_estimate hR ha hP hk hp hL

end Langlands.TraceFormula.Ordinary.OutsideRatios.Satake
