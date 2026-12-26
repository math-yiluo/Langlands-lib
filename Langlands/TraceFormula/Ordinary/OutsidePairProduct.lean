import Langlands.TraceFormula.Ordinary.OutsideSignedWeights
import Langlands.TraceFormula.Ordinary.OutsideLieIntersection
import Langlands.TraceFormula.Ordinary.OutsideRadical

/-! # The adjoint Euler polynomial on the intersection of the two radicals -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Classical CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix.Norms.Operator
open Langlands.Global Langlands.Stabilization.Global Langlands.LocalFactor
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open Langlands.Stabilization.Local.WeightedCharacters

namespace Langlands.TraceFormula.Ordinary.OutsideRatios.Satake
open Chamber

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {U : HeckeSpectrum F G} {V : Finset (FinitePlace F)} {p : U.Family V}
  {J : Type*} {W A Q P : Finset J} {D : W → Weight U} {f : J → PartialL}

/-- The adjoint tests for all signed weights at an outside place. -/
def signedTest (D : W → Weight U) (p : U.Family V) (v : Outside V) :=
  testAt (signedWeights D) p (Finset.Subset.refl (signed W)) v

theorem inverse_argument (d : Weight U) (p : U.Family V) (v : FinitePlace F) (t : ℝ) :
    (block d.inverse p v).argument 0 t = ((block d p v).argument 0 t)⁻¹ := by
  rw [EulerBlock.argument_eq, EulerBlock.argument_eq, ← Complex.exp_neg]
  simp [block, Weight.inverse]

theorem CentralTwist.signed {t : J → ℝ} {v : Outside V} {z : twistFixed (U.L v.val)}
    (hz : CentralTwist D p (Finset.Subset.refl W) t v z)
    {S : Finset (Bool × J)} (hS : S ⊆ signed W) :
    CentralTwist (signedWeights D) p hS (fun j => t j.2) v z := by
  rintro ⟨⟨b,w⟩, hj⟩
  have hw : w ∈ W := (Finset.mem_product.mp (hS hj)).2
  cases b
  · let d := D ⟨w,hw⟩
    change (((d.test v.val _).α z)⁻¹ : ℂˣ).val = (block d.inverse p v.val).argument 0 (t w)
    rw [Units.val_inv_eq_inv_val, inverse_argument]
    exact congrArg Inv.inv (hz ⟨w, hw⟩)
  · exact hz ⟨w, hw⟩

/-- Closed subgroups for the radical of `P` and the opposite radical of `Q`,
with their individual Lie decompositions in signed weights. -/
structure RadicalPair (D : W → Weight U) (p : U.Family V) (A Q P : Finset J) (v : Outside V) where
  first : Subgroup (ComplexGL (U.L v.val).n)
  second : Subgroup (ComplexGL (U.L v.val).n)
  closedFirst : IsClosed (first : Set (ComplexGL (U.L v.val).n))
  closedSecond : IsClosed (second : Set (ComplexGL (U.L v.val).n))
  lieFirst : Adjoint.weightSpan (signedTest D p v)
    {j | j.val ∈ oppositeSide A (A \ P)} = matrixLie first
  lieSecond : Adjoint.weightSpan (signedTest D p v)
    {j | j.val ∈ oppositeSide A Q} = matrixLie second

namespace RadicalPair
variable {v : Outside V} (N : RadicalPair D p A Q P v)

theorem lie (hi : Function.Injective fun j => (signedTest D p v j).α) :
    Adjoint.weightSpan (testAt (signedWeights D) p (pair_subset W A Q P) v) Set.univ =
      matrixLie (N.first ⊓ N.second) := by
  rw [Adjoint.matrixLie_inf N.closedFirst N.closedSecond]
  refine span_intersection _ _ _ v _ _ hi ?_ _ _ N.lieFirst N.lieSecond
  intro j
  rw [pairIndices, Finset.mem_filter, and_iff_right j.property]
  exact and_comm

/-- The twisted Frobenius action on the Lie algebra for the ordered pair. -/
def rho (hi : Function.Injective fun j => (signedTest D p v j).α)
    (x : FrobeniusLift (U.L v.val).toMatrixLGroup) (z : twistFixed (U.L v.val)) :
    Module.End ℂ (matrixLie (N.first ⊓ N.second)) :=
  Adjoint.actionOn _ _ (N.lie hi) x.property.1 z

theorem rho_apply (hi : Function.Injective fun j => (signedTest D p v j).α)
    (x : FrobeniusLift (U.L v.val).toMatrixLGroup) (z : twistFixed (U.L v.val))
    (X : matrixLie (N.first ⊓ N.second)) :
    (N.rho hi x z X).val = matrixAd (x.val * z.val) X.val := rfl

end RadicalPair

theorem Products.pair (hf : Products D p f) (hs : StarCompatible D p) (hu : Unitary p)
    (N : ∀ v : Outside V, RadicalPair D p A Q P v)
    (hi : ∀ v, Function.Injective fun j => (signedTest D p v j).α)
    (x : ∀ v : Outside V, FrobeniusLift (U.L v.val).toMatrixLGroup)
    (hx : ∀ v, Quotient.mk _ (x v) = p.value v.val v.property)
    (t : J → ℝ) (z : ∀ v : Outside V, twistFixed (U.L v.val))
    (hz : ∀ v, CentralTwist D p (Finset.Subset.refl W) t v (z v)) :
    HasPartialL (fun v : Outside V => Ideal.absNorm v.val.asIdeal)
      (fun v => eulerPolynomial ((N v).rho (hi v) (x v) (z v))) (pairL W A Q P f t) := by
  refine (hf.signed hs hu).onSubspace (pair_subset W A Q P) (fun j => t j.2)
    x hx z (fun v => (hz v).signed _) ?_ (fun v => matrixLie ((N v).first ⊓ (N v).second))
    (fun v => (N v).lie (hi v))
  intro v i j h
  have he := @hi v ⟨i.val, pair_subset W A Q P i.property⟩ ⟨j.val, pair_subset W A Q P j.property⟩ h
  exact Subtype.ext (congrArg (fun b : Chamber.signed W => b.val) he)

end Langlands.TraceFormula.Ordinary.OutsideRatios.Satake
