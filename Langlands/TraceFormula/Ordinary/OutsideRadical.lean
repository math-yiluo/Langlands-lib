import Langlands.TraceFormula.Ordinary.OutsideWeightSum

/-! Realizing a chamber product on an intersection of two Lie subspaces. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Classical CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix.Norms.Operator
open Langlands.Global Langlands.Stabilization.Global Langlands.LocalFactor
open Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open Langlands.Stabilization.Local.WeightedCharacters

namespace Langlands.TraceFormula.Ordinary.OutsideRatios

namespace Adjoint
variable {W : Type*} [Group W] {R : TwistedMatrixLGroup W} {J : Type*}
  (A : J → AdjointTest R) {g : ComplexGL R.n} {w : W}

/-- Restrict a single twisted conjugation to a subspace given by a weight decomposition. -/
def actionOn (H : Submodule ℂ (Mat R.n)) (hH : weightSpan A Set.univ = H)
    (hg : (g, w) ∈ R.group) (z : twistFixed R) : Module.End ℂ H :=
  (matrixAd (g * z.val)).restrict (by rw [← hH]; exact stable_span A hg z Set.univ)

theorem euler_actionOn (H : Submodule ℂ (Mat R.n)) (hH : weightSpan A Set.univ = H)
    (hg : (g, w) ∈ R.group) (z : twistFixed R) :
    eulerPolynomial (actionOn A H hH hg z) = eulerPolynomial (spanAction A hg z) := by
  subst H
  rfl

end Adjoint

namespace Satake
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {U : HeckeSpectrum F G} {V : Finset (FinitePlace F)} {p : U.Family V}
  {J : Type*} {P S : Finset J} {D : P → Weight U} {f : J → PartialL}

/-- The central element realizes all specified imaginary shifts simultaneously. -/
def CentralTwist (D : P → Weight U) (p : U.Family V) (hS : S ⊆ P) (t : J → ℝ)
    (v : Outside V) (z : twistFixed (U.L v.val)) : Prop :=
  ∀ β : S, ((testAt D p hS v β).α z : ℂ) =
    (block (D ⟨β.val, hS β.property⟩) p v.val).argument 0 (t β.val)

theorem denominator_eq_actionOn (D : P → Weight U) (p : U.Family V) (hS : S ⊆ P)
    (t : J → ℝ) (v : Outside V) (x : FrobeniusLift (U.L v.val).toMatrixLGroup)
    (hx : Quotient.mk _ x = p.value v.val v.property) (z : twistFixed (U.L v.val))
    (hz : CentralTwist D p hS t v z)
    (ha : Function.Injective fun β => (testAt D p hS v β).α)
    (H : Submodule ℂ (Mat (U.L v.val).n))
    (hH : Adjoint.weightSpan (testAt D p hS v) Set.univ = H) :
    Chamber.denominator S (blocks D p v.val) t =
      eulerPolynomial (Adjoint.actionOn _ H hH x.property.1 z) := by
  rw [denominator_eq_twisted D p hS t v x hx, Adjoint.euler_actionOn]
  refine Adjoint.euler_spanAction _ x.property.1 z ha _ (fun X β => ?_)
  rw [hz β]
  rfl

theorem Products.onSubspace (hf : Products D p f) (hS : S ⊆ P) (t : J → ℝ)
    (x : ∀ v : Outside V, FrobeniusLift (U.L v.val).toMatrixLGroup)
    (hx : ∀ v, Quotient.mk _ (x v) = p.value v.val v.property)
    (z : ∀ v : Outside V, twistFixed (U.L v.val))
    (hz : ∀ v, CentralTwist D p hS t v (z v))
    (ha : ∀ v, Function.Injective fun β => (testAt D p hS v β).α)
    (H : ∀ v : Outside V, Submodule ℂ (Mat (U.L v.val).n))
    (hH : ∀ v, Adjoint.weightSpan (testAt D p hS v) Set.univ = H v) :
    HasPartialL (fun v : Outside V => Ideal.absNorm v.val.asIdeal)
      (fun v => eulerPolynomial (Adjoint.actionOn _ (H v) (hH v) (x v).property.1 (z v)))
      (Chamber.value S f t) := by
  simpa only [fun v => denominator_eq_actionOn D p hS t v (x v) (hx v) (z v) (hz v)
    (ha v) (H v) (hH v)] using hf.hasPartialL hS t

/-- The common weights span the intersection of the two given Lie spaces. -/
theorem span_intersection (D : P → Weight U) (p : U.Family V) (hS : S ⊆ P)
    (v : Outside V) (A B : Set P)
    (ha : Function.Injective fun β => (testAt D p (Finset.Subset.refl P) v β).α)
    (hs : ∀ β : P, β.val ∈ S ↔ β ∈ A ∩ B)
    (X Y : Submodule ℂ (Mat (U.L v.val).n))
    (hX : Adjoint.weightSpan (testAt D p (Finset.Subset.refl P) v) A = X)
    (hY : Adjoint.weightSpan (testAt D p (Finset.Subset.refl P) v) B = Y) :
    Adjoint.weightSpan (testAt D p hS v) Set.univ = X ⊓ Y := by
  rw [← hX, ← hY, ← Adjoint.weightSpan_inter _ ha]
  apply le_antisymm
  · exact iSup₂_le fun β _ => le_iSup₂_of_le (⟨β.val, hS β.property⟩ : P)
      ((hs _).mp β.property) le_rfl
  · exact iSup₂_le fun β hβ => le_iSup₂_of_le (⟨β.val, (hs β).mpr hβ⟩ : S)
      (Set.mem_univ _) le_rfl

theorem Products.onIntersection (hf : Products D p f) (hS : S ⊆ P) (t : J → ℝ)
    (x : ∀ v : Outside V, FrobeniusLift (U.L v.val).toMatrixLGroup)
    (hx : ∀ v, Quotient.mk _ (x v) = p.value v.val v.property)
    (z : ∀ v : Outside V, twistFixed (U.L v.val))
    (hz : ∀ v, CentralTwist D p hS t v (z v)) (A B : Set P)
    (ha : ∀ v, Function.Injective fun β => (testAt D p (Finset.Subset.refl P) v β).α)
    (hs : ∀ β : P, β.val ∈ S ↔ β ∈ A ∩ B)
    (X Y : ∀ v : Outside V, Submodule ℂ (Mat (U.L v.val).n))
    (hX : ∀ v, Adjoint.weightSpan (testAt D p (Finset.Subset.refl P) v) A = X v)
    (hY : ∀ v, Adjoint.weightSpan (testAt D p (Finset.Subset.refl P) v) B = Y v) :
    HasPartialL (fun v : Outside V => Ideal.absNorm v.val.asIdeal)
      (fun v => eulerPolynomial (Adjoint.actionOn _ (X v ⊓ Y v)
        (span_intersection D p hS v A B (ha v) hs _ _ (hX v) (hY v)) (x v).property.1 (z v)))
      (Chamber.value S f t) := by
  refine hf.onSubspace hS t x hx z hz ?_ (fun v => X v ⊓ Y v) _
  intro v b c h
  have he := @ha v ⟨b.val, hS b.property⟩ ⟨c.val, hS c.property⟩ h
  exact Subtype.ext (congrArg (fun i : P => i.val) he)

end Satake
end Langlands.TraceFormula.Ordinary.OutsideRatios
