import Langlands.Stabilization.TwistedElliptic.InnerOutsideComparison
import Langlands.GroupScheme.AutomorphicAction

/-! # Continuous families of geometric adelic points -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Topology TensorProduct
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic.GeometricTransport

open GroupScheme Global Adelic

set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] [NumberField F]
  {B H : GroupScheme (Spec (CommRingCat.of F))} {X : Type u} [TopologicalSpace X]

local notation "K" => AlgebraicClosure F
local notation "T" => C(X, 𝔸[F])

/-- Evaluate a family at a parameter, keeping its geometric coefficients. -/
def evalAt (F : Type u) [Field F] [NumberField F] (x : X) :
    (AlgebraicClosure F ⊗[F] C(X, 𝔸[F])) →ₐ[AlgebraicClosure F] GeomAdeles F :=
  Algebra.TensorProduct.map (AlgHom.id _ _) (ContinuousMap.evalAlgHom F _ x)

/-- A family obtained by evaluating one point over the scalar extension
of the ring of continuous adelic functions. -/
def ContinuousFamily (g : X → WidePoints H) : Prop :=
  ∃ u : Lie.AffinePoints H (K ⊗[F] T), ∀ x, Lie.affineMap H ((evalAt F x).restrictScalars F) u = g x

namespace ContinuousFamily

theorem const (g : WidePoints H) : ContinuousFamily (fun _ : X => g) := by
  let c : 𝔸[F] →ₐ[F] T :=
    { toFun := fun a => ContinuousMap.const X a
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  refine ⟨Lie.affineMap H (Algebra.TensorProduct.map (AlgHom.id F K) c) g, fun x => ?_⟩
  have h : ((evalAt F x).restrictScalars F).comp (Algebra.TensorProduct.map (AlgHom.id F K) c) =
      AlgHom.id F _ := by
    apply Algebra.TensorProduct.ext'
    intro a b
    rfl
  rw [← Lie.affineMap_comp, h, Lie.affineMap_id]

theorem of_continuous [IsAffine H.X.left] {g : X → AdelicGroupPoints F H} (hg : Continuous g) :
    ContinuousFamily (fun x => extend H (g x)) := by
  let c := ContinuousMap.compRightAlgHom F (𝔸[F]) (⟨g, hg⟩ : C(X, AdelicGroupPoints F H))
  refine ⟨Lie.affineMap H (Algebra.TensorProduct.includeRight.comp c) (universalPoint H), fun x => ?_⟩
  have he : ((evalAt F x).restrictScalars F).comp (Algebra.TensorProduct.includeRight.comp c) =
      Algebra.TensorProduct.includeRight.comp (ContinuousMap.evalAlgHom F (𝔸[F]) (g x)) := by
    ext a
    rfl
  rw [← Lie.affineMap_comp, he, Lie.affineMap_comp, universalPoint_specialize]
  rfl

theorem continuous {g : X → AdelicGroupPoints F H}
    (hg : ContinuousFamily (fun x => extend H (g x))) : Continuous g := by
  obtain ⟨u, hu⟩ := hg
  apply (H.continuous_affinePoints_iff (CommAlgCat.of F 𝔸[F]) g).mpr
  intro a
  refine continuous_of_tmul (fun x => ContinuousMap.evalAlgHom F (𝔸[F]) x)
    (fun m => m.continuous) (H.affinePointEvaluation (CommAlgCat.of F (K ⊗[F] T)) u a) _
    (fun x => ?_)
  have h := congrArg (fun z => H.affinePointEvaluation (CommAlgCat.of F (GeomAdeles F)) z a) (hu x)
  let j : 𝔸[F] →ₐ[F] GeomAdeles F := Algebra.TensorProduct.includeRight
  change H.affinePointEvaluation _
      (H.affinePointMap (CommAlgCat.ofHom ((evalAt F x).restrictScalars F)) u) a =
    H.affinePointEvaluation _ (H.affinePointMap (CommAlgCat.ofHom j) (g x)) a at h
  rw [affinePointEvaluation_map, affinePointEvaluation_map] at h
  exact h

theorem map (i : B ⟶ H) {g : X → WidePoints B} (hg : ContinuousFamily g) :
    ContinuousFamily (fun x => wideMap i (g x)) := by
  obtain ⟨u, hu⟩ := hg
  refine ⟨u ≫ i.hom.hom, fun x => ?_⟩
  dsimp only
  rw [← hu, Lie.affineMap_apply, Lie.affineMap_apply, wideMap, affinePointsTarget_apply,
    Category.assoc]

private theorem tensor_zero (t : K ⊗[F] T) (ht : ∀ x, evalAt F x t = 0) : t = 0 := by
  classical
  let b := Module.Basis.ofVectorSpace F K
  apply (TensorProduct.equivFinsuppOfBasisLeft b).injective
  rw [map_zero]
  ext i x
  have he (w : K ⊗[F] T) : TensorProduct.equivFinsuppOfBasisLeft b (evalAt F x w) i =
      ContinuousMap.evalAlgHom F (𝔸[F]) x (TensorProduct.equivFinsuppOfBasisLeft b w i) := by
    induction w using TensorProduct.inductionOn with
    | tmul k m => simp [evalAt, map_smul]
    | add w w' hw hw' => simp only [map_add, Finsupp.add_apply, hw, hw']
  have h := he t
  rw [ht, map_zero] at h
  exact h.symm

/-- Lift the entire family through a closed immersion when each individual
point already lies in its image. -/
theorem of_map [IsAffine B.X.left] [IsAffine H.X.left]
    (i : B ⟶ H) (hi : IsClosedSubgroup i) {g : X → WidePoints B}
    (hg : ContinuousFamily (fun x => wideMap i (g x))) : ContinuousFamily g := by
  have : IsClosedImmersion i.hom.hom.left := hi
  have := hi.mono_overHom
  obtain ⟨u, hu⟩ := hg
  have hm : u ∈ (B.affinePointsTarget i (CommAlgCat.of F (K ⊗[F] T))).range := by
    apply (mem_range_affinePointsTarget_iff i _ u).mpr
    intro a ha
    apply tensor_zero
    intro x
    have hx := (mem_range_affinePointsTarget_iff i (CommAlgCat.of F (GeomAdeles F))
      (Lie.affineMap H ((evalAt F x).restrictScalars F) u)).mp ⟨g x, (hu x).symm⟩ a ha
    change H.affinePointEvaluation _
      (H.affinePointMap (CommAlgCat.ofHom ((evalAt F x).restrictScalars F)) u) a = 0 at hx
    rw [affinePointEvaluation_map] at hx
    exact hx
  obtain ⟨v, rfl⟩ := hm
  refine ⟨v, fun x => (cancel_mono i.hom.hom).mp ?_⟩
  rw [Lie.affineMap_apply, Category.assoc]
  exact hu x

theorem act (a : AutomorphicAction B H) (w : WidePoints B)
    {g : X → WidePoints H} (hg : ContinuousFamily g) :
    ContinuousFamily (fun x => a.act w (g x)) := by
  obtain ⟨u, hu⟩ := hg
  obtain ⟨v, hv⟩ := const (X := X) w
  refine ⟨a.act v u, fun x => ?_⟩
  dsimp only at hv ⊢
  rw [← hu x, ← hv x]
  exact a.naturality _ _ _

theorem conj (e : overClosure B ≅ overClosure H) (w : WidePoints H)
    {g : X → WidePoints B} (hg : ContinuousFamily g) :
    ContinuousFamily (fun x => conjugate e w (g x)) := by
  obtain ⟨u, hu⟩ := hg
  obtain ⟨v, hv⟩ := const (X := X) w
  refine ⟨v * transport e _ u * v⁻¹, fun x => ?_⟩
  rw [map_mul, map_mul, map_inv, hv, ← transport_natural, hu]
  rfl

end ContinuousFamily

end Langlands.Stabilization.TwistedElliptic.GeometricTransport
