import Langlands.Stabilization.TwistedElliptic.TransporterClassConcrete
import Langlands.Stabilization.TwistedElliptic.SpecialInfiniteEndpoint

/-! # Restricting the transporter equations to the infinite places -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing TensorProduct

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic

universe u

variable {F : Type u} [Field F] [NumberField F]
  {C H : GroupScheme (Spec (CommRingCat.of F))}

namespace TransporterConcrete

/-- Specialization of a lifted conjugation is determined by the specialized inputs. -/
theorem lifted_congr {π : C ⟶ H} {Z : SubgroupFunctor H} (hZ : KernelCentral π Z)
    {h h' : WidePoints H} {a b a' b' : WidePoints C}
    (h₁ : LiftedConjugation π Z h a b) (h₂ : LiftedConjugation π Z h' a' b')
    {W : Over (Spec (CommRingCat.of F))} (g : W ⟶ base F)
    (hh : g ≫ h = g ≫ h') (ha : g ≫ a = g ≫ a') : g ≫ b = g ≫ b' := by
  obtain ⟨c, k, hk⟩ := (lifted_iff π Z).1 h₁
  obtain ⟨d, l, hl⟩ := (lifted_iff π Z).1 h₂
  let e := c.inter d
  let r := e.pullFst g
  let p := e.pullSnd g
  have er : r ≫ e.p = p ≫ g := e.pull_condition g
  obtain ⟨h₃, h₄⟩ := witness_pull hk (r ≫ c.pullFst d.p) (p ≫ g)
    ((Category.assoc r (c.pullFst d.p) c.p).trans
      ((congrArg (r ≫ ·) (c.inter_fst d)).trans er))
  obtain ⟨h₅, h₆⟩ := witness_pull hl (r ≫ c.pullSnd d.p) (p ≫ g)
    ((Category.assoc r (c.pullSnd d.p) d.p).trans
      ((congrArg (r ≫ ·) (c.inter_snd d)).trans er))
  have hh' : (p ≫ g) ≫ h = (p ≫ g) ≫ h' := by rw [Category.assoc, hh, Category.assoc]
  have ha' : (p ≫ g) ≫ a = (p ≫ g) ≫ a' := by rw [Category.assoc, ha, Category.assoc]
  rw [hh'] at h₃
  rw [ha'] at h₄
  have eq := h₄.trans ((lift_conj hZ h₃ h₅ _).trans h₆.symm)
  have hp : p ≫ (g ≫ b) = p ≫ (g ≫ b') := by simpa only [Category.assoc] using eq
  have : Flat p.left := e.pullSnd_flat g
  have : Surjective p.left := e.pullSnd_surjective g
  have := Flat.epi_of_flat_of_surjective p.left
  apply Over.OverMorphism.ext
  rw [← cancel_epi p.left]
  simpa only [Over.comp_left] using congrArg CommaMorphism.left hp

theorem lifted_atInfinity {π : C ⟶ H} {Z : SubgroupFunctor H} (hZ : KernelCentral π Z)
    {h h' : WidePoints H} {a b a' b' : WidePoints C}
    (h₁ : LiftedConjugation π Z h a b) (h₂ : LiftedConjugation π Z h' a' b')
    (v : NumberField.InfinitePlace F) (hh : atInfinity H v h = atInfinity H v h')
    (ha : atInfinity C v a = atInfinity C v a') : atInfinity C v b = atInfinity C v b' := by
  simp only [atInfinity, Lie.affineMap_apply] at hh ha ⊢
  exact lifted_congr hZ h₁ h₂ _ hh ha

end TransporterConcrete

/-- Galois translation preserves agreement at the infinite places. -/
theorem Adelic.atInfinity_action_congr (σ : Gal F) (v : NumberField.InfinitePlace F)
    {x y : WidePoints H} (h : atInfinity H v x = atInfinity H v y) :
    atInfinity H v (action H σ x) = atInfinity H v (action H σ y) := by
  let f := (infiniteProjection v).restrictScalars F
  let s : AlgebraicClosure F ⊗[F] v.Completion →ₐ[F] AlgebraicClosure F ⊗[F] v.Completion :=
    Algebra.TensorProduct.map σ.toAlgHom (AlgHom.id F v.Completion)
  have he : f.comp (sigma σ) = s.comp f := Algebra.TensorProduct.ext' fun _ _ => rfl
  change Lie.affineMap H f (Lie.affineMap H (sigma σ) x) =
    Lie.affineMap H f (Lie.affineMap H (sigma σ) y)
  rw [← Lie.affineMap_comp, ← Lie.affineMap_comp, he, Lie.affineMap_comp, Lie.affineMap_comp]
  exact congrArg (Lie.affineMap H s) h

end Langlands.Stabilization.TwistedElliptic
