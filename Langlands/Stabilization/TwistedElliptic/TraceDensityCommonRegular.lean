import Langlands.Stabilization.TwistedElliptic.TraceDensityRegularBasis
import Langlands.Stabilization.TwistedElliptic.TraceDensityNondegenerate
import Langlands.Stabilization.TwistedElliptic.TraceDensityCommon

/-! # Simultaneous charts from algebraic group identifications -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

open GroupScheme Global.LocalModularCharacter

universe u v

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

attribute [local instance] identityChartTopology identityChartTopologicalRing
  identityChartPointsTopology identityChartPointsTopologicalGroup

variable {K : Type u} [NontriviallyNormedField K]
  {G H : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {E : Type u} [CommRing E] [Algebra K E]
  {B C : Type v} [Group B] [TopologicalSpace B] [Group C] [TopologicalSpace C]
  {S : Subgroup B} {T : Subgroup C} {n d : ℕ}
  {M : B → Matrix (Fin n) (Fin n) K} {N : C → Matrix (Fin n) (Fin n) K}
  {ρ : MatrixRepresentation G (Fin n)} {τ : MatrixRepresentation H (Fin n)}

local instance (priority := high) additiveKernel {R : Type u} [CommRing R] [Algebra K R] :
    AddCommMonoid (Additive (lieKernel G R)) :=
  (@Additive.addCommGroup _ (lieKernelCommGroup G)).toAddCommMonoid

variable [IsAffine G.X.left] [IsAffine H.X.left]
  {f : Lie.AffinePoints G K ≃ₜ* S} {g : Lie.AffinePoints H K ≃ₜ* T}

/-- An ambient multiplicative matrix map induces the specified representation
under the identification of its subgroup with a group of local points. -/
def Realizes (f : Lie.AffinePoints G K ≃ₜ* S) (M : B → Matrix (Fin n) (Fin n) K)
    (ρ : MatrixRepresentation G (Fin n)) : Prop :=
  M 1 = 1 ∧ (∀ x y, M (x * y) = M x * M y) ∧
    ∀ x, M (f x).val = (ρ.affineMatrix (CommAlgCat.of K K) x).val

theorem Realizes.gram_ne_zero (hf : Realizes f M ρ) (c : RegularParameters G K d)
    (hρ : (tangentTrace ρ K).Nondegenerate) :
    (c.chartOf ρ f M hf.2.2).gram.det ≠ 0 := by
  rw [← Chart.gramOf_tangent]
  have he : (c.chartOf ρ f M hf.2.2).tangent = fun i => ρ.kernelDifferential K (c.basis i) := by
    funext i
    rw [RegularParameters.chartOf_tangent, RegularParameters.basis_apply]
  rw [he]
  exact (tangentTrace_det_iff ρ K c.basis).mp hρ

variable [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]

omit [IsAffine G.X.left] [IsAffine H.X.left] in
theorem RegularParameters.comparison_det_unit (c : RegularParameters G K d)
    (a : RegularParameters H K d)
    (e : Additive (lieKernel G E) ≃ₗ[E] Additive (lieKernel H E)) :
    IsUnit (c.comparison a e).det := by
  let b := Lie.kernelBaseChangeBasis H E a.basis
  let z := (Lie.kernelBaseChangeBasis G E c.basis).map e
  let := Module.Basis.invertibleToMatrix b z
  exact (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_of_invertible (b.toMatrix z))

variable [Nontrivial E]

theorem Realizes.common (hf : Realizes f M ρ) (hg : Realizes g N τ)
    (c : RegularParameters G K d) (a : RegularParameters H K d)
    (e : Additive (lieKernel G E) ≃ₗ[E] Additive (lieKernel H E))
    (hτ : (tangentTrace τ K).Nondegenerate)
    (A : (Matrix (Fin n) (Fin n) E)ˣ)
    (he : ∀ x, A.val * ρ.kernelDifferential E x * (A⁻¹).val = τ.kernelDifferential E (e x)) :
    HasCommonCharts (fun v => f (c.param v)) (fun v => g (a.param v)) (c.comparison a e) M N := by
  have h := c.relatedBy_chartOf a ρ τ f g M N e hf.2.2 hg.2.2 A he
  have ha := hg.gram_ne_zero a hτ
  refine ⟨hf.1, hf.2.1, hg.1, hg.2.1, _, _, rfl, rfl, ?_, ha, h⟩
  have hu : IsUnit (algebraMap K E (a.chartOf τ g N hg.2.2).gram.det) :=
    (isUnit_iff_ne_zero.mpr ha).map (algebraMap K E)
  have hd := ((c.comparison_det_unit a e).pow 2).mul hu
  rw [← Chart.gramOf_tangent, ← h.det] at hd
  intro hz
  exact hd.ne_zero (by rw [Chart.gramOf_tangent, hz, map_zero])

theorem exists_common_regular [CompleteSpace K]
    (hG : Smooth G.X.hom) (hH : Smooth H.X.hom)
    (f : Lie.AffinePoints G K ≃ₜ* S) (g : Lie.AffinePoints H K ≃ₜ* T)
    (e : Additive (lieKernel G E) ≃ₗ[E] Additive (lieKernel H E)) :
    ∃ (d : ℕ) (p : (Fin d → K) → S) (q : (Fin d → K) → T) (Q : Matrix (Fin d) (Fin d) E),
      ∀ {n : ℕ} {M : B → Matrix (Fin n) (Fin n) K} {N : C → Matrix (Fin n) (Fin n) K}
        {ρ : MatrixRepresentation G (Fin n)} {τ : MatrixRepresentation H (Fin n)},
        Realizes f M ρ → Realizes g N τ → (tangentTrace τ K).Nondegenerate →
        ∀ A : (Matrix (Fin n) (Fin n) E)ˣ,
        (∀ x, A.val * ρ.kernelDifferential E x * (A⁻¹).val = τ.kernelDifferential E (e x)) →
        HasCommonCharts p q Q M N := by
  obtain ⟨d, ⟨c⟩⟩ := exists_regularParameters G K hG
  obtain ⟨m, ⟨a⟩⟩ := exists_regularParameters H K hH
  obtain rfl := c.dim_eq a e
  refine ⟨d, fun v => f (c.param v), fun v => g (a.param v), c.comparison a e, ?_⟩
  intro n M N ρ τ hf hg hτ A he
  exact hf.common hg c a e hτ A he

end Langlands.Stabilization.TwistedElliptic.TraceDensity
