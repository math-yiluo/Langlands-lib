import Langlands.Stabilization.TwistedElliptic.ProjectionQuotientChart
import Langlands.Stabilization.TwistedElliptic.ProjectionLieQuotient

/-! # Simultaneous product and quotient charts for two matrix maps -/

noncomputable section

open Topology Filter Metric CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open scoped Matrix.Norms.Operator

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

/-- A matrix-valued differential in `k` parameters. -/
abbrev ChartDerivative (K : Type*) [NontriviallyNormedField K] (k n : ℕ) :=
  (Fin k → K) →L[K] Matrix (Fin n) (Fin n) K

section Pair

variable {K B C : Type*} [NontriviallyNormedField K] [CompleteSpace K]
  [Group B] [TopologicalSpace B] [Group C] [TopologicalSpace C]
  {k r d n m : ℕ} {S : Subgroup B} {T : Subgroup C}
  {M : B → Matrix (Fin n) (Fin n) K} {N : C → Matrix (Fin m) (Fin m) K}
  {P : B → Matrix (Fin m) (Fin m) K} {q : S →* T} {g : (Fin k → K) → S}
  {D : ChartDerivative K k n}
  {c : Chart S M r} {b : Chart S P r}

/-- A product chart on the source, a chart for the pulled-back matrix map
in the very same coordinates, and the resulting target chart. -/
structure ProjectionChartPair (c : Chart S M r) (b : Chart S P r) (N : C → Matrix (Fin m) (Fin m) K)
    (q : S →* T) (g : (Fin k → K) → S) (D : (Fin k → K) →L[K] Matrix (Fin n) (Fin n) K)
    (d : ℕ) where
  lift : (Fin d → K) → S
  coord : (Fin (k + d) → K) ≃ₗ[K] (Fin r → K)
  total : Chart S M (k + d)
  pulled : Chart S P (k + d)
  image : Chart T N d
  total_eq : ∀ v, total.param v = g (splitParameters K k d v).1 * lift (splitParameters K k d v).2
  same : pulled.param = total.param
  image_eq : ∀ v, image.param v = q (lift v)
  total_deriv : ∀ v, total.differential v = c.differential (coord v)
  pulled_deriv : ∀ v, pulled.differential v = b.differential (coord v)
  kernel_deriv : ∀ w, total.differential ((splitParameters K k d).symm (w, 0)) = D w
  pulled_zero : ∀ i : Fin k, pulled.tangent (finSumFinEquiv (Sum.inl i)) = 0
  transverse : ∀ j : Fin d, pulled.tangent (finSumFinEquiv (Sum.inr j)) = image.tangent j

namespace ProjectionChartPair

variable (a : ProjectionChartPair c b N q g D d)

include a in
theorem dim : k + d = r := by simpa using a.coord.finrank_eq

theorem kernel_tangent (i : Fin k) :
    a.total.tangent (finSumFinEquiv (Sum.inl i)) = D (Pi.single i 1) := by
  rw [← a.total.differential_single, ← a.kernel_deriv,
    ← splitParameters_inl (d := d), LinearEquiv.symm_apply_apply]

variable [IsTopologicalGroup B]

/-- Simultaneously adapt the faithful matrix chart and the matrix chart
coming from the quotient, then project the latter. -/
theorem exists_pair (h : KernelParameters q g) (ht : ContinuousAt g 0)
    (hd : HasStrictFDerivAt (fun v => M (g v).val) D 0) (hi : Function.Injective D)
    (hc : c.gram.det ≠ 0) (h1 : M 1 = 1) (hm : ∀ x y, M (x * y) = M x * M y)
    (hb : b.param = c.param) (hn : ∀ x : S, P x.val = N (q x).val) :
    ∃ d, Nonempty (ProjectionChartPair c b N q g D d) := by
  obtain ⟨d, ⟨z⟩⟩ := c.exists_adaptation hc h1 hm h.origin ht hd hi
  obtain ⟨t, ht₁, ht₂⟩ := z.exists_chart c rfl
  obtain ⟨p, hp₁, hp₂⟩ := z.exists_chart b hb
  obtain ⟨a, ha, _, hz, hx⟩ := p.exists_quotient h z.lift_zero
    (fun v => congrFun hp₁ v) hn
  refine ⟨d, ⟨z.lift, z.coord.toLinearEquiv, t, p, a, fun v => congrFun ht₁ v,
    hp₁.trans ht₁.symm, fun v => congrFun ha v, ht₂, hp₂, ?_, hz, hx⟩⟩
  let L := (splitParameters K k d).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl K (Fin k → K) (Fin d → K))
  have hder := t.differential_strict
  rw [← map_zero L] at hder
  have he : HasStrictFDerivAt (fun v => M (g v).val) (t.differential.comp L) 0 := by
    apply (hder.comp 0 L.hasStrictFDerivAt).congr_of_eventuallyEq
    refine Eventually.of_forall fun w => ?_
    change M (t.param ((splitParameters K k d).symm (w, 0))).val = _
    rw [ht₁, Chart.Adaptation.param, LinearEquiv.apply_symm_apply, z.lift_zero, mul_one]
  exact fun w => DFunLike.congr_fun (he.hasFDerivAt.unique hd.hasFDerivAt) w

end ProjectionChartPair
end Pair

section Algebraic

open GroupScheme Global.LocalModularCharacter

universe u v

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {K : Type u} [NontriviallyNormedField K] [CompleteSpace K]
  {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  {B C : Type v} [Group B] [TopologicalSpace B] [Group C] [TopologicalSpace C]
  {k r d n m : ℕ} {S : Subgroup B} {T : Subgroup C}
  {M : B → Matrix (Fin n) (Fin n) K} {N : C → Matrix (Fin m) (Fin m) K}
  {P : B → Matrix (Fin m) (Fin m) K} {q : S →* T} {g : (Fin k → K) → S}
  {D : ChartDerivative K k n}
  {ρ : MatrixRepresentation G (Fin n)} {τ : MatrixRepresentation G (Fin m)}

attribute [local instance] identityChartTopology identityChartTopologicalRing
  identityChartPointsTopology identityChartPointsTopologicalGroup

variable {f : Lie.AffinePoints G K ≃ₜ* S}

local instance (priority := high) pairAdditiveKernel {R : Type u} [CommRing R] [Algebra K R] :
    AddCommMonoid (Additive (lieKernel G R)) :=
  (@Additive.addCommGroup _ (lieKernelCommGroup G)).toAddCommMonoid

variable (c : RegularParameters G K r) (hm : Realizes f M ρ) (hp : Realizes f P τ)
  (a : ProjectionChartPair (c.chartOf ρ f M hm.2.2) (c.chartOf τ f P hp.2.2) N q g D d)

/-- The kernel part of the changed parametrization has the prescribed
matrix differential on every vector. -/
theorem RegularParameters.pair_kernel (v : Fin k → K) :
    ρ.kernelDifferential K (c.tangent (a.coord ((splitParameters K k d).symm (v, 0)))) = D v := by
  rw [← c.chartOf_differential hm, ← a.total_deriv, a.kernel_deriv]

/-- The transverse tangent matrices of the quotient use the very same
change of parameters as the total matrices. -/
theorem RegularParameters.pair_image (j : Fin d) :
    a.image.tangent j = τ.kernelDifferential K
      (c.tangent (a.coord (Pi.single (finSumFinEquiv (Sum.inr j)) 1))) := by
  rw [← a.transverse, ← a.pulled.differential_single, a.pulled_deriv, c.chartOf_differential hp]

variable [LocallyOfFiniteType G.X.hom] (E : Type u) [CommRing E] [Algebra K E]

theorem RegularParameters.pair_frame :
    let b := Lie.kernelBaseChangeBasis G E (c.frame a.coord)
    InFrame b (ρ.kernelDifferential E) a.total.tangent ∧
      InFrame b (τ.kernelDifferential E) a.pulled.tangent :=
  ⟨c.inFrame a.coord E hm a.total a.total_deriv, c.inFrame a.coord E hp a.pulled a.pulled_deriv⟩

end Algebraic
end Langlands.Stabilization.TwistedElliptic.TraceDensity
