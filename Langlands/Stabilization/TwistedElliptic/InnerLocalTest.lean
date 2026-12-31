import Langlands.Stabilization.TwistedElliptic.InnerCoefficientTransport
import Langlands.Stabilization.TwistedElliptic.InnerLocalEvaluation
import Langlands.Global.LocalModularCharacter.HaarScaleNorm

/-! # A single geometric test for the local stabilizer -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic GeometricTransport

universe u

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {F : Type u} [Field F] [NumberField F] (p : Place F)

local notation "K" => AlgebraicClosure F
local notation "V" => placeCompletion F p

variable (E : Type u) [Field E] [Algebra F E] [Algebra (AlgebraicClosure F) E] [IsScalarTower F (AlgebraicClosure F) E]
  [Algebra (placeCompletion F p) E] [IsScalarTower F (placeCompletion F p) E]

namespace GeometricTransport

/-- Evaluation of the tensor product of global geometric coefficients
and a completion in a common extension. -/
def localEvaluation : K ⊗[F] V →ₐ[K] E :=
  Algebra.TensorProduct.lift (Algebra.ofId K E) (IsScalarTower.toAlgHom F V E)
    (fun _ _ => Commute.all _ _)

/-- Evaluation of the geometric adeles through a single place. -/
def localTest : GeomAdeles F →ₐ[K] E := (localEvaluation p E).comp (specialize p)

theorem localTest_tmul (a : K) (b : NumberField.AdeleRing (𝓞 F) F) :
    localTest p E (a ⊗ₜ[F] b) = algebraMap K E a * algebraMap V E (adeleProjection F p b) := by
  rw [localTest, AlgHom.comp_apply, specialize, Algebra.TensorProduct.map_tmul,
    localEvaluation, Algebra.TensorProduct.lift_tmul]
  rfl

theorem localTest_galois (τ : E ≃ₐ[V] E) :
    (τ.restrictScalars F).toAlgHom.comp ((localTest p E).restrictScalars F) =
      ((localTest p E).restrictScalars F).comp (sigma ((τ.restrictScalars F).restrictNormal K)) := by
  apply AlgHom.ext
  intro x
  induction x using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, map_add, hx, hy]
  | tmul a b =>
    change τ (localTest p E (a ⊗ₜ[F] b)) =
      localTest p E (((τ.restrictScalars F).restrictNormal K) a ⊗ₜ[F] b)
    rw [localTest_tmul, localTest_tmul, map_mul, τ.commutes, AlgEquiv.restrictNormal_commutes]
    rfl

end GeometricTransport

namespace Enlargement.Inner

variable {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R} {D : TwistedInnerForm θ L} (Y : P.Inner D)

/-- The geometric subgroup in the inner ambient group over the test field. -/
def testStabilizer (x : WidePoints P.H) : Subgroup (Lie.AffinePoints Y.B E) :=
  (P.I.affinePointsTarget P.i (CommAlgCat.of F E)).range.comap
    (Y.transportAt x (localTest p E)).toMonoidHom

theorem mem_testStabilizer (x : WidePoints P.H) (g : Lie.AffinePoints Y.B E) :
    g ∈ Y.testStabilizer p E x ↔ Y.transportAt x (localTest p E) g ∈
      (P.I.affinePointsTarget P.i (CommAlgCat.of F E)).range := Iff.rfl

/-- The test subgroup is stable under automorphisms over the completion. -/
theorem testStabilizer_galois {x : WidePoints P.H} (hx : P.Admissible D x)
    (τ : E ≃ₐ[V] E) {g : Lie.AffinePoints Y.B E} (hg : g ∈ Y.testStabilizer p E x) :
    Lie.affineMap Y.B (τ.restrictScalars F).toAlgHom g ∈ Y.testStabilizer p E x := by
  rw [mem_testStabilizer] at hg ⊢
  apply (Y.transportAt_map_mem_iff hx ((τ.restrictScalars F).restrictNormal K)
    (localTest p E) (localTest p E) _ (localTest_galois p E τ) g).mp
  obtain ⟨y, hy⟩ := hg
  rw [← hy]
  refine ⟨Lie.affineMap P.I (τ.restrictScalars F).toAlgHom y, ?_⟩
  simp only [affinePointsTarget_apply, Lie.affineMap_apply, Category.assoc]

/-- A single embedding into the test field detects the original tensor
condition for local points, by admissibility. -/
theorem mem_localStabilizer_iff_test {x : WidePoints P.H} (hx : P.Admissible D x)
    (g : PlaceGroupPoints F Y.B p) :
    g ∈ Y.localStabilizer x p ↔
      Lie.affineMap Y.B (IsScalarTower.toAlgHom F V E) g ∈ Y.testStabilizer p E x := by
  let := (placeCompletion.isField F p).toField
  have := P.reductive.isAffineHom
  have := P.connected.isAffineHom
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  have : IsAffine P.I.X.left := isAffine_of_isAffineHom P.I.X.hom
  let w := Lie.affineMap Y.B (Algebra.TensorProduct.includeRight : V →ₐ[F] K ⊗[F] V) g
  let φ := (localEvaluation p E).restrictScalars F
  change Y.transportAt x (specialize p) w ∈
    (P.I.affinePointsTarget P.i (CommAlgCat.of F (K ⊗[F] V))).range ↔ _
  rw [mem_range_iff_conjugateEvaluation φ P.i P.closedI, mem_testStabilizer]
  have key (σ : Gal F) :
      Lie.affineMap P.H (conjugateEvaluation φ σ) (Y.transportAt x (specialize p) w) ∈
        (P.I.affinePointsTarget P.i (CommAlgCat.of F E)).range ↔
      Y.transportAt x (localTest p E) (Lie.affineMap Y.B (IsScalarTower.toAlgHom F V E) g) ∈
        (P.I.affinePointsTarget P.i (CommAlgCat.of F E)).range := by
    have hu : (conjugateEvaluation φ σ).comp ((specialize p).restrictScalars F) =
        ((localTest p E).restrictScalars F).comp (sigma σ) := by
      have hh := TensorGaloisPoint.tensorMap_coefficientConjugate F K (adeleProjection F p) σ
      exact congrArg (fun f => φ.comp f) hh.symm
    have he : Lie.affineMap Y.B (conjugateEvaluation φ σ) w =
        Lie.affineMap Y.B (IsScalarTower.toAlgHom F V E) g := by
      have hh : (conjugateEvaluation φ σ).comp Algebra.TensorProduct.includeRight =
          IsScalarTower.toAlgHom F V E := by
        apply AlgHom.ext
        intro z
        change φ ((σ 1) ⊗ₜ[F] z) = _
        rw [map_one]
        exact DFunLike.congr_fun (Algebra.TensorProduct.lift_comp_includeRight
          (Algebra.ofId K E) (IsScalarTower.toAlgHom F V E) (fun _ _ => Commute.all _ _)) z
      unfold w
      rw [← Lie.affineMap_comp, hh]
    rw [Y.transportAt_map_mem_iff hx σ (specialize p) (localTest p E) _ hu, he]
  exact ⟨fun h => (key 1).mp (h 1), fun h σ => (key σ).mpr h⟩

end Enlargement.Inner

end Langlands.Stabilization.TwistedElliptic
