import Langlands.TraceFormula.WeilGeneralLinearCuspidalLocalTensorTraceStatement
import Langlands.Global.AdelicFunctoriality.CompletedTensorComparisonProof
import Langlands.Representation.Tensor.FiniteProperties
import Langlands.Representation.Smooth.Schur.Proof
import Langlands.Representation.CuspidalSupport.GroupTransport
import Mathlib.Topology.Algebra.Group.Units

/-! # Local topology and representation properties of the Weil tensor -/

noncomputable section

open scoped TensorProduct
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension
open NumberField Langlands Langlands.Global Langlands.Global.AdelicFunctoriality

namespace Langlands.TraceFormula

private def generalLinearPiEquiv {J : Type*} (B : J → Type*) [∀ j, CommRing (B j)]
    [∀ j, TopologicalSpace (B j)] (n : ℕ) :
    GeneralLinear n (∀ j, B j) ≃ₜ* ∀ j, GeneralLinear n (B j) :=
  (Units.mapContinuousMulEquiv
      { toMulEquiv := (Matrix.piRingEquiv (β := B) (n := Fin n)).toMulEquiv
        continuous_toFun := continuous_pi fun j => continuous_pi fun a =>
          continuous_pi fun b => (continuous_apply j).comp
            ((continuous_apply b).comp (continuous_apply a))
        continuous_invFun := continuous_pi fun a => continuous_pi fun b =>
          continuous_pi fun j => (continuous_apply b).comp
            ((continuous_apply a).comp (continuous_apply j)) }).trans
    ContinuousMulEquiv.piUnits

section Local

variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  (v : Langlands.Global.FinitePlace K)
  [TopologicalSpace (v.adicCompletion K ⊗[K] L)]
  [IsModuleTopology (v.adicCompletion K) (v.adicCompletion K ⊗[K] L)]

private def completedFiniteMatrixEquiv (n : ℕ) :
    Matrix (Fin n) (Fin n) (v.adicCompletion K ⊗[K] L) ≃ₜ*
      Matrix (Fin n) (Fin n) (∀ w : FinitePlacesAbove L v, w.1.adicCompletion L) := by
  let e := AlgEquiv.ofBijective (finiteTensorMap (L := L) v) ((completedTensorComparison K L).1 v)
  let : NontriviallyNormedField (v.adicCompletion K) :=
    Valued.toNontriviallyNormedField _ (WithZero (Multiplicative ℤ))
  let : ∀ w : FinitePlacesAbove L v, IsModuleTopology (v.adicCompletion K) (w.1.adicCompletion L) :=
    fun w => isModuleTopologyOfFiniteDimensional
  let : ContinuousAdd (v.adicCompletion K ⊗[K] L) :=
    IsModuleTopology.toContinuousAdd (v.adicCompletion K) (v.adicCompletion K ⊗[K] L)
  have he : Continuous e := IsModuleTopology.continuous_of_linearMap e.toLinearMap
  have hi : Continuous e.symm := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  exact { toMulEquiv := e.toRingEquiv.mapMatrix.toMulEquiv
          continuous_toFun := continuous_id.matrix_map he
          continuous_invFun := continuous_id.matrix_map hi }

/-- The canonical comparison from `GL_n(K_v ⊗_K L)` to the product over all `w | v`,
with the module topology on the tensor and the actual completion topologies on the factors. -/
def finiteTensorGLHomeomorph (n : ℕ) :
    GeneralLinear n (v.adicCompletion K ⊗[K] L) ≃ₜ*
      ∀ w : FinitePlacesAbove L v, GeneralLinear n (w.1.adicCompletion L) :=
  (Units.mapContinuousMulEquiv (completedFiniteMatrixEquiv (L := L) v n)).trans
    (generalLinearPiEquiv (fun w : FinitePlacesAbove L v => w.1.adicCompletion L) n)

/-- Each component of the homeomorphism is the action of the corresponding ring map. -/
theorem finiteTensorGLHomeomorph_apply (n : ℕ)
    (g : GeneralLinear n (v.adicCompletion K ⊗[K] L)) (w : FinitePlacesAbove L v) :
    finiteTensorGLHomeomorph v n g w = Matrix.GeneralLinearGroup.map
      ((Pi.evalRingHom (fun q : FinitePlacesAbove L v => q.1.adicCompletion L) w).comp
        (finiteTensorMap v).toRingHom) g := by
  apply Units.ext
  rfl

variable {V : FinitePlacesAbove L v → Type*} [∀ w, AddCommGroup (V w)] [∀ w, Module ℂ (V w)]

/-- The local tensor of admissible irreducible components is admissible and irreducible. -/
theorem weilLocalTensor_admissible_irreducible (n : ℕ)
    (ρ : ∀ w : FinitePlacesAbove L v, Representation ℂ (GeneralLinear n (w.1.adicCompletion L)) (V w))
    (hA : ∀ w, IsAdmissible (ρ w)) (hI : ∀ w, (ρ w).IsIrreducible) :
    let τ := tensorPullbackRepresentation n
      (fun w => (Pi.evalRingHom (fun q : FinitePlacesAbove L v => q.1.adicCompletion L) w).comp
        (finiteTensorMap v).toRingHom) ρ
    IsAdmissible τ ∧ τ.IsIrreducible := by
  classical
  let e := finiteTensorGLHomeomorph (L := L) v n
  let σ := FiniteTensor.external ρ
  have hEq : tensorPullbackRepresentation n
      (fun w => (Pi.evalRingHom (fun q : FinitePlacesAbove L v => q.1.adicCompletion L) w).comp
        (finiteTensorMap v).toRingHom) ρ = σ.comp e.toMonoidHom := by
    ext g : 1
    change PiTensorProduct.map (fun w => ρ w (Matrix.GeneralLinearGroup.map
      ((Pi.evalRingHom (fun q : FinitePlacesAbove L v => q.1.adicCompletion L) w).comp
        (finiteTensorMap v).toRingHom) g)) = PiTensorProduct.map (fun w => ρ w (e g w))
    simp only [e, finiteTensorGLHomeomorph_apply]
  dsimp only
  rw [hEq]
  let _ := hI
  have hσ : σ.IsIrreducible := FiniteTensor.isIrreducible_external ρ
    (fun w f => (admissibleSchur_scalarEndomorphism (ρ w) (hA w) (hI w) f).exists)
  exact ⟨isAdmissible_comp_continuousMulEquiv σ e (FiniteTensor.isAdmissible_external ρ hA),
    CuspidalSupport.isIrreducible_comp_of_surjective σ e.toMonoidHom e.surjective⟩

end Local

end Langlands.TraceFormula
