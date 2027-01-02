import Langlands.Stabilization.StandardModel.WhittakerExtension
import Langlands.Global.AdelicGLTransport
import Langlands.Global.AdelicGroupPointTopology
import Langlands.Global.AdelicFunctoriality.Trace

/-! # Field automorphisms and the global Whittaker datum -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4000
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.RankinSelbergGlobal
  Langlands.Global.RankinSelbergGlobal.Unfolding Langlands.Global.AdelicFunctoriality

namespace Langlands.Stabilization.StandardModel
universe u
open WhittakerTwist WhittakerExtension
namespace WhittakerGalois

/-- Entrywise field automorphism on adelic points. -/
def action {F : Type u} [Field F] [NumberField F] (n : ℕ) (s : F ≃+* F) :
    Points F n ≃ₜ* Points F n :=
  ((GeneralLinearGroupPoints.adelicHomeomorph F n).trans
    (AdelicGLTransport.adelicEquiv n s)).trans (GeneralLinearGroupPoints.adelicHomeomorph F n).symm

end WhittakerGalois
open WhittakerGalois

def WhittakerGaloisStatement : Prop :=
  ∀ {K F : Type u} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
    (s : F ≃ₐ[K] F), (∀ a : Adeles F,
      adeleTrace (K := K) (adeleEquiv s.toRingEquiv a) = adeleTrace a) ∧
    ∀ (r : ℕ) (ψ : AddChar (Adeles K) ℂ), (∀ x : K, ψ (algebraMap K (Adeles K) x) = 1) →
      let χ := ψ.compAddMonoidHom (adeleTrace (L := F))
      let σ := action (r+1) s.toRingEquiv
      (∀ x : F, χ (algebraMap F (Adeles F) x) = 1) ∧ Compatible χ σ.toMulEquiv ∧
      ∀ f, Rational F r f → ∀ g, whittaker F r χ (f ∘ σ) g = whittaker F r χ f (σ g)

end Langlands.Stabilization.StandardModel
