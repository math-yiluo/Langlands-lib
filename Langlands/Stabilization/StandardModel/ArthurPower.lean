import Langlands.Stabilization.StandardModel.AdjointSign
import Langlands.Endoscopy.Parameter.BlockRealization
import Langlands.Endoscopy.Parameter.ArthurBlocksProof
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Polynomial.Roots

/-! # The irreducible symmetric powers of the Arthur plane -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Parameter GlobalGL

namespace ArthurPower

abbrev Space (m : ℕ) := Fin (m + 1) → ℂ

/-- Coefficients of a pure power in increasing monomial order. -/
def power (m : ℕ) (p q : ℂ) : Space m :=
  fun i => (m.choose i.val : ℂ) * p ^ (m - i.val) * q ^ i.val

abbrev rep (m : ℕ) := arthurHom m.succPNat

/-- Pure powers span, transform by matrix multiplication on the generating
plane and belong to a simple representation of the indicated central sign. -/
def Properties (m : ℕ) : Prop :=
  Submodule.span ℂ (Set.range (fun t : ℂ => power m 1 t)) = ⊤ ∧
  (∀ (b : SL₂) (p q : ℂ), (rep m b).val.mulVec (power m p q) =
    power m (b.val 0 0 * p + b.val 0 1 * q) (b.val 1 0 * p + b.val 1 1 * q)) ∧
  SimpleFactor (rep m) ∧
  (rep m (-1)).val = (-1 : ℂ) ^ m • (1 : Matrix (Fin (m+1)) (Fin (m+1)) ℂ)

end ArthurPower

def ArthurPowerStatement : Prop := ∀ m : ℕ, ArthurPower.Properties m

end Langlands.Stabilization.StandardModel
