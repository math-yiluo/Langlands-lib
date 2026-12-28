import Langlands.Stabilization.StandardModel.CompatibleLogarithms
import Langlands.Stabilization.StandardModel.LaurentCoordinates

/-! # Coordinates for powers with torsion-free eigenvalue group -/

noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.CyclicCoordinates

open LaurentImage TorusLattice

structure Chart (Γ : Subgroup ℂˣ) where
  d : ℕ
  point : Points d
  inj : Function.Injective (fun a => torusCharacter a point)
  realizes : ∀ a : Γ, ∃ b : Lattice d, torusCharacter b point = a.val.val

variable {Γ : Subgroup ℂˣ}

theorem chart (hfg : Γ.FG) (ht : ∀ a ∈ Γ, IsOfFinOrder a → a = 1) :
    Nonempty (Chart Γ) := by
  obtain ⟨d,⟨b⟩⟩ := ExponentialPolynomials.integral_basis hfg ht
  let u : Lattice d →+ Additive ℂˣ :=
    { toFun a := Additive.ofMul (b.symm a).toMul.val
      map_zero' := by rw [map_zero]; rfl
      map_add' := fun a c => by rw [map_add]; rfl }
  obtain ⟨z,hz⟩ := evaluate_surjective u
  have he (a) : torusCharacter a z = (b.symm a).toMul.val.val := by
    rw [← evaluate_val,hz]
    rfl
  refine ⟨⟨d,z,?_,?_⟩⟩
  · intro a c h
    change torusCharacter a z = torusCharacter c z at h
    rw [he,he] at h
    exact b.symm.injective (Additive.toMul.injective (Subtype.ext (Units.ext h)))
  · intro a
    exact ⟨b (Additive.ofMul a),by rw [he,b.symm_apply_apply]; rfl⟩

end Langlands.Stabilization.StandardModel.CyclicCoordinates
