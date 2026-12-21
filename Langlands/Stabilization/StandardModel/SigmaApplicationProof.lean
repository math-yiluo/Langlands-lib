import Langlands.Stabilization.StandardModel.SigmaApplication

/-! # Comparison for each component of the barred centralizer -/

namespace Langlands.Stabilization.StandardModel

universe u v

/-- The single-component law of the constants supplied by `SigmaStatement`,
applied to the component of the barred matrix group indexed by each element of
the parameter component group. -/
theorem sigmaApplication : SigmaApplicationStatement.{u, v} := by
  intro h W _ P _ L ψ B y
  let x := ψ.barredEquiv B y
  have compare (D : WeylFibre B.group (B.component x)) (R)
      (hR : EllReps B.group (B.component x) R) :
      iWeight D = eWeight h.constants B.group R :=
    h.constants_spec.2.2.1 B.group B.reductive (Quotient.out x).val
      (Quotient.out x).property D R hR
  exact ⟨compare (B.weyl h.1 x) _ (B.ellReps_spec h.1 x),
    fun D => compare D _ (B.ellReps_spec h.1 x),
    fun R hR => (compare (B.weyl h.1 x) R hR).symm⟩

end Langlands.Stabilization.StandardModel
