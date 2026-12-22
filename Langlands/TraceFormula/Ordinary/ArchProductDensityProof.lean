import Langlands.TraceFormula.Ordinary.ArchProductCompactApproximation
import Langlands.TraceFormula.Ordinary.ArchProductTruncation

/-! # Continuous dense inclusion of two-factor Hecke tests into the product Schwartz space -/

noncomputable section

open Function Set

set_option autoImplicit false

namespace Langlands.TraceFormula.Ordinary

universe u v w t

/-- The two-factor Hecke space includes continuously, injectively and densely into the
product Schwartz space of the two quotient realizations. -/
theorem archProductDensity : ArchProductDensityStatement.{u, v, w, t} := by
  intro A _ _ _ _ _ G _ _ _ R Z ζ hZ _ B _ _ _ _ _ Q _ _ _ π S d hπ hπo hπs hker
    C _ _ _ _ _ H _ _ _ T Y η hY _ D _ _ _ _ _ P _ _ _ ρ U k hρ hρo hρs hkerρ
  refine ⟨archHeckeProductInclusion R T d k ζ η hZ hπ hker hY hρ hkerρ,
    archHeckeProductInclusion_apply R T d k ζ η hZ hπ hker hY hρ hkerρ,
    archHeckeProductInclusion_injective R T d k ζ η hZ hπ hker hY hρ hkerρ, fun F => ?_⟩
  refine closure_minimal ?_ isClosed_closure
    (ArchProduct.mem_closure_supported R T d k hπ hπo hπs hker hρ hρo hρs hkerρ F)
  intro f hf
  exact mem_closure_range_archHeckeProductInclusion R T d k ζ η hZ hπ hker hY hρ hkerρ f hf

end Langlands.TraceFormula.Ordinary
