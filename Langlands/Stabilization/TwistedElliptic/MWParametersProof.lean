import Langlands.Stabilization.TwistedElliptic.MWLocal
import Langlands.Stabilization.TwistedElliptic.MWPositive

/-! # Mœglin–Waldspurger VII.1.1, construction and conjugacy of parameters -/

namespace Langlands.Stabilization.TwistedElliptic
universe u

theorem mwParameters : MWParametersStatement.{u} := by
  intro F _ _ L
  refine ⟨MW.Splitting.frame L, ?_⟩
  intro A
  have H := MW.Local.geometry A
  refine ⟨fun _ _ _ hq hr => H.local_eq hq hr, ?_⟩
  intro G θ D
  exact ⟨MW.Raw.unique_positive H, MW.Raw.criteria H⟩

end Langlands.Stabilization.TwistedElliptic
