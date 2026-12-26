import Langlands.Stabilization.TwistedElliptic.InnerComparison

/-! # Constructing the canonical comparison from induced transports -/

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic

universe u

/-- Package one induced transport as a topological isomorphism. -/
private theorem exists_equiv {F : Type u} [Field F] [NumberField F] {X Y : ThreeTori F}
    (f : X.classes.H0 →* Y.classes.H0) (hb : Function.Bijective f)
    (hc : Continuous f) (ho : IsOpenMap f) :
    ∃ C : X.classes.H0 ≃ₜ* Y.classes.H0, ∀ z, C z = f z :=
  ⟨⟨MulEquiv.ofBijective f hb, hc,
    (Equiv.toHomeomorphOfContinuousOpen (Equiv.ofBijective f hb) hc ho).continuous_symm⟩,
   fun _ => rfl⟩

/-- Compare every induced map with the one chosen to construct the isomorphism. -/
theorem innerCanonicalReduction : InnerCanonicalReductionStatement.{u} := by
  intro hAl hCor hInd hHom hBij hCont F _ _ G I _ _ hG i L q M e he T R
  obtain ⟨A⟩ := hAl hG M e he T R
  obtain ⟨B⟩ := hCor hG M e he T R A
  obtain ⟨φ, hφ⟩ := hInd T R _ A B
  obtain ⟨hc, ho⟩ := hCont hG M e he T R A B φ hφ
  obtain ⟨C, hC⟩ := exists_equiv (X := T.tori) (Y := R.tori) φ.onH0
    (hBij T R _ A B φ hφ) hc ho
  refine ⟨C, ⟨A⟩, fun A' => ⟨hCor hG M e he T R A', fun B' =>
    ⟨hInd T R _ A' B', fun φ' hφ' z => ?_⟩⟩⟩
  obtain ⟨h⟩ := hHom hG M e he T R A A' B B' φ φ' hφ hφ'
  exact (DFunLike.congr_fun h.onH0_eq z).symm.trans (hC z).symm

end Langlands.Stabilization.TwistedElliptic
