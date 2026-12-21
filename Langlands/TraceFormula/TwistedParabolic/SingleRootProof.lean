import Langlands.TraceFormula.TwistedParabolic.SingleRoot
import Langlands.TraceFormula.TwistedParabolic.BasedProof
import Langlands.TraceFormula.TwistedParabolic.CutoffProof

/-! # Twisted standard parabolics for a single simple root -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.TwistedParabolic

open GroupScheme

/-- A generic cocharacter with a singleton simple system gives the full table for every
based action. In particular, the action on the rest of the torus need not be trivial. -/
theorem singleRootTable_of_simpleRelativeRoots_eq_singleton
    {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] (hG : IsConnectedReductive G)
    (hi : IsMaximalSplitTorus i) {ν : cocharacterLattice T} (hν : IsGenericCocharacter i ν)
    {α : characterLattice T} (hΔ : simpleRelativeRoots i ν = {α}) :
    SingleRootTable hG hi ν α := by
  have hP := (standardParabolicEndpoints F G hG T i hi ν hν).2.2.1
  rw [hΔ] at hP
  have hfix : FixesPair i ν (Iso.refl G) := by
    simp [FixesPair, Preserves, SubgroupFunctor.comap_id]
  refine ⟨hΔ, hP, hfix, (based F G hG T i hi ν hν _ hfix).1, fun θ b => ?_⟩
  have : Subsingleton (simpleRelativeRoots i ν) := by
    rw [hΔ]
    infer_instance
  have hp : b.perm = 1 := Equiv.ext fun _ => Subsingleton.elim _ _
  refine ⟨hp, ?_⟩
  rw [hp]
  let σ : Equiv.Perm (simpleRelativeRoots i ν) := 1
  have : Nonempty (Orbit σ) := ⟨orbit σ ⟨α, by simp [hΔ]⟩⟩
  have h₀ : roots σ ∅ = ∅ := by
    ext
    simp [roots]
  have h₁ : roots σ Set.univ = simpleRelativeRoots i ν := by
    ext
    simp [roots]
  have e₀ : exponent σ ∅ = 1 := by simp [exponent]
  have e₁ : exponent σ Set.univ = 0 := by simp [exponent]
  refine ⟨Nat.card_unique, fun I => (Set.eq_empty_or_nonempty I).imp_right Set.Nonempty.eq_univ,
    h₀, h₁.trans hΔ, e₀, e₁, by rw [e₀, pow_one], by rw [e₁, pow_zero], fun D v => ?_⟩
  rw [tauHat_one, tauHat_one, h₀, h₁]
  refine ⟨?_, rfl, ?_⟩
  · rw [ArthurRelative.tauHat_eq hG hi D _ Set.Subset.rfl]
    simp [hΔ]
  · rw [ArthurRelative.tauHat_eq hG hi D _ Set.Subset.rfl]
    simp

end Langlands.TraceFormula.TwistedParabolic
