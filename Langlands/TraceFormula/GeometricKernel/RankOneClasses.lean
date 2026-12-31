import Langlands.TraceFormula.GeometricKernel.RankOneOrbital
import Langlands.TraceFormula.GeometricKernel.FlagShift

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  TwistedParabolic TwistedParabolic.OrbitCones GeometricKernel GeometricKernel.Adelic
  RestrictionSplitCentre Endoscopy.SimultaneousTransfer QuotientIntegration BaseChange
  ArthurParabolicSpaces

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (D : Data F G) {θ : G ≅ G} (b : BasedAction D.i D.ν θ)
  (hθ : FixesPair D.i D.ν θ) (hb : b.Transports) (s : Regular θ)
  (m : RegularModel θ s.val) (S : TorusSection (identityComponent m.Z))

attribute [local instance] Data.mono

local notation "A" => AdelicGroupPoints F G
local notation "H" => normOneSubgroup F G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "E" => centralizerParameter s m
local notation "O₀" => fun I => regularLeviClasses b I s
local notation "e₀" => fun I => flagLeviClassEquiv D.reductive D.maximal D.generic b hb I hθ s

local notation "W" => LeviWall D b s
local notation "a₀" => leviCuts D b hθ hb s m S

set_option maxHeartbeats 800000 in
/-- Each rational Levi wall takes every real value, in arbitrary rank. -/
theorem leviCuts_linear_surjective (p : V D.torus) (x : H) (w : W) :
    Function.Surjective ((a₀ p x).linear w) := by
  intro t
  obtain ⟨v,hv⟩ := D.flagLinear_surjective b hθ hb s m S w.1
    ((e₀ w.1).symm w.2.1) (fun _ => t)
  exact ⟨v,congrFun hv w.2.2⟩

include hθ hb S in
set_option maxHeartbeats 800000 in
theorem nontrivial_centralizerParameter_of_wall (w : W) : Nontrivial (E) := by
  obtain ⟨v,hv⟩ := D.leviCuts_linear_surjective b hθ hb s m S 0 1 w 1
  refine ⟨v,0,fun h => (zero_ne_one : (0 : ℝ) ≠ 1) ?_⟩
  rwa [h,map_zero] at hv

include hθ hb S in
set_option maxHeartbeats 800000 in
/-- The homogeneous parameter region detects the presence of a proper
incident parabolic, even when the rank is greater than one. -/
theorem nonempty_leviWall_iff : Nonempty (W) ↔ Nontrivial (E) := by
  refine ⟨fun ⟨w⟩ => D.nontrivial_centralizerParameter_of_wall b hθ hb s m S w, ?_⟩
  intro h
  obtain ⟨v,hv⟩ := exists_ne (0 : E)
  by_contra hn
  apply hv
  rw [← Set.mem_singleton_iff, ← D.parameterRegion_zero b hθ hb s m S]
  intro I q r
  exact (hn ⟨⟨I,e₀ I q,r⟩⟩).elim

variable [Unique (Orbit b.perm)]
local notation "a₁" => rankOneCuts D b hθ hb s m S
local notation "P₁" => RankOnePair D b hθ hb s m S

include hθ hb S in
theorem nonempty_minimalClass_iff : Nonempty (O₀ ∅) ↔ Nontrivial (E) := by
  refine ⟨fun ⟨o⟩ => D.nontrivial_centralizerParameter_of_wall b hθ hb s m S
    ⟨∅,o,⟨default,by simp⟩⟩, fun h => ?_⟩
  obtain ⟨P⟩ := D.nonempty_rankOnePair b hθ hb s m S
  exact ⟨P.right⟩

theorem nonempty_rankOnePair_iff : Nonempty (P₁) ↔ Nonempty (O₀ ∅) := by
  refine ⟨fun ⟨P⟩ => ⟨P.right⟩, fun h => ?_⟩
  have := (D.nonempty_minimalClass_iff b hθ hb s m S).mp h
  exact D.nonempty_rankOnePair b hθ hb s m S

variable {D b hθ hb s m S}

set_option maxHeartbeats 800000 in
theorem RankOnePair.exhaust (P : P₁) (o : O₀ ∅) : o = P.right ∨ o = P.left := by
  by_contra! h
  obtain ⟨v,hv⟩ := D.leviCuts_linear_surjective b hθ hb s m S 0 1
    ⟨∅,o,⟨default,by simp⟩⟩ 1
  change (a₁ 0 1).linear o v = 1 at hv
  rw [P.vanishes o h.1 h.2] at hv
  exact zero_ne_one hv

/-- Index the two minimal classes by the orientation of their walls.
The right class corresponds to `true`. -/
def RankOnePair.classEquiv (P : P₁) : O₀ ∅ ≃ Bool where
  toFun o := decide (o = P.right)
  invFun i := if i then P.right else P.left
  left_inv o := by
    rcases P.exhaust o with rfl | rfl <;> simp [P.distinct.symm]
  right_inv i := by cases i <;> simp [P.distinct.symm]

theorem RankOnePair.card (P : P₁) : Nat.card (O₀ ∅) = 2 := by
  rw [Nat.card_congr P.classEquiv]
  simp

theorem RankOnePair.finrank (P : P₁) : Module.finrank ℝ (E) = 1 := by
  rw [P.coord.toLinearEquiv.finrank_eq, Module.finrank_self]

variable (D b hθ hb s m S)

include hθ hb S in
/-- A single simple root orbit allows either zero or two rational minimal
Levi classes, according to the dimension of the parameter space. -/
theorem card_minimalClass :
    Nat.card (O₀ ∅) = 2 * Module.finrank ℝ (E) := by
  cases subsingleton_or_nontrivial (E) with
  | inl h =>
    have : IsEmpty (O₀ ∅) := ⟨fun o => not_nontrivial_iff_subsingleton.mpr h
      ((D.nonempty_minimalClass_iff b hθ hb s m S).mp ⟨o⟩)⟩
    simp [Module.finrank_zero_of_subsingleton]
  | inr h =>
    obtain ⟨P⟩ := D.nonempty_rankOnePair b hθ hb s m S
    rw [P.card,P.finrank,mul_one]

end Langlands.TraceFormula.Ordinary.Truncation.Data
