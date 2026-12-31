import Langlands.TraceFormula.GeometricKernel.AffineCuts
import Langlands.TraceFormula.GeometricKernel.LeviCutoff

noncomputable section

open CategoryTheory AlgebraicGeometry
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
local notation "E" => centralizerParameter s m
local notation "σ" => centralizerSection s m S
local notation "j₀" => regularCentralizerInclusion s
local notation "L₀" => project D.reductive D.maximal D.reflections b.perm
local notation "ht" => height D.maximal D.iwasawa D.restriction
local notation "t₀" => fun I q => Subtype.val (flagLift D.reductive D.maximal D.generic b hb I hθ s q)

local notation "O₀" => fun I => regularLeviClasses b I s
local notation "e₀" => fun I => flagLeviClassEquiv D.reductive D.maximal D.generic b hb I hθ s
local notation "λ₁" => flagLinear D b hθ hb s m S

/-- One inequality for each triple of parabolic type, rational twisted Levi class
and simple root orbit outside the Levi. -/
abbrev LeviWall := Σ I : Index b.perm, (O₀ I) × ↥(Iᶜ : Set (Orbit b.perm))

local notation "W" => LeviWall D b s

include hθ hb in
theorem finite_leviWall : Finite (W) := by
  let : Finite (simpleRelativeRoots D.i D.ν) := D.chamber.finite
  let := D.leviClassFintype b hθ hb s
  unfold LeviWall
  infer_instance

/-- The signed coefficient on a cell. A class contributes precisely when
all of its inequalities are positive. -/
def leviCellCoefficient (J : Set (W)) : ℤ :=
  letI := indices D.reductive D.maximal b.perm
  letI := D.leviClassFintype b hθ hb s
  ∑ I : Index b.perm, (-1 : ℤ) ^ exponent b.perm I *
    ∑ o : O₀ I, if ∀ r, (⟨I,o,r⟩ : W) ∈ J then (1 : ℤ) else 0

variable (p : V D.torus) (x : normOneSubgroup F G)

/-- The walls of all the rational class cutoffs on the centralizer parameter space. -/
def leviCuts : AffineCuts (W) (E) where
  linear u := (ContinuousLinearMap.proj u.2.2).comp (λ₁ u.1 ((e₀ u.1).symm u.2.1))
  level u := -(L₀ u.1 (ht (t₀ u.1 ((e₀ u.1).symm u.2.1) * x.val) - p)) u.2.2

local notation "a₀" => leviCuts D b hθ hb s m S p x
local notation "w₀" => leviCellCoefficient D b hθ hb s

theorem leviCuts_independent (S' : TorusSection (identityComponent m.Z)) :
    a₀ = D.leviCuts b hθ hb s m S' p x := by
  have he : (λ₁) = D.flagLinear b hθ hb s m S' :=
    funext fun I => funext fun q => D.flagLinear_independent b hθ hb s m S I q S'
  unfold leviCuts
  rw [he]

set_option maxHeartbeats 1000000 in
theorem leviCutoff_section (I : Index b.perm) (o : O₀ I) (v : E) :
    D.leviCutoff b s I p (((σ) v).val.val * x.val) o =
    if ∀ r, (⟨I,o,r⟩ : W) ∈ (a₀).positive v then (1 : ℤ) else 0 := by
  obtain ⟨q,rfl⟩ := (e₀ I).surjective o
  rw [D.leviCutoff_flagLeviClass b hθ hb]
  change tauHat D.reductive D.maximal D.reflections b.perm I
      (ht (t₀ I q * ((j₀ ((σ) v)).val * x.val)) - p) = _
  rw [tauHat,flagHeight_translate D.reductive D.maximal D.generic D.reflections b D.iwasawa
    D.restriction hb hθ s I q,← flagLinear_apply,strict]
  apply if_congr _ rfl rfl
  apply forall_congr'
  intro r
  simp only [AffineCuts.positive,Set.mem_ofPred_eq,leviCuts,Equiv.symm_apply_apply,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.proj_apply,Pi.add_apply]
  constructor <;> intro h <;> linarith

set_option maxHeartbeats 800000 in
theorem regularLeviSum_section (v : E) :
    D.regularLeviSum b hθ hb s p (((σ) v).val.val * x.val) = w₀ ((a₀).positive v) := by
  unfold regularLeviSum leviCellCoefficient
  refine Finset.sum_congr rfl fun I _ => congrArg (_ * ·) ?_
  exact Finset.sum_congr rfl fun o _ => D.leviCutoff_section b hθ hb s m S p x I o v

set_option maxHeartbeats 800000 in
theorem parameterDensity_one_eq_leviCells :
    D.parameterDensity b s m S 1 p x = fun v => (w₀ ((a₀).positive v) : ℂ) := by
  funext v
  unfold parameterDensity
  simp only [MonoidHom.one_apply,Circle.coe_one,one_mul]
  rw [D.flagWeight_eq_regularLeviSum b hθ hb,D.regularLeviSum_section b hθ hb s m S p x]

set_option maxHeartbeats 800000 in
/-- Deep in the chamber, all nonzero cells are contained in one compact set,
uniformly over a compact set of arguments and all sections. -/
theorem eventually_leviCell_subset :
    ∃ c : ℝ, ∀ p : V D.torus, D.chamber.Deep c p →
    ∀ (s : Regular θ) (m : RegularModel θ s.val) (X : Set (H)), IsCompact X →
    ∃ K : Set (centralizerParameter s m), IsCompact K ∧
      ∀ (S : TorusSection (identityComponent m.Z)), ∀ x ∈ X, ∀ J : Set (D.LeviWall b s),
        D.leviCellCoefficient b hθ hb s J ≠ 0 → (D.leviCuts b hθ hb s m S p x).cell J ⊆ K := by
  obtain ⟨c,hc⟩ := D.parameterDensity_compact_bound b hθ hb
  refine ⟨c,?_⟩
  intro p hp s m X hX
  obtain ⟨K,hK,_,h⟩ := hc p hp s m X hX
  refine ⟨K,hK,?_⟩
  intro S x hx J hJ
  have hs := (h S 1 x hx).1
  rw [D.parameterDensity_one_eq_leviCells b hθ hb] at hs
  exact ((D.leviCuts b hθ hb s m S p x).cell_subset_support _ hJ).trans hs

end Langlands.TraceFormula.Ordinary.Truncation.Data
