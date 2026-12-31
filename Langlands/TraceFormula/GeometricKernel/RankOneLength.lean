import Langlands.TraceFormula.GeometricKernel.RankOneCore
import Langlands.TraceFormula.GeometricKernel.SignedLength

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

variable [Unique (Orbit b.perm)]

local notation "a₁" => rankOneCuts D b hθ hb s m S

/-- An orientation of the two nonconstant minimal Levi walls. The linear
parts are independent of the truncation parameter and orbit argument. -/
abbrev RankOnePair := AffineCuts.OppositePair (a₁ 0 1).linear

set_option maxHeartbeats 900000 in
theorem exists_rankOne_positive (v : E) (hv : v ≠ 0) :
    ∃ o, 0 < (a₁ 0 1).linear o v := by
  by_contra! h
  apply hv
  rw [← Set.mem_singleton_iff, ← D.parameterRegion_zero b hθ hb s m S]
  intro I q r
  have hI : I = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro i hi
    exact r.property (Subsingleton.elim i r.val ▸ hi)
  subst I
  let e := e₀ ∅
  have hn := h (e q)
  change D.flagLinear b hθ hb s m S ∅ (e.symm (e q)) v ⟨default,by simp⟩ ≤ 0 at hn
  rwa [e.symm_apply_apply,Subsingleton.elim (⟨default,by simp⟩ : ↥((∅ : Index b.perm)ᶜ)) r] at hn

set_option maxHeartbeats 900000 in
/-- Each nontrivial centralizer parameter space in twisted rank one has
a pair of opposite minimal Levi walls, and is therefore a real line. -/
theorem nonempty_rankOnePair [Nontrivial (centralizerParameter s m)] :
    Nonempty (D.RankOnePair b hθ hb s m S) := by
  obtain ⟨c,hc⟩ := D.parameterDensity_compact_bound b hθ hb
  obtain ⟨v,hv⟩ := D.chamber.exists_step c 0
  let p : V D.torus := 0 + (0 + 1 : ℕ) • v
  obtain ⟨K,hK,_,h⟩ := hc p (hv 0) s m {1} isCompact_singleton
  have hs := (h S 1 1 rfl).1
  rw [D.parameterDensity_one_eq_facetWeight b hθ hb] at hs
  exact (a₁ p 1).exists_oppositePair hK hs (D.exists_rankOne_positive b hθ hb s m S)

variable {D b hθ hb s} {M : OrbitalMeasures θ (regularPoint s)}
  (L : D.FlagMeasures b hθ hb s M)

attribute [local instance] centralizerTorusAffine componentAdelicTopology

variable [MeasurableSpace (centralizerParameter s m)] [BorelSpace (centralizerParameter s m)]
  (P : D.RankOnePair b hθ hb s m S)

/-- Signed distance between the two minimal Levi walls in quotient Haar units. -/
def FlagMeasures.rankOneLength (p : V D.torus) (x : H) : ℝ :=
  letI := L.parameterMeasure_haar m S
  P.scale (L.parameterMeasure m S) * ((a₁ p x).level P.right -
    (a₁ p x).level P.left / (a₁ 0 1).linear P.left P.axis)

set_option maxHeartbeats 1100000 in
theorem FlagMeasures.heightWeight_eq_rankOneLength (p : V D.torus) (x : H)
    {K : Set (E)} (hK : IsCompact K)
    (hs : Function.support (D.parameterDensity b s m S 1 p x) ⊆ K) :
    L.heightWeight 1 p x = (L.rankOneLength m S P p x : ℂ) := by
  have := L.parameterMeasure_haar m S
  rw [L.heightWeight_eq_integral m S (ω := 1) (fun _ _ => rfl)]
  rw [D.parameterDensity_one_eq_facetWeight b hθ hb] at hs ⊢
  exact (a₁ p x).integral_eq_signedLength P (L.parameterMeasure m S) hK hs

variable (D b hθ hb) in
set_option maxHeartbeats 1100000 in
/-- A common depth works for every argument and either orientation of the pair. -/
theorem eventually_heightWeight_eq_rankOneLength :
    ∃ c : ℝ, ∀ p : V D.torus, D.chamber.Deep c p →
    ∀ (s : Regular θ) (M : OrbitalMeasures θ (regularPoint s))
      (L : D.FlagMeasures b hθ hb s M)
      (m : RegularModel θ s.val) (S : TorusSection (identityComponent m.Z))
      [MeasurableSpace (centralizerParameter s m)] [BorelSpace (centralizerParameter s m)]
      (P : D.RankOnePair b hθ hb s m S) (x : H),
      L.heightWeight 1 p x = (L.rankOneLength m S P p x : ℂ) := by
  obtain ⟨c,hc⟩ := D.parameterDensity_compact_bound b hθ hb
  refine ⟨c,?_⟩
  intro p hp s M L m S _ _ P x
  obtain ⟨K,hK,_,h⟩ := hc p hp s m {x} isCompact_singleton
  exact L.heightWeight_eq_rankOneLength m S P p x hK (h S 1 x rfl).1

local notation "ω₁" => orbitWeight D.reductive D.maximal D.reflections b.perm default

omit [MeasurableSpace (centralizerParameter s m)] [BorelSpace (centralizerParameter s m)] in
set_option maxHeartbeats 900000 in
theorem rankOne_level_add (p u : V D.torus) (x : H) (o : O₀ ∅) :
    (a₁ (p + u) x).level o = (a₁ p x).level o + ω₁ u := by
  simp only [rankOneCuts,leviCuts,project,LinearMap.pi_apply,← sub_sub,map_sub]
  ring

/-- Change of the signed length per unit change in the orbit weight. -/
def FlagMeasures.rankOneSlope : ℝ :=
  letI := L.parameterMeasure_haar m S
  P.scale (L.parameterMeasure m S) * (1 - 1 / (a₁ 0 1).linear P.left P.axis)

theorem FlagMeasures.rankOneSlope_pos : 0 < L.rankOneSlope m S P := by
  have := L.parameterMeasure_haar m S
  apply mul_pos (P.scale_pos (L.parameterMeasure m S))
  exact sub_pos.mpr ((div_neg_of_pos_of_neg one_pos P.left_neg).trans one_pos)

set_option maxHeartbeats 900000 in
/-- The slope of the length in the orbit weight coordinate is independent
of the adelic argument. -/
theorem FlagMeasures.rankOneLength_add (p u : V D.torus) (x : H) :
    L.rankOneLength m S P (p + u) x = L.rankOneLength m S P p x +
      L.rankOneSlope m S P * ω₁ u := by
  unfold rankOneLength rankOneSlope
  rw [rankOne_level_add,rankOne_level_add]
  ring

end Langlands.TraceFormula.Ordinary.Truncation.Data
