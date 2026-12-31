import Langlands.TraceFormula.GeometricKernel.CutCore
import Langlands.TraceFormula.GeometricKernel.LeviVolumes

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

include hθ hb in
theorem card_leviClasses_univ : Nat.card (O₀ Set.univ) = 1 := by
  rw [← Nat.card_congr (e₀ Set.univ)]
  have hp' : parabolic D.i D.ν (roots b.perm Set.univ) = Γ := by
    rw [roots_top,parabolic_full D.reductive D.maximal D.generic]
  have he (q r : Cosets b.perm Set.univ) : q = r := by
    induction q using Quotient.inductionOn with
    | h q =>
      induction r using Quotient.inductionOn with
      | h r =>
        apply Quotient.sound
        change QuotientGroup.rightRel ((parabolic D.i D.ν (roots b.perm Set.univ)).subgroupOf Γ) q r
        rw [hp',QuotientGroup.rightRel_apply]
        exact (r * q⁻¹ : Γ).property
  let q : Cosets b.perm Set.univ := LeftCosetSpace.mk _ 1
  have hq : q ∈ incidentFlags b Set.univ s := by
    change _ ∈ parabolic D.i D.ν (roots b.perm Set.univ)
    rw [hp']
    exact mul_mem (mul_mem q.out.property (regularPoint s).property)
      (inv_mem (twist_rational θ q.out.property))
  let : Unique (incidentFlags b Set.univ s) :=
    ⟨⟨⟨q,hq⟩⟩, fun _ => Subtype.ext (he _ _)⟩
  simp

private theorem sum_indicator_ncard {α : Type*} [Fintype α] (U : Set α) :
    (∑ o : α, if o ∈ U then (1 : ℤ) else 0) = U.ncard := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
    Set.ncard_eq_toFinset_card U]
  congr 2
  ext i
  simp

variable [Unique (Orbit b.perm)] (p : V D.torus) (x : normOneSubgroup F G)

local notation "W" => LeviWall D b s
local notation "a₀" => leviCuts D b hθ hb s m S p x

/-- The single inequality per rational minimal Levi class in twisted rank one. -/
def rankOneCuts : AffineCuts (O₀ ∅) (E) where
  linear o := (a₀).linear ⟨∅,o,⟨default,by simp⟩⟩
  level o := (a₀).level ⟨∅,o,⟨default,by simp⟩⟩

local notation "a₁" => rankOneCuts D b hθ hb s m S p x

set_option maxHeartbeats 1200000 in
/-- In twisted rank one, the full parabolic contributes one, and each minimal
Levi class for which the strict inequality holds subtracts one. -/
theorem parameterDensity_one_eq_facetWeight :
    D.parameterDensity b s m S 1 p x = (a₁).facetWeight := by
  let := indices D.reductive D.maximal b.perm
  let := D.leviClassFintype b hθ hb s
  have hpair : (Finset.univ : Finset (Index b.perm)) = {∅,Set.univ} := by
    ext I
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    by_cases h : I = ∅
    · exact Or.inl h
    obtain ⟨i,hi⟩ := Set.nonempty_iff_ne_empty.mpr h
    exact Or.inr (Set.eq_univ_of_forall fun j => Subsingleton.elim i j ▸ hi)
  have hne : (∅ : Index b.perm) ≠ Set.univ := Set.empty_ne_univ
  have he : exponent b.perm ∅ = 1 := by simp [exponent]
  have ht : exponent b.perm Set.univ = 0 := by simp [exponent]
  rw [D.parameterDensity_one_eq_leviCells b hθ hb]
  funext v
  let f (I : Index b.perm) := ∑ o : O₀ I,
    @ite ℤ (∀ r, (⟨I,o,r⟩ : W) ∈ (a₀).positive v) (Classical.propDecidable _) 1 0
  have htop : f Set.univ = 1 := by
    have hc := D.card_leviClasses_univ b hθ hb s
    rw [Nat.card_eq_fintype_card] at hc
    simp [f,hc]
  have heq : f ∅ = ((a₁).positive v).ncard := by
    unfold f
    refine Eq.trans ?_ (sum_indicator_ncard ((a₁).positive v))
    refine Finset.sum_congr rfl fun o _ => ?_
    have hm : (∀ r, (⟨∅,o,r⟩ : W) ∈ (a₀).positive v) ↔ o ∈ (a₁).positive v := by
      refine ⟨fun h => h ⟨default,by simp⟩, ?_⟩
      intro h r
      rw [Subsingleton.elim r ⟨default, by simp⟩]
      exact h
    simp only [hm]
  change ((∑ I : Index b.perm, (-1 : ℤ) ^ exponent b.perm I * f I : ℤ) : ℂ) = _
  rw [hpair,Finset.sum_pair hne,he,ht,htop,heq]
  simp [AffineCuts.facetWeight,sub_eq_add_neg,add_comm]

set_option maxHeartbeats 1300000 in
/-- Uniformly on compact sets of arguments, the rank-one parameter density
becomes the indicator of a compact convex neighborhood of zero. -/
theorem eventually_rankOneCore (X : Set (H)) (hX : IsCompact X) :
    ∃ c : ℝ, ∀ p : V D.torus, D.chamber.Deep c p →
    ∀ (s : Regular θ) (m : RegularModel θ s.val) (S : TorusSection (identityComponent m.Z)),
    ∀ x ∈ X,
      let a := D.rankOneCuts b hθ hb s m S p x
      IsCompact a.core ∧ Convex ℝ a.core ∧ 0 ∈ interior a.core ∧
      D.parameterDensity b s m S 1 p x = a.core.indicator (fun _ => (1 : ℂ)) := by
  obtain ⟨c₁,h₁⟩ := D.parameterDensity_compact_bound b hθ hb
  obtain ⟨c₂,h₂⟩ := D.exists_orbitWeight_height_le b (hX.image continuous_subtype_val) 1
  refine ⟨max c₁ c₂,?_⟩
  intro p hp s m S x hx a
  let := D.leviClassFintype b hθ hb s
  obtain ⟨K,hK,_,h⟩ := h₁ p (hp.mono (le_max_left _ _)) s m X hX
  have he : D.parameterDensity b s m S 1 p x = a.facetWeight :=
    D.parameterDensity_one_eq_facetWeight b hθ hb s m S p x
  have hs := (h S 1 x hx).1
  rw [he] at hs
  have hc (o) : 0 < a.level o := by
    let t := flagLift D.reductive D.maximal D.generic b hb ∅ hθ s
      ((flagLeviClassEquiv D.reductive D.maximal D.generic b hb ∅ hθ s).symm o)
    have hu := h₂ p (hp.mono (le_max_right _ _)) t.val t.property x.val ⟨x,hx,rfl⟩ default
    exact neg_pos.mpr (lt_of_le_of_lt hu (neg_lt_zero.mpr one_pos))
  refine ⟨a.isCompact_core hK hs, a.convex_core, ?_,
    he.trans (a.facetWeight_eq_indicator (fun o => (hc o).le) hK hs)⟩
  let U := ⋂ o, {v | a.linear o v < a.level o}
  have hU : IsOpen U := isOpen_iInter_of_finite fun o =>
    isOpen_lt (a.linear o).continuous continuous_const
  have hsub : U ⊆ a.core := fun v hv => (a.mem_core_iff _).mpr fun o =>
    le_of_lt (Set.mem_iInter.mp hv o)
  exact interior_maximal hsub hU (Set.mem_iInter.mpr fun o => by simpa using hc o)

set_option maxHeartbeats 1300000 in
/-- For deep parameters on any fixed compact set, the height weight is the
strictly positive Haar volume of the closed rank-one region. -/
theorem eventually_heightWeight_eq_rankOneVolume (D : Data F G) (b : BasedAction D.i D.ν θ)
    (hθ : FixesPair D.i D.ν θ) (hb : b.Transports) [Unique (Orbit b.perm)]
    (X : Set (H)) (hX : IsCompact X) :
    ∃ c : ℝ, ∀ p : V D.torus, D.chamber.Deep c p →
    ∀ (s : Regular θ) (M : OrbitalMeasures θ (regularPoint s))
      (L : D.FlagMeasures b hθ hb s M)
      (m : RegularModel θ s.val) (S : TorusSection (identityComponent m.Z))
      [MeasurableSpace (centralizerParameter s m)] [BorelSpace (centralizerParameter s m)],
    ∀ x ∈ X,
      let U := (D.rankOneCuts b hθ hb s m S p x).core
      0 < (L.parameterMeasure m S).real U ∧
      L.heightWeight 1 p x = ((L.parameterMeasure m S).real U : ℂ) := by
  obtain ⟨c,hc⟩ := D.eventually_rankOneCore b hθ hb X hX
  refine ⟨c,?_⟩
  intro p hp s M L m S _ _ x hx U
  obtain ⟨hK,_,h₀,he⟩ := hc p hp s m S x hx
  have := L.parameterMeasure_haar m S
  refine ⟨ENNReal.toReal_pos (Measure.measure_pos_of_nonempty_interior
    (L.parameterMeasure m S) (s := U) ⟨0,h₀⟩).ne' hK.measure_ne_top,?_⟩
  rw [L.heightWeight_eq_integral m S (ω := 1) (fun _ _ => rfl), he,
    integral_indicator_const _ hK.measurableSet, Complex.real_smul, mul_one]

end Langlands.TraceFormula.Ordinary.Truncation.Data
