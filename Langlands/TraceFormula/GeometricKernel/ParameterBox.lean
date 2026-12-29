import Langlands.TraceFormula.GeometricKernel.ConeIntegral

/-! # Stabilization on boxes in the centralizer parameter space -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Filter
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
  (m : RegularModel θ s.val)

attribute [local instance] Data.mono centralizerTorusAffine componentAdelicTopology

local notation "A" => AdelicGroupPoints F G
local notation "H" => normOneSubgroup F G
local notation "E" => centralizerParameter s m

section Coordinates

omit [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- Choose coordinates once, independently of the height section. -/
def parameterCoords : (E) ≃L[ℝ] (Fin (Module.finrank ℝ (E)) → ℝ) := by
  letI := centralizerParameter_finite s m
  exact (Module.finBasis ℝ (E)).equivFun.toContinuousLinearEquiv

/-- Closed coordinate box of radius `r` in the logarithmic parameter space. -/
def parameterBox (r : ℝ) : Set (E) := parameterCoords s m ⁻¹' Metric.closedBall 0 r

theorem isCompact_parameterBox (r : ℝ) : IsCompact (parameterBox s m r) :=
  (parameterCoords s m).toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall _ _)

theorem convex_parameterBox (r : ℝ) : Convex ℝ (parameterBox s m r) :=
  (convex_closedBall (0 : Fin (Module.finrank ℝ (E)) → ℝ) r).linear_preimage
    (parameterCoords s m).toLinearEquiv.toLinearMap

theorem monotone_parameterBox : Monotone (parameterBox s m) := by
  intro r t hrt
  exact Set.preimage_mono (Metric.closedBall_subset_closedBall hrt)

theorem eventually_subset_parameterBox {K : Set (E)} (hK : IsCompact K) :
    ∀ᶠ r in Filter.atTop, K ⊆ parameterBox s m r := by
  obtain ⟨r₀,hr₀⟩ := (hK.image (parameterCoords s m).continuous).isBounded.subset_closedBall 0
  filter_upwards [Filter.eventually_ge_atTop r₀] with r hr v hv
  exact monotone_parameterBox s m hr (hr₀ (Set.mem_image_of_mem _ hv))

end Coordinates

variable (p : V D.torus) {X : Set (normOneSubgroup F G)} (hX : IsCompact X)

/-- The flags whose open regions meet the box for some argument in `X`. -/
def boxFlags (r : ℝ) (I : Index b.perm) : Finset (incidentFlags b I s) := by
  refine Set.Finite.toFinset (s := {q | ∃ S : TorusSection (identityComponent m.Z),
    ∃ x ∈ X, ∃ v ∈ parameterBox s m r, v ∈ D.parameterCone b hθ hb s m S I q p x}) ?_
  obtain ⟨J,hJ⟩ := D.exists_coneLists b hθ hb s m p hX (isCompact_parameterBox s m r)
  refine (J I).finite_toSet.subset ?_
  rintro q ⟨S,x,hx,v,hv,hq⟩
  exact hJ S x hx v hv I q hq

theorem mem_boxFlags (r : ℝ) (I : Index b.perm) (q : incidentFlags b I s) :
    q ∈ D.boxFlags b hθ hb s m p hX r I ↔ ∃ S : TorusSection (identityComponent m.Z),
      ∃ x ∈ X, ∃ v ∈ parameterBox s m r, v ∈ D.parameterCone b hθ hb s m S I q p x := by
  simp only [boxFlags, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]

theorem monotone_boxFlags : Monotone (D.boxFlags b hθ hb s m p hX) := by
  intro r t hrt I q hq
  rw [mem_boxFlags] at hq ⊢
  obtain ⟨S,x,hx,v,hv,hq⟩ := hq
  exact ⟨S,x,hx,v,monotone_parameterBox s m hrt hv,hq⟩

set_option maxHeartbeats 1500000 in
/-- A common lower cutoff suffices on a compact set of arguments. At every larger
radius one may use any lists containing the flags meeting that box. -/
theorem eventually_heightWeight_eq_boxIntegral :
    ∃ c : ℝ, ∀ p : V D.torus, D.chamber.Deep c p →
    ∀ (s : Regular θ) (m : RegularModel θ s.val) (X : Set (H)) (hX : IsCompact X),
    ∀ᶠ r in Filter.atTop, ∀ J ≥ D.boxFlags b hθ hb s m p hX r,
    ∀ [MeasurableSpace (centralizerParameter s m)] [BorelSpace (centralizerParameter s m)]
      {M : OrbitalMeasures θ (regularPoint s)} (L : D.FlagMeasures b hθ hb s M)
      (S : TorusSection (identityComponent m.Z)) (ω : A →* Circle), Continuous ω → ∀ x ∈ X,
      L.heightWeight ω p x = if ∀ a ∈ D.flagHeightKernel b hθ hb s, ω a.val.val = 1 then
        D.coneIntegral b hθ hb s m S p x J (parameterBox s m r) (L.parameterMeasure m S)
          (fun w => (ω (centralizerSection s m S w).val.val : ℂ)) else 0 := by
  obtain ⟨c,hc⟩ := D.parameterDensity_compact_bound b hθ hb
  refine ⟨c,?_⟩
  intro p hp s m X hX
  obtain ⟨K,hK,_,hs⟩ := hc p hp s m X hX
  filter_upwards [eventually_subset_parameterBox s m hK] with r hr
  intro J hJ _ _ M L S ω hω x hx
  refine L.heightWeight_eq_coneIntegral m S p x J hω (isCompact_parameterBox s m r)
    ((hs S ω x hx).1.trans hr) ?_
  intro v hv I q hq
  exact hJ I ((D.mem_boxFlags b hθ hb s m p hX r I q).mpr ⟨S,x,hx,v,hv,hq⟩)

set_option maxHeartbeats 1500000 in
/-- When the character kills the norm-one centralizer, the signed volumes
computed with the exact lists of active flags are eventually constant. -/
theorem eventually_heightWeight_eq_boxVolumes :
    ∃ c : ℝ, ∀ p : V D.torus, D.chamber.Deep c p →
    ∀ (s : Regular θ) (m : RegularModel θ s.val) (X : Set (H)) (hX : IsCompact X),
    ∀ᶠ r in Filter.atTop,
    ∀ [MeasurableSpace (centralizerParameter s m)] [BorelSpace (centralizerParameter s m)]
      {M : OrbitalMeasures θ (regularPoint s)} (L : D.FlagMeasures b hθ hb s M)
      (S : TorusSection (identityComponent m.Z)) (ω : A →* Circle), Continuous ω →
      (∀ a : twistedCentralizer (normOneTwist θ) (normOnePoint (regularPoint s)),
        ω a.val.val = 1) → ∀ x ∈ X,
      L.heightWeight ω p x =
      letI := indices D.reductive D.maximal b.perm
      ∑ I : Index b.perm, (-1 : ℂ) ^ exponent b.perm I *
        ∑ q ∈ D.boxFlags b hθ hb s m p hX r I, ((L.parameterMeasure m S).real
          (parameterBox s m r ∩ D.parameterCone b hθ hb s m S I q p x) : ℂ) := by
  obtain ⟨c,hc⟩ := D.eventually_heightWeight_eq_boxIntegral b hθ hb
  refine ⟨c,?_⟩
  intro p hp s m X hX
  filter_upwards [hc p hp s m X hX] with r hr
  intro _ _ M L S ω hω htriv x hx
  have hN : ∀ a ∈ D.flagHeightKernel b hθ hb s, ω a.val.val = 1 := fun a _ => htriv a
  have he : (fun w => (ω (centralizerSection s m S w).val.val : ℂ)) = fun _ => 1 := by
    funext w
    rw [htriv,Circle.coe_one]
  rw [hr _ le_rfl L S ω hω x hx,ite_eq_left hN,he]
  exact D.coneIntegral_one b hθ hb s m S p x _ _

end Langlands.TraceFormula.Ordinary.Truncation.Data
