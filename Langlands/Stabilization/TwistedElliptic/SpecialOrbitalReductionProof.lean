import Langlands.Stabilization.TwistedElliptic.SpecialOrbitalReduction
import Langlands.Stabilization.TwistedElliptic.KappaOrbitGeometryProof
import Langlands.Stabilization.TwistedElliptic.KappaOrbitalReductionProof
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-! # Convergence on the open orbits of the special adelic space -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}

namespace Enlargement

namespace Volume

variable {P : Enlargement M R} {D : TwistedInnerForm θ L} (dx : P.Volume D)

/-- The weight `sign · κ(class)` is continuous once the sign is locally constant
and the character pairing is continuous. -/
theorem continuous_weight (hg : dx.Geometry) (κ : R.K) :
    letI := dx.topology
    Continuous fun a : P.Space D => ((P.sign D a).val : ℂ) * (P.pairing D κ a : ℂ) := by
  let := dx.topology
  exact (hg.2.2.2.1.comp (fun u : ℤˣ => (u.val : ℂ))).continuous.mul
    (continuous_subtype_val.comp (hg.2.2.2.2 κ))

/-- A continuous integrand with compact support on the special space is good. -/
theorem good_of_pullback (h : dx.Regular) (hg : dx.Geometry) (κ : R.K) (f : Test G) :
    letI := dx.topology
    Continuous (f ∘ P.endpoint D) → HasCompactSupport (f ∘ P.endpoint D) → dx.Good κ f := by
  let := dx.topology
  let := borel (P.Space D)
  have : BorelSpace (P.Space D) := ⟨rfl⟩
  have : IsFiniteMeasureOnCompacts dx.measure := h.2.2.2.2.1
  intro hf hs
  have he : P.integrand D κ f =
      (fun a => ((P.sign D a).val : ℂ) * (P.pairing D κ a : ℂ)) * (f ∘ P.endpoint D) := rfl
  have hc : Continuous (P.integrand D κ f) := by
    rw [he]; exact (dx.continuous_weight hg κ).mul hf
  have ht : HasCompactSupport (P.integrand D κ f) := by
    rw [he]; exact hs.mul_left
  exact ⟨hc, ht, hc.integrable_of_hasCompactSupport ht⟩

/-- Properness of the endpoint pulls a compactly supported continuous test
function back to a good integrand. -/
theorem good_of_geometry (h : dx.Regular) (hg : dx.Geometry) (κ : R.K) (f : Test G)
    (hf : Continuous f) (hs : HasCompactSupport f) : dx.Good κ f := by
  let := dx.topology
  obtain ⟨hc, ht⟩ := Kappa.comp_of_isProperMap hg.1 hf hs
  exact dx.good_of_pullback h hg κ f hc ht

/-- Properness of `(z, a) ↦ z · endpoint a` gives continuity and compact support
of the fixed central average pulled back to the special space. -/
theorem good_fixedAverage_of_geometry (h : dx.Regular) (hg : dx.Geometry) (κ : R.K)
    (f : Test G) (hf : Continuous f) (hs : HasCompactSupport f)
    (dz : Measure (positiveTwistedCentre θ)) [IsFiniteMeasureOnCompacts dz] :
    dx.Good κ (fixedAverage dz f) := by
  let := dx.topology
  have : T2Space (P.Space D) := h.1
  have : SecondCountableTopology (P.Space D) := h.2.2.1
  obtain ⟨hc, ht⟩ := Kappa.fixedAverage_comp hg.2.1 dz hf hs
  exact dx.good_of_pullback h hg κ _ hc ht

/-- Test functions and their fixed central averages give good integrands once the
special space is regular and satisfies the geometry clause. -/
theorem good_of_regular_geometry {hG : IsConnectedReductive G} (h : dx.Regular)
    (hg : dx.Geometry) (κ : R.K) (f : Test G) (hf : IsTest hG f) :
    dx.Good κ f ∧ ∀ dz : Measure (positiveTwistedCentre θ), IsTwistedHaar hG θ dz →
      dx.Good κ (fixedAverage dz f) := by
  have hc : Continuous f := hf.1.1
  have hs : HasCompactSupport f := hf.2.1
  refine ⟨dx.good_of_geometry h hg κ f hc hs, fun dz hdz => ?_⟩
  have : dz.IsHaarMeasure := hdz.1
  exact dx.good_fixedAverage_of_geometry h hg κ f hc hs dz

end Volume

end Enlargement

section Charts

variable {I : Type*} {X : I → Type*} [∀ i, TopologicalSpace (X i)]
  {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
  {j : ∀ i, X i → A}

private theorem continuous_on_charts (hj : ∀ i, IsOpenEmbedding (j i))
    (hc : ∀ a, ∃ i, a ∈ Set.range (j i)) (f : A → B)
    (hf : ∀ i, Continuous (f ∘ j i)) : Continuous f := by
  refine continuous_iff_continuousAt.mpr fun a => ?_
  obtain ⟨i, x, rfl⟩ := hc a
  rw [← (hj i).continuousAt_iff]
  exact (hf i).continuousAt

private theorem locallyConstant_on_charts {C : Type*} (hj : ∀ i, IsOpenEmbedding (j i))
    (hc : ∀ a, ∃ i, a ∈ Set.range (j i)) (f : A → C)
    (hf : ∀ i (x y : X i), f (j i x) = f (j i y)) : IsLocallyConstant f := by
  refine (IsLocallyConstant.iff_exists_open f).mpr fun a => ?_
  obtain ⟨i, x, rfl⟩ := hc a
  refine ⟨Set.range (j i), (hj i).isOpen_range, ⟨x, rfl⟩, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact hf i y x

/-- Proper maps on open charts give a proper map if finitely many charts suffice
above each compact set. The charts need not be disjoint. -/
private theorem proper_on_charts [T2Space B] [CompactlyCoherentSpace B]
    (hj : ∀ i, IsOpenEmbedding (j i)) (hc : ∀ a, ∃ i, a ∈ Set.range (j i)) (f : A → B)
    (hf : ∀ i, IsProperMap (f ∘ j i))
    (hfin : ∀ K : Set B, IsCompact K → ∃ T : Set I, T.Finite ∧
      ∀ a, f a ∈ K → ∃ i ∈ T, a ∈ Set.range (j i)) : IsProperMap f := by
  refine isProperMap_iff_isCompact_preimage.mpr
    ⟨continuous_on_charts hj hc f (fun i => (hf i).continuous), fun K hK => ?_⟩
  obtain ⟨T, hT, hcover⟩ := hfin K hK
  have he : f ⁻¹' K = ⋃ i ∈ T, j i '' ((f ∘ j i) ⁻¹' K) := by
    ext a
    constructor
    · intro ha
      obtain ⟨i, hi, x, rfl⟩ := hcover a ha
      exact Set.mem_iUnion₂.mpr ⟨i, hi, x, ha, rfl⟩
    · intro ha
      obtain ⟨i, _, x, hx, rfl⟩ := Set.mem_iUnion₂.mp ha
      exact hx
  rw [he]
  exact hT.isCompact_biUnion fun i _ =>
    ((hf i).isCompact_preimage hK).image (hj i).continuous

end Charts

namespace OrbitalSign

/-- The unique local choices form a product because the exceptional set for
sign one contains the support of the finite-place family. -/
theorem existsUnique_hasSign_of_local {δ : AdelicGroupPoints F G}
    (hf : ∀ v, ∃! e, finite θ δ v e) (hr : ∀ w, ∃! e, real θ δ w e)
    (hs : {v | ¬ finite θ δ v 1}.Finite) : ∃! e, HasSign θ δ e := by
  classical
  choose a ha using fun v => (hf v).exists
  choose b hb using fun w => (hr w).exists
  have hfin : {v | a v ≠ 1}.Finite :=
    hs.subset fun v hv h => hv ((hf v).unique (ha v) h)
  refine ⟨_, ⟨a, b, ha, hb, hfin, rfl⟩, ?_⟩
  rintro _ ⟨a', b', ha', hb', _, rfl⟩
  have h₁ : a' = a := funext fun v => (hf v).unique (ha' v) (ha v)
  have h₂ : b' = b := funext fun w => (hr w).unique (hb' w) (hb w)
  rw [h₁, h₂]

/-- A transport preserving all local witnesses also preserves the product. -/
theorem value_eq_of_local_transport {δ ε : AdelicGroupPoints F G}
    (hδ : ∃! e, HasSign θ δ e) (hε : ∃! e, HasSign θ ε e)
    (hf : ∀ v e, finite θ δ v e → finite θ ε v e)
    (hr : ∀ w e, real θ δ w e → real θ ε w e) : value θ δ = value θ ε := by
  apply Eq.symm
  apply value_eq θ ε hε
  obtain ⟨a, b, ha, hb, hs, he⟩ := value_spec θ δ hδ.exists
  exact ⟨a, b, fun v => hf v _ (ha v), fun w => hr w _ (hb w), hs, he⟩

end OrbitalSign

/-- The measured charts give the special space its open cover. -/
theorem Enlargement.Inner.open_cover_of_measures
    {P : Enlargement M R} {D : TwistedInnerForm θ L} {Y : P.Inner D}
    {dx : P.Volume D} (hD : P.Descent D) (hY : Y.Measures dx) :
    letI := dx.topology
    (∀ x : {x // P.Admissible D x}, IsOpenEmbedding (Y.orbitSpace hD.1 x.2)) ∧
    ∀ a : P.Space D, ∃ x : {x // P.Admissible D x}, a ∈ Set.range (Y.orbitSpace hD.1 x.2) := by
  let := dx.topology
  have := Y.reductive.isAffineHom
  have : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  obtain ⟨⟨T, _, hT, hc⟩, db, _, hm⟩ := hY
  constructor
  · intro x
    obtain ⟨_, _, e, _, _, he, hg, _, _⟩ := hm x.val x.property
    rw [← Y.eq_orbitSpace hD.1 x.2 e hg]
    exact he
  · intro a
    obtain ⟨x, hx, g, hg⟩ := hc a
    exact ⟨⟨x, hT x hx⟩, Y.orbitMap x g, Subtype.ext hg.symm⟩

/-- The local and orbit hypotheses imply all the special orbital assertions,
including convergence for every allowed fixed central average. -/
theorem specialOrbitalReduction : SpecialOrbitalReductionStatement.{u} := by
  intro hSpace hMeasure hMap hFin hLog hLocal hSupp hOrbit hChar
    F _ _ G hG θ L D q M R P hq hθ hs dx hdx
  have hD := (hSpace hG D P hq).1
  have hR : dx.Regular := ((hMeasure hG D P hq).2 dx hdx).1
  obtain ⟨Y, hY⟩ := hdx
  let := dx.topology
  have := hG.isAffineHom
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  have : Smooth G.X.hom := hG.smooth
  let I := {x : WidePoints P.H // P.Admissible D x}
  let j : ∀ x : I, Y.Orbit x.1 → P.Space D := fun x => Y.orbitSpace hD.1 x.2
  obtain ⟨hj, hc⟩ := Enlargement.Inner.open_cover_of_measures hD hY
  have hp : IsProperMap (P.endpoint D) := by
    refine proper_on_charts (j := j) hj hc _ ?_ (hFin hG D P hq hθ hs hD Y)
    intro x
    obtain ⟨hclosed, hrange⟩ := hMap hG D P hq hθ hs hD Y x.1 x.2
    exact hclosed.isClosedEmbedding_subtypeVal.isProperMap.comp hrange
  obtain ⟨v, hv⟩ := hLog hG D P hq hθ hs hD
  have hprod : ∀ a, ∃! z, OrbitalSign.HasSign θ (P.endpoint D a) z := by
    intro a
    obtain ⟨hf, hr⟩ := hLocal hG D P hq hθ hs hD a
    exact OrbitalSign.existsUnique_hasSign_of_local hf hr (hSupp hG D P hq hθ hs hD a)
  have hsign : IsLocallyConstant (P.sign D) := by
    refine locallyConstant_on_charts (j := j) hj hc _ ?_
    intro x c d
    obtain ⟨hf, hr⟩ := hOrbit hG D P hq hθ hs hD Y x.1 x.2 c d
    exact OrbitalSign.value_eq_of_local_transport (hprod (j x c)) (hprod (j x d)) hf hr
  have hpair : ∀ κ : R.K, Continuous (P.pairing D κ) := by
    intro κ
    refine continuous_on_charts (j := j) hj hc _ ?_
    intro x
    have hquot : IsQuotientMap (Y.orbitMap x.1) := isQuotientMap_quotient_mk'
    exact hquot.continuous_iff.mpr (hChar hG D P hq hθ hs hD Y x.1 x.2 κ)
  have hg : dx.Geometry := ⟨hp, Kappa.proper_centre_mul hG hs hp v hv, hprod, hsign, hpair⟩
  exact ⟨hg, fun κ f hf => dx.good_of_regular_geometry hR hg κ f hf⟩

end Langlands.Stabilization.TwistedElliptic
