import Langlands.Stabilization.TwistedElliptic.KappaOrbitGeometry
import Langlands.Stabilization.TwistedElliptic.HomogeneousMeasureCharts
import Langlands.Stabilization.TwistedElliptic.AdelicFactors
import Langlands.Stabilization.TwistedElliptic.AmbientContinuity
import Langlands.GroupScheme.Derived.OpenCentralFactor
import Langlands.Global.AdelicCoverTorusProductNhdsProof

/-! # Character evaluation on the orbits of a connected enlargement -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology Filter Set
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic

universe u

/-- Test continuity on all left translates of a parametrized neighbourhood.
The compact pieces of the parameter space give a point at which every
translated function is continuous. -/
theorem continuous_of_mul_comp_of_range_mem_nhds
    {X G Y : Type*} [TopologicalSpace X] [SigmaCompactSpace X]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G] [BaireSpace G]
    [TopologicalSpace Y] (f : X → G) (hf : Continuous f) (hr : range f ∈ 𝓝 (1 : G))
    (a : G → Y) (ha : ∀ g : G, Continuous (fun x => a (g * f x))) : Continuous a := by
  have hc (n : ℕ) : IsClosed (f '' compactCovering X n) :=
    ((isCompact_compactCovering X n).image hf).isClosed
  obtain ⟨n, g, hg⟩ : ∃ n, (interior (f '' compactCovering X n)).Nonempty := by
    by_contra! he
    have hn (n : ℕ) : IsNowhereDense (f '' compactCovering X n) := by
      rw [IsNowhereDense, (hc n).closure_eq]
      exact he n
    have hu := interior_iUnion_eq_empty_of_isClosed_nat hc hn
    rw [← image_iUnion, iUnion_compactCovering, image_univ] at hu
    exact Set.nonempty_iff_ne_empty.mp ⟨1, mem_interior_iff_mem_nhds.mpr hr⟩ hu
  have hcont (b : G → Y) (hb : Continuous (b ∘ f)) : ContinuousAt b g := by
    intro U hU
    change b ⁻¹' U ∈ 𝓝 g
    obtain ⟨V, hVU, hV, hgV⟩ := mem_nhds_iff.mp hU
    have hK := (isCompact_compactCovering X n).inter_right
      (hV.preimage hb).isClosed_compl
    have hmiss : g ∈ (f '' (compactCovering X n ∩ ((b ∘ f) ⁻¹' V)ᶜ))ᶜ := by
      rintro ⟨x, ⟨_, hx⟩, rfl⟩
      exact hx hgV
    filter_upwards [mem_interior_iff_mem_nhds.mp hg,
      (hK.image hf).isClosed.isOpen_compl.mem_nhds hmiss] with y hy hy'
    obtain ⟨x, hx, rfl⟩ := hy
    apply hVU
    by_contra hn
    exact hy' ⟨x, ⟨hx, hn⟩, rfl⟩
  rw [continuous_iff_continuousAt]
  intro y
  let k := y * g⁻¹
  have hk : k⁻¹ * y = g := by simp [k, mul_assoc]
  have h : ContinuousAt (fun z => a (k * z)) (k⁻¹ * y) := by
    rw [hk]
    exact hcont _ (ha k)
  have hl : ContinuousAt (fun z => k⁻¹ * z) y := continuousAt_const.mul continuousAt_id
  simpa only [Function.comp_def, mul_inv_cancel_left] using h.comp hl

namespace AdelicPair

variable {F : Type u} [Field F] [NumberField F]
  {I G : GroupScheme (Spec (CommRingCat.of F))} {i : I ⟶ G}
  [Smooth I.X.hom] [IsAffineHom I.X.hom] {R : TorusResolution i} (P : AdelicPair R)

omit [NumberField F] in
/-- The simply connected derived cover of the original group also works
for the central enlargement. -/
theorem ambient_derivedCover : IsSimplyConnectedDerivedCover (R.dG ≫ P.j) R.πG := by
  have hc : IsClosedSubgroup (𝟙 P.H) := by
    change IsClosedImmersion (𝟙 P.H.X.left)
    infer_instance
  let Q : CentralFactor (𝟙 P.H) P.j :=
    ⟨P.j, Category.comp_id _, P.closedJ, hc, by
      intro U y
      obtain ⟨V, p, hf, hs, hl, w, g, hw, he⟩ := P.local_product U y
      refine ⟨V, p, hf, hs, hl, w, g ≫ P.j.hom.hom, P.central V hw, ⟨g, rfl⟩, ?_⟩
      change p ≫ y ≫ 𝟙 _ = _
      rwa [Category.comp_id]⟩
  have ho : IsOpenImmersion (𝟙 G.X.left) := inferInstance
  have h := Q.derivedCover P.reductive (e := 𝟙 G) ho R.coverG
  rw [Category.id_comp] at h
  exact h

variable {P} {y : WidePoints P.H}

/-- Varying the torus factor by an adelic point preserves the discrepancy. -/
def Factors.mulTorus (B : P.Factors y) (s : AdelicGroupPoints F P.T.toGrp) :
    P.Factors (y * extend P.H (AdelicGroupPoints.map F _ _ P.t s)) where
  X := B.X
  t := B.t * extend P.T.toGrp s
  point_eq := by
    rw [map_mul, ← mul_assoc, ← B.point_eq]
    congr 1
  k := B.k
  s := B.s
  k_cont := B.k_cont
  s_cont := B.s_cont
  discrepancy_eq := by
    intro σ
    rw [map_mul, action_extend, mul_inv_rev, mul_assoc, mul_inv_cancel_left]
    exact B.discrepancy_eq σ

/-- The class changes by the adelic edge of the image in the quotient torus. -/
theorem Factors.represents_mulTorus (B : P.Factors y) {z : R.AdelicH0}
    (h : B.Represents z) (s : AdelicGroupPoints F P.T.toGrp) :
    (B.mulTorus s).Represents (z * R.tori.adelicEdge (AdelicGroupPoints.map F _ _ P.v s)) := by
  obtain ⟨d, w, hdef, hm, rfl⟩ := h
  let v := AdelicGroupPoints.map F _ _ P.v s
  let E : R.tori.adelic.cycles := ⟨(1, 1, extend R.V.toGrp v), by
    have hv : ∀ σ, R.tori.adelic.γ σ (extend R.V.toGrp v) = extend R.V.toGrp v :=
      fun σ => action_extend R.V.toGrp σ v
    refine ⟨IsLocallyConstant.one, IsLocallyConstant.one, ?_, ?_, ?_⟩ <;> simp [hv]
    exact (one_mul _).symm⟩
  let D : R.tori.adelic.cycles := ⟨B.triple d w, hm⟩
  have ht : (B.mulTorus s).triple d w = (D * E).val := by
    change (d, w, wideMap P.v (B.t * extend P.T.toGrp s)) =
      (d * 1, w * 1, wideMap P.v B.t * extend R.V.toGrp v)
    rw [mul_one, mul_one, map_mul]
    have hv : wideMap P.v (extend P.T.toGrp s) = extend R.V.toGrp v := by
      rw [wideMap_apply, extend_eq_comp, extend_eq_comp, Category.assoc]
      rfl
    rw [hv]
  have hc : (B.mulTorus s).triple d w ∈ R.tori.adelic.cycles := ht.symm ▸ (D * E).property
  refine ⟨d, w, hdef, hc, ?_⟩
  change _ = R.tori.adelic.classOf D * R.tori.adelic.classOf E
  rw [← map_mul]
  exact congrArg R.tori.adelic.classOf (Subtype.ext ht)

variable (ha : R.Abelianization) (x : P.Rep)
    (b : AdelicGroupPoints F P.H → R.AdelicH0)
    (hb : ∀ g, ∃ c, P.Presents c (x.val * extend P.H g) ∧ R.HasAb c (b g))

include ha hb in
/-- The class function on an enlarged orbit transforms by the edge map
under right translation by the enlarged torus. -/
theorem orbit_mul_torus (g : AdelicGroupPoints F P.H) (s : AdelicGroupPoints F P.T.toGrp) :
    b (g * AdelicGroupPoints.map F _ _ P.t s) =
      b g * R.tori.adelicEdge (AdelicGroupPoints.map F _ _ P.v s) := by
  obtain ⟨c, hc, hz⟩ := hb g
  obtain ⟨c', hc', hz'⟩ := hb (g * AdelicGroupPoints.map F _ _ P.t s)
  rw [map_mul, ← mul_assoc] at hc'
  obtain ⟨⟨B⟩, hB⟩ := ha.1 P _ (P.invariant_mul_extend x.property g)
  obtain ⟨z, h⟩ := (hB B).1
  have he : b g = z := (ha.2.1 c).unique hz ⟨P, _, hc, B, h⟩
  rw [he]
  exact (ha.2.1 c').unique hz' ⟨P, _, hc', B.mulTorus s, B.represents_mulTorus h s⟩

include ha hb in
/-- Right translation by the simply connected cover leaves the class fixed. -/
theorem orbit_mul_cover (hc : P.Comparison) (g : AdelicGroupPoints F P.H)
    (X : AdelicGroupPoints F R.CG) :
    b (g * AdelicGroupPoints.map F _ _ P.ambientCover X) = b g := by
  let k := AdelicGroupPoints.map F _ _ (R.πG ≫ R.dG) X
  have hk : AdelicGroupPoints.map F _ _ P.ambientCover X = AdelicGroupPoints.map F _ _ P.j k := by
    simp only [k, ambientCover, AdelicGroupPoints.map_apply, affinePointsTarget_apply,
      Grp.comp_hom_hom, Category.assoc]
  rw [hk]
  obtain ⟨c, h, hz⟩ := hb g
  obtain ⟨c', h', hz'⟩ := hb (g * AdelicGroupPoints.map F _ _ P.j k)
  rw [map_mul, ← mul_assoc, P.extend_j] at h'
  obtain ⟨e, he⟩ := hc
  have eq : c' = c.translate k := e.injective (Subtype.ext
    (((he _ _).mpr h').trans ((he _ _).mpr
      (P.presents_translate h (AdelicCoset.isTranslate_translate c k))).symm))
  subst c'
  have hz₁ := ha.2.2.2.2 c _ k _ _ (AdelicCoset.isTranslate_translate c k) hz
    (R.hasAmbientAb_cover X)
  rw [map_one, mul_one] at hz₁
  exact (ha.2.1 _).unique hz' hz₁

include ha hb in
/-- The class map is continuous before evaluating a character. -/
theorem continuous_orbit_class (hc : P.Comparison) : Continuous b := by
  have hC := R.coverG.isSimplyConnectedCover.isSimplyConnected.isSemisimple.isConnectedReductive
  have : IsAffineHom R.CG.X.hom := hC.isAffineHom
  have : Smooth R.CG.X.hom := hC.smooth
  have : IsAffine R.CG.X.left := isAffine_of_isAffineHom R.CG.X.hom
  have : IsAffineHom P.H.X.hom := P.reductive.isAffineHom
  have : Smooth P.H.X.hom := P.reductive.smooth
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  have := SplittingAssembly.isAffine_of_isTorus P.T.toGrp P.maxT.1
  have := P.maxT.1.smooth
  let d := AdelicGroupPoints.map F _ _ P.ambientCover
  let t := AdelicGroupPoints.map F _ _ P.t
  let p := fun r : AdelicGroupPoints F R.CG × AdelicGroupPoints F P.T.toGrp => d r.1 * t r.2
  have hp : Continuous p := (d.continuous.comp continuous_fst).mul (t.continuous.comp continuous_snd)
  have hr : range p ∈ 𝓝 (1 : AdelicGroupPoints F P.H) := by
    filter_upwards [adelicCoverTorusProductNhds _ _ P.t P.ambient_derivedCover P.maxT] with g hg
    obtain ⟨X, s, hx⟩ := hg
    exact ⟨(X, s), hx⟩
  refine continuous_of_mul_comp_of_range_mem_nhds p hp hr b ?_
  intro g
  let v := AdelicGroupPoints.map F _ _ P.v
  have he : (fun r => b (g * p r)) =
      fun r => b g * R.tori.adelicEdge (v r.2) := by
    funext r
    change b (g * (d r.1 * t r.2)) = _
    rw [← mul_assoc, orbit_mul_torus ha x b hb, orbit_mul_cover ha x b hb hc]
  rw [he]
  exact continuous_const.mul
    (R.tori.continuous_adelicEdge.comp (v.continuous.comp continuous_snd))

end AdelicPair

/-- Evaluation of a global character varies continuously along every orbit
of the connected enlargement. -/
theorem adelicOrbitPairing : AdelicOrbitPairingStatement.{u} := by
  intro F _ _ G hG θ p _ R ha P hc x κ b hb
  exact κ.continuous.comp (R.tori.continuous_projection_onH0.comp
    (AdelicPair.continuous_orbit_class ha x b hb hc))

end Langlands.Stabilization.TwistedElliptic
