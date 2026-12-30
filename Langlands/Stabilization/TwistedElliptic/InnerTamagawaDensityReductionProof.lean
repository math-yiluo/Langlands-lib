import Langlands.Stabilization.TwistedElliptic.ConnectedTraceProduct
import Langlands.Stabilization.TwistedElliptic.InnerLocalPreservation
import Langlands.Stabilization.TwistedElliptic.InnerTransportReductionProof
import Langlands.Stabilization.TwistedElliptic.InnerFormPinning
import Langlands.Stabilization.TwistedElliptic.StripCovolume
import Langlands.GroupScheme.Reductive.FieldExtensionProof
import Langlands.AlgebraicGeometry.SmoothReducedProof

/-! # From normalized trace products to inner stabilizer measures -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter TensorProduct
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic TraceDensity GaloisPointComparison

universe u v w

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

namespace TraceDensity

variable {F : Type u} [Field F] [NumberField F]
  {A G H J : GroupScheme (Spec (CommRingCat.of F))}

section Characters

private theorem character_ext {K : Type u} [Field K] [IsAlgClosed K]
    {B : GroupScheme (Spec (CommRingCat.of K))} (hB : IsConnectedReductive B)
    {χ ψ : rationalCharacters B}
    (h : ∀ x : rationalPoints B, rationalCharacterEval χ x = rationalCharacterEval ψ x) :
    χ = ψ := by
  have := hB.smooth
  have : IsReduced B.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field K _ B.X.hom
  have : IsAffineHom (Gm (Spec (CommRingCat.of K))).toGrp.X.hom := isSplitTorus_gm.isAffineHom
  apply Additive.toMul.injective
  apply Grp.hom_ext
  apply hom_ext_rationalPoints
  intro x
  exact (Gm.affinePointsEquiv (𝟙 _)).injective (h x)

omit [NumberField F] in
theorem SameCharacters.refl (G : GroupScheme (Spec (CommRingCat.of F))) :
    SameCharacters G G := ⟨AddEquiv.refl _, fun _ _ => rfl⟩

private def pullbackCharacters {K : Type u} [Field K]
    {B C : GroupScheme (Spec (CommRingCat.of K))} (f : B ≅ C) :
    rationalCharacters C ≃+ rationalCharacters B :=
    { toFun := characterRestrict f.hom
      invFun := characterRestrict f.inv
      left_inv := fun χ => by
        rw [← AddMonoidHom.comp_apply, ← characterRestrict_comp, Iso.inv_hom_id,
          characterRestrict_id, AddMonoidHom.id_apply]
      right_inv := fun χ => by
        rw [← AddMonoidHom.comp_apply, ← characterRestrict_comp, Iso.hom_inv_id,
          characterRestrict_id, AddMonoidHom.id_apply]
      map_add' := map_add _ }

private theorem eval_conjugate {K : Type u} [Field K]
    {B : GroupScheme (Spec (CommRingCat.of K))} (χ : rationalCharacters B)
    (y z : rationalPoints B) : rationalCharacterEval χ (y * z * y⁻¹) =
      rationalCharacterEval χ z := by
  rw [map_mul, map_mul, map_inv, mul_comm (rationalCharacterEval χ y) _, mul_assoc,
    mul_inv_cancel, mul_one]

private theorem restrict_conjugate {K : Type u} [Field K]
    {B C : GroupScheme (Spec (CommRingCat.of K))} (f : B ⟶ C)
    (χ ψ : rationalCharacters C) (θ : rationalCharacters B) (a : Kˣ → Kˣ)
    (x x' : rationalPoints B) (y z : rationalPoints C)
    (h : rationalPoints.map f x' = y * z * y⁻¹)
    (hχ : rationalCharacterEval ψ z = a (rationalCharacterEval χ (rationalPoints.map f x)))
    (hθ : rationalCharacterEval θ x' = a (rationalCharacterEval (characterRestrict f χ) x)) :
    rationalCharacterEval (characterRestrict f ψ) x' = rationalCharacterEval θ x' := by
  rw [hθ, rationalCharacterEval_characterRestrict, rationalCharacterEval_characterRestrict,
    h, eval_conjugate, hχ]

omit [NumberField F] in
private theorem eval_transport (G : GroupScheme (Spec (CommRingCat.of F)))
    (σ : Gal F) (χ ψ : rationalCharacters (overClosure G))
    (h : rationalCharacters.galoisRepresentation F (AlgebraicClosure F) G σ χ = ψ)
    (x : rationalPoints (overClosure G)) :
    rationalCharacterEval ψ (rationalConjugate F (AlgebraicClosure F) G σ x) =
      Units.map σ.toMonoidHom (rationalCharacterEval χ x) :=
  rationalCharacterEval_rationalConjugate_of_eq F (AlgebraicClosure F) G σ ψ χ h x

omit [NumberField F] in
private theorem pullback_transport (hA : IsConnectedReductive A)
    (f : overClosure A ≅ overClosure G)
    (hf : ∀ σ : Gal F, ∃ k : Geom G, ∀ x : Geom A,
      geomIso f (σ • x) = k * (σ • geomIso f x) * k⁻¹)
    (σ : Gal F) (χ ψ : rationalCharacters (overClosure G))
    (θ : rationalCharacters (overClosure A))
    (hψ : rationalCharacters.galoisRepresentation F (AlgebraicClosure F) G σ χ = ψ)
    (hθ : rationalCharacters.galoisRepresentation F (AlgebraicClosure F) A σ
      (pullbackCharacters f χ) = θ) : pullbackCharacters f ψ = θ := by
  choose k hk using hf
  have ha : IsConnectedReductive (overClosure A) :=
    connectedReductiveFieldExtensionStatement F (AlgebraicClosure F) A hA
  apply character_ext ha
  intro y
  obtain ⟨x, rfl⟩ := (rationalConjugate F (AlgebraicClosure F) A σ).surjective y
  have he := PinnedTwist.group_descent_on_points f k hk σ x
  exact restrict_conjugate (B := overClosure A) (C := overClosure G) f.hom χ ψ θ (Units.map σ.toMonoidHom) x _
    ((geomEquiv G).symm (k σ)) _ he
    (eval_transport G σ χ ψ hψ
      (rationalPoints.map f.hom x))
    (eval_transport A σ
      (pullbackCharacters f χ) θ hθ x)

omit [NumberField F] in
/-- Pulling back characters removes the inner discrepancy at every Galois element. -/
theorem sameCharacters_of_inner (hA : IsConnectedReductive A) (f : overClosure A ≅ overClosure G)
    (hf : ∀ σ : Gal F, ∃ k : Geom G, ∀ x : Geom A,
      geomIso f (σ • x) = k * (σ • geomIso f x) * k⁻¹) : SameCharacters G A := by
  refine ⟨pullbackCharacters f, fun σ χ => ?_⟩
  exact pullback_transport hA f hf σ χ _ _ rfl rfl

end Characters

section Local

variable {B C : Type v} [Group B] [TopologicalSpace B] [MeasurableSpace B]
  [Group C] [TopologicalSpace C] [MeasurableSpace C]
  {K : Type u} [NontriviallyNormedField K] {n : ℕ}
  {S : Subgroup B} {T : Subgroup C} {M : B → Matrix (Fin n) (Fin n) K}
  {N : C → Matrix (Fin n) (Fin n) K} {mult : ℕ} {vol : ℕ → ℝ → ℝ}
  {m : Measure S} {l : Measure T}

theorem LocalTraceMeasure.ratio (h : LocalTraceMeasure S M mult vol m)
    (h' : LocalTraceMeasure T N mult vol l) {U V a} (hr : LocalRatio S T M N mult U V a) :
    Tendsto (fun r => (m (Subtype.val ⁻¹' U r)).toReal / (l (Subtype.val ⁻¹' V r)).toReal)
      (𝓝[>] 0) (𝓝 a) := by
  obtain ⟨d, c, e, hc, he, rfl, rfl, rfl⟩ := hr
  have hp := (e.density_pos mult he).ne'
  have ht := h'.2 d e he
  refine ((h.2 d c hc).div ht hp).congr' ?_
  filter_upwards [ht.eventually (isOpen_ne.mem_nhds hp)] with r hne
  have hv : vol d r ≠ 0 := by
    intro hz
    apply hne
    rw [hz, div_zero]
  exact div_div_div_cancel_right₀ hv _ _

/-- A conjugacy after extending coefficients gives a test of ratio one
    by transporting one nonsingular chart. -/
theorem LocalTraceMeasure.conjugate (h : LocalTraceMeasure S M mult vol m)
    (h' : LocalTraceMeasure T N mult vol l) (f : S ≃ₜ* T)
    {R : Type w} [CommRing R] {j : K →+* R} (hj : Function.Injective j)
    (hm : ConjugateOver j (fun g : S => M g.val) (fun g => N (f g).val)) :
    ∃ U : ℝ → Set S, Tendsto (fun r => (m (U r)).toReal / (l (f '' U r)).toReal)
      (𝓝[>] 0) (𝓝 1) := by
  have : Nontrivial R := hj.nontrivial
  let := j.toAlgebra
  obtain ⟨d, c, hc⟩ := h.1
  obtain ⟨P, hP⟩ := hm
  obtain ⟨z, hz⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : R) ≠ 0)
  let e := c.transfer f P hP z hz
  have hg : e.gram = c.gram := c.transfer_gram f P hP z hz
  have hr : LocalRatio S T M N mult (c.tube {1}) (e.tube {1}) 1 := by
    refine ⟨d, c, e, hc, by rwa [hg], rfl, rfl, ?_⟩
    have hd : e.density mult = c.density mult := by rw [Chart.density, Chart.density, hg]
    rw [hd, div_self (c.density_pos mult hc).ne']
  refine ⟨fun r => Subtype.val ⁻¹' c.tube {1} r, (h.ratio h' hr).congr fun r => ?_⟩
  exact congrArg (fun A => (m (Subtype.val ⁻¹' c.tube {1} r)).toReal / (l A).toReal)
    (c.transfer_tube f P hP z hz r)

end Local

section Places

variable {S : Subgroup (AdelicGroupPoints F H)} {T : Subgroup (AdelicGroupPoints F J)}
  {dm : ∀ p, Measure (atOnly S p)} {dn : ∀ p, Measure (atOnly T p)}
  {vol : Place F → ℕ → ℝ → ℝ} {n : ℕ} {ρ : MatrixRepresentation H (Fin n)}
  {τ : MatrixRepresentation J (Fin n)} {p : Place F}

theorem TraceMeasureAt.ratio (h : TraceMeasureAt S ρ vol dm p)
    (h' : TraceMeasureAt T τ vol dn p) {U V a} (hr : RatioAt S T ρ τ U V a p) :
    Tendsto (fun r => sliceMass dm p (U r) / sliceMass dn p (V r)) (𝓝[>] 0) (𝓝 a) := by
  cases p with
  | inl w =>
    let : NontriviallyNormedField w.Completion :=
      Langlands.AlgebraicGeometry.PointTopology.infiniteCompletionNontriviallyNormedField w
    exact LocalTraceMeasure.ratio (K := w.Completion) h h' hr
  | inr v =>
    let : NontriviallyNormedField (FiniteCompletion F v) :=
      Valued.toNontriviallyNormedField (FiniteCompletion F v) (WithZero (Multiplicative ℤ))
    exact LocalTraceMeasure.ratio (K := FiniteCompletion F v) h h' hr

theorem TraceMeasureAt.conjugate (h : TraceMeasureAt S ρ vol dm p)
    (h' : TraceMeasureAt T τ vol dn p) (f : atOnly S p ≃ₜ* atOnly T p)
    {R : Type w} [CommRing R] {j : placeCompletion F p →+* R} (hj : Function.Injective j)
    (hc : ConjugateOver j
      (fun g : atOnly S p => (ρ.affineMatrix (CommAlgCat.of F (placeCompletion F p))
        (AdelicGroupPoints.atPlace F H p g.val)).val)
      (fun g => (τ.affineMatrix (CommAlgCat.of F (placeCompletion F p))
        (AdelicGroupPoints.atPlace F J p (f g).val)).val)) :
    ∃ U : ℝ → Set (atOnly S p),
      Tendsto (fun r => (dm p (U r)).toReal / (dn p (f '' U r)).toReal) (𝓝[>] 0) (𝓝 1) := by
  cases p with
  | inl w =>
    let : NontriviallyNormedField w.Completion :=
      Langlands.AlgebraicGeometry.PointTopology.infiniteCompletionNontriviallyNormedField w
    exact LocalTraceMeasure.conjugate (K := w.Completion) h h' f hj hc
  | inr v =>
    let : NontriviallyNormedField (FiniteCompletion F v) :=
      Valued.toNontriviallyNormedField (FiniteCompletion F v) (WithZero (Multiplicative ℤ))
    exact LocalTraceMeasure.conjugate (K := FiniteCompletion F v) h h' f hj hc

end Places

/-- Restrict the outside comparison until the two normalized masses both tend to one. -/
theorem BoxMeasures.UnitLimit.scales [IsAffine H.X.left] [IsAffine J.X.left]
    [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
    {S : Subgroup (AdelicGroupPoints F H)} {T : Subgroup (AdelicGroupPoints F J)}
    {m : Measure S} {n : Measure T}
    {dm : ∀ p, Measure (atOnly S p)} {dn : ∀ p, Measure (atOnly T p)}
    {b : BoxMeasures m dm} {d : BoxMeasures n dn} {s : Finset (Place F)}
    {e : OutsideEquiv S T s} (h : b.UnitLimit) (h' : d.UnitLimit)
    (he : e.PreservesSlices dm dn) : b.Scales d e.equiv 1 := by
  obtain ⟨c, _, hc⟩ := b.exists_scales d e.equiv
  obtain ⟨C, hcpt, hnhds, hC⟩ := h
  obtain ⟨D, hdpt, hnhds', hD⟩ := h'
  have hl : Tendsto (fun t => (b.away t (Subtype.val ⁻¹' C)).toReal) atTop (𝓝 (c * 1)) := by
    refine (hD.const_mul c).congr' ?_
    filter_upwards [eventually_ge_atTop s,
      e.eventually_image b.closed d.closed hcpt hnhds hdpt hnhds'] with t hst hi
    have ht := hc.restrict he hst (Subtype.val ⁻¹' C)
    rw [hi hst] at ht
    exact ht.symm
  rw [mul_one] at hl
  rwa [tendsto_nhds_unique hl hC] at hc

end TraceDensity

namespace Enlargement.Inner.TransportTest

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R} {D : TwistedInnerForm θ L} {Y : P.Inner D} {x : WidePoints P.H}
  (t : Y.TransportTest x) {vol : Place F → ℕ → ℝ → ℝ}

/-- Away from the exceptional set, the matched trace normalizations identify
    the two Haar measures on each one-place subgroup. -/
theorem preserves_of_trace
    {m : Measure (Y.stabilizer x)} {n : Measure (adelicImage P.i)}
    {dm : ∀ p, Measure (atOnly (Y.stabilizer x) p)} {dn : ∀ p, Measure (atOnly (adelicImage P.i) p)}
    (b : BoxMeasures m dm) (d : BoxMeasures n dn)
    (hs : ∀ p, TraceMeasureAt (Y.stabilizer x) t.ρ vol dm p)
    (ht : ∀ p, TraceMeasureAt (adelicImage P.i) t.τ vol dn p) :
    t.away.comparison.PreservesSlices dm dn := by
  intro p hp
  have := P.reductive.isAffineHom
  have := Y.reductive.isAffineHom
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  have : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  have := P.reductive.smooth
  have := AdelicGroupPoints.secondCountableTopology F P.H
  have : LocallyCompactSpace (atOnly (adelicImage P.i) p) :=
    (isClosed_atOnly d.closed p).locallyCompactSpace
  have : SecondCountableTopology (atOnly (adelicImage P.i) p) :=
    (isClosed_atOnly d.closed p).isClosedEmbedding_subtypeVal.isInducing.secondCountableTopology
  have := b.slice_haar p
  have := d.slice_haar p
  let j : placeCompletion F p →ₐ[F] AlgebraicClosure F ⊗[F] (placeCompletion F p) :=
    Algebra.TensorProduct.includeRight
  have hj : Function.Injective j.toRingHom :=
    Algebra.TensorProduct.includeRight_injective (algebraMap F (AlgebraicClosure F)).injective
  let U₁ := fun g => (t.ρ.affineMatrix (CommAlgCat.of F (placeCompletion F p))
    (AdelicGroupPoints.atPlace F Y.B p g)).val
  let V₁ := fun g => (t.τ.affineMatrix (CommAlgCat.of F (placeCompletion F p))
    (AdelicGroupPoints.atPlace F P.H p g)).val
  obtain ⟨U, hU⟩ := (hs p).conjugate (ht p) (t.away.comparison.single hp) hj
    (t.away.comparison.conjugate_single hp U₁ V₁ (t.matched.conjugate_at_place t.away p))
  exact image_mass_of_ratio_one (t.away.comparison.single hp) (dm p) (dn p) U hU

/-- A normalized product on each side gives the prescribed limit on every test box. -/
theorem limit_of_trace_products {ν₀ : AdelicMeasure Y.B} {di : AdelicMeasure P.I}
    (hs : IsTraceProduct (Y.stabilizer x) t.ρ vol ν₀)
    (ht : IsTraceProduct (adelicImage P.i) t.τ vol (di.map (AdelicGroupPoints.map F P.I P.H P.i))) :
    ∃ m : Measure (Y.stabilizer x), m.IsHaarMeasure ∧ m.map Subtype.val = ν₀ ∧
      t.HasLimit m di t.factor := by
  have := Y.reductive.isAffineHom
  have := P.reductive.isAffineHom
  have : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
  have := Y.reductive.smooth
  have := P.reductive.smooth
  obtain ⟨m, dm, b, hm, hμ, hdm, hb⟩ := hs
  obtain ⟨n, dn, d, _, hdi, hdn, hd⟩ := ht
  have he := hb.scales hd (t.preserves_of_trace b d hdm hdn)
  refine ⟨m, hm, hμ, fun C hC hc => ?_⟩
  have hl := he.tendsto_box_ratio hC hc t.U t.V t.a
    (fun p hp r => ((t.ratios p hp).subsets r).1) (fun p hp r => ((t.ratios p hp).subsets r).2)
    (fun p hp => (hdm p).ratio (hdn p) (t.ratios p hp))
  rw [hdi, one_mul] at hl
  exact hl

end Enlargement.Inner.TransportTest

/-- A common product normalization for a given character lattice suffices for
    the diagonal comparison of inner stabilizers. -/
theorem innerTamagawaDensityReduction : InnerTamagawaDensityReductionStatement.{u} := by
  intro h F _ _ G _ θ L D q M R P _ Y w _ A hA a ha hbase da di v u hcv hv hcu hu m t hm hlim
  obtain ⟨vol, hvol⟩ := h P.connected
  obtain ⟨f, _, hf⟩ := hbase.2
  obtain ⟨da', hcv', hs⟩ := hvol hA (sameCharacters_of_inner hA f hf) v hcv.2.1 hv
    Y.reductive a ha t.n t.ρ t.matched.1
  obtain ⟨di', hcu', ht⟩ := hvol P.connected (SameCharacters.refl _) u hcu.2.1 hu
    P.reductive P.i P.closedI t.n t.τ t.matched.2.1
  have ha' := (connected_existsUnique_isCovolume hA hcv.2.1).unique hcv' hcv
  have hi' := (connected_existsUnique_isCovolume P.connected hcu.2.1).unique hcu' hcu
  rw [ha', ← hbase.1] at hs
  rw [hi'] at ht
  obtain ⟨m', hm', hmmap, hlim'⟩ := t.limit_of_trace_products hs ht
  rw [t.eq_of_limit (innerStabilizerClosed D P Y _) hlim hlim'] at hmmap
  exact hmmap

end Langlands.Stabilization.TwistedElliptic
