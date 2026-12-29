import Langlands.Stabilization.TwistedElliptic.InnerTransportLocal
import Langlands.Stabilization.TwistedElliptic.InnerMatchedAlgebra
import Langlands.Stabilization.TwistedElliptic.TraceDensityScalarExtension

/-! # Preservation of the local normalization by outside comparisons -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter TensorProduct
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic TraceDensity

universe u v w

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

namespace TraceDensity

theorem LocalRatio.transfer {B C : Type v} [Group B] [TopologicalSpace B]
    [Group C] [TopologicalSpace C] {K : Type u} [NontriviallyNormedField K]
    {S : Subgroup B} {T : Subgroup C} {n : ℕ}
    {M : B → Matrix (Fin n) (Fin n) K} {N : C → Matrix (Fin n) (Fin n) K}
    {mult U V a} (h : LocalRatio S T M N mult U V a)
    (f : S ≃ₜ* T) {R : Type w} [CommRing R] {j : K →+* R} (hj : Function.Injective j)
    (hM : ConjugateOver j (fun g : S => M g.val) (fun g => N (f g).val)) :
    ∃ W, LocalRatio S T M N mult U W 1 ∧
      ∀ r, (Subtype.val : T → C) ⁻¹' W r = f '' ((Subtype.val : S → B) ⁻¹' U r) := by
  have : Nontrivial R := hj.nontrivial
  let := j.toAlgebra
  obtain ⟨d, c, _, hc, _, rfl, _, _⟩ := h
  obtain ⟨A, hA⟩ := hM
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one K (one_ne_zero : (1 : R) ≠ 0)
  let e := c.transfer f A hA l hl
  have hg : e.gram = c.gram := c.transfer_gram f A hA l hl
  refine ⟨e.tube {1}, ⟨d, c, e, hc, by rwa [hg], rfl, rfl, ?_⟩, c.transfer_tube f A hA l hl⟩
  have hd : e.density mult = c.density mult := by rw [Chart.density, Chart.density, hg]
  rw [hd, div_self (c.density_pos mult hc).ne']

theorem image_mass_of_ratio_one {B C : Type v} [Group B] [TopologicalSpace B]
    [MeasurableSpace B] [BorelSpace B] [IsTopologicalGroup B]
    [Group C] [TopologicalSpace C] [MeasurableSpace C] [BorelSpace C]
    [IsTopologicalGroup C] [T2Space C] [LocallyCompactSpace C] [SecondCountableTopology C]
    (f : B ≃ₜ* C) (m : Measure B) (n : Measure C) [m.IsHaarMeasure] [n.IsHaarMeasure]
    (U : ℝ → Set B)
    (h : Tendsto (fun r => (m (U r)).toReal / (n (f '' U r)).toReal) (𝓝[>] 0) (𝓝 1)) :
    ∀ A, (m A).toReal = (n (f '' A)).toReal := by
  let c := Measure.haarScalarFactor (m.map f) n
  have he : m.map f = c • n := Measure.isMulLeftInvariant_eq_smul _ _
  have hm : MeasurableEmbedding f := f.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have hs (A) : (m A).toReal = (c : ℝ) * (n (f '' A)).toReal := by
    rw [← Set.preimage_image_eq A f.injective, ← hm.map_apply, he, Measure.smul_apply,
      ENNReal.toReal_smul, NNReal.smul_def, smul_eq_mul, Set.preimage_image_eq A f.injective]
  have ht : Tendsto (fun _ : ℝ => (c : ℝ)) (𝓝[>] 0) (𝓝 1) := by
    apply h.congr'
    filter_upwards [h.eventually (isOpen_ne.mem_nhds (one_ne_zero : (1 : ℝ) ≠ 0))] with r hr
    have hn : (n (f '' U r)).toReal ≠ 0 := by
      intro he'
      apply hr
      rw [he', div_zero]
    rw [hs, mul_div_cancel_right₀ _ hn]
  have hc : (c : ℝ) = 1 := tendsto_nhds_unique tendsto_const_nhds ht
  intro A
  rw [hs, hc, one_mul]

theorem RatioAt.transfer {F : Type u} [Field F] [NumberField F]
    {H J : GroupScheme (Spec (CommRingCat.of F))} {S : Subgroup (AdelicGroupPoints F H)}
    {T : Subgroup (AdelicGroupPoints F J)} {p : Place F}
    {n : ℕ} {ρ : MatrixRepresentation H (Fin n)} {τ : MatrixRepresentation J (Fin n)}
    {U V a} (h : RatioAt S T ρ τ U V a p) (f : atOnly S p ≃ₜ* atOnly T p)
    {R : Type w} [CommRing R] {j : placeCompletion F p →+* R} (hj : Function.Injective j)
    (hc : ConjugateOver j
      (fun g : atOnly S p => (ρ.affineMatrix (CommAlgCat.of F (placeCompletion F p))
        (AdelicGroupPoints.atPlace F H p g.val)).val)
      (fun g => (τ.affineMatrix (CommAlgCat.of F (placeCompletion F p))
        (AdelicGroupPoints.atPlace F J p (f g).val)).val)) :
    ∃ W, RatioAt S T ρ τ U W 1 p ∧
      ∀ r, Subtype.val ⁻¹' W r = f '' (Subtype.val ⁻¹' U r) := by
  cases p with
  | inl w =>
    let : NontriviallyNormedField w.Completion :=
      Langlands.AlgebraicGeometry.PointTopology.infiniteCompletionNontriviallyNormedField w
    exact LocalRatio.transfer (K := w.Completion) h f hj hc
  | inr v =>
    let : NontriviallyNormedField (FiniteCompletion F v) :=
      Valued.toNontriviallyNormedField (FiniteCompletion F v) (WithZero (Multiplicative ℤ))
    exact LocalRatio.transfer (K := FiniteCompletion F v) h f hj hc

theorem ConjugateOver.restrict {X Y B C : Type v} {k : Type u} [CommRing k]
    {R : Type w} [CommRing R] {j : k →+* R} {n : ℕ}
    (M : B → Matrix (Fin n) (Fin n) k) (N : C → Matrix (Fin n) (Fin n) k)
    (a : X → B) (b : X → C) (c : Y → B) (d : Y → C) (i : Y → X)
    (ha : ∀ y, c y = a (i y)) (hb : ∀ y, d y = b (i y))
    (hc : ConjugateOver j (fun x => M (a x)) (fun x => N (b x))) :
    ConjugateOver j (fun y => M (c y)) (fun y => N (d y)) := by
  obtain ⟨A, hA⟩ := hc
  refine ⟨A, fun y => ?_⟩
  dsimp only
  rw [ha, hb]
  exact hA (i y)

theorem OutsideEquiv.conjugate_single {F : Type u} [Field F] [NumberField F]
    {H J : GroupScheme (Spec (CommRingCat.of F))} {S : Subgroup (AdelicGroupPoints F H)}
    {T : Subgroup (AdelicGroupPoints F J)} {p : Place F} {s : Finset (Place F)}
    (f : OutsideEquiv S T s) (hp : p ∉ s)
    {k : Type u} [CommRing k] {R : Type w} [CommRing R] {j : k →+* R} {n : ℕ}
    (M : AdelicGroupPoints F H → Matrix (Fin n) (Fin n) k)
    (N : AdelicGroupPoints F J → Matrix (Fin n) (Fin n) k)
    (hc : ConjugateOver j (fun g : outside S s => M g.val) (fun g => N (f.equiv g).val)) :
    ConjugateOver j (fun g : atOnly S p => M g.val) (fun g => N (f.single hp g).val) :=
  ConjugateOver.restrict M N (fun g : outside S s => g.val) (fun g => (f.equiv g).val)
    (fun g : atOnly S p => g.val) (fun g => (f.single hp g).val)
    (Subgroup.inclusion (atOnly_le_outside hp))
    (fun g => (Subgroup.coe_inclusion (atOnly_le_outside hp) g).symm) (f.single_val hp) hc

end TraceDensity

namespace Enlargement.Inner

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R} {D : TwistedInnerForm θ L} {Y : P.Inner D} {x : WidePoints P.H}

theorem OutsideMap.ratio_one {s : Finset (Place F)}
    {e : outside (Y.stabilizer x) s ≃ₜ outside (adelicImage P.i) s}
    (he : Y.OutsideMap x s e) {p : Place F} (hp : p ∉ s)
    {n : ℕ} {ρ : MatrixRepresentation Y.B (Fin n)} {τ : MatrixRepresentation P.H (Fin n)}
    (hm : Y.Matched ρ τ) {U V a}
    (h : RatioAt (Y.stabilizer x) (adelicImage P.i) ρ τ U V a p) :
    ∃ W, RatioAt (Y.stabilizer x) (adelicImage P.i) ρ τ U W 1 p ∧
      ∀ r, Subtype.val ⁻¹' W r = he.comparison.single hp '' (Subtype.val ⁻¹' U r) := by
  let j : placeCompletion F p →ₐ[F] AlgebraicClosure F ⊗[F] (placeCompletion F p) :=
    Algebra.TensorProduct.includeRight
  have hj : Function.Injective j.toRingHom :=
    Algebra.TensorProduct.includeRight_injective (algebraMap F (AlgebraicClosure F)).injective
  let U₁ := fun g => (ρ.affineMatrix (CommAlgCat.of F (placeCompletion F p))
    (AdelicGroupPoints.atPlace F Y.B p g)).val
  let V₁ := fun g => (τ.affineMatrix (CommAlgCat.of F (placeCompletion F p))
    (AdelicGroupPoints.atPlace F P.H p g)).val
  exact h.transfer (he.comparison.single hp) hj
    (he.comparison.conjugate_single hp U₁ V₁ (hm.conjugate_at_place he p))

/-- A chart comparison at every place and agreement with all trace ratios
already force preservation under every outside comparison. -/
def LocalNormalization.ofCompare
    (source : ∀ p, Measure (atOnly (Y.stabilizer x) p))
    (target : ∀ p, Measure (atOnly (adelicImage P.i) p))
    [hs : ∀ p, (source p).IsHaarMeasure] [ht : ∀ p, (target p).IsHaarMeasure]
    (charts : ∀ {n : ℕ} {ρ : MatrixRepresentation Y.B (Fin n)} {τ : MatrixRepresentation P.H (Fin n)},
      Y.Matched ρ τ → ∀ p : Place F, ∃ U V a,
        RatioAt (Y.stabilizer x) (adelicImage P.i) ρ τ U V a p)
    (compare : ∀ {n : ℕ} {ρ : MatrixRepresentation Y.B (Fin n)} {τ : MatrixRepresentation P.H (Fin n)},
      Y.Matched ρ τ → ∀ (p : Place F) (U V a),
        RatioAt (Y.stabilizer x) (adelicImage P.i) ρ τ U V a p →
        Tendsto (fun r => sliceMass source p (U r) / sliceMass target p (V r)) (𝓝[>] 0) (𝓝 a)) :
    Y.LocalNormalization x where
  source := source
  target := target
  source_haar := hs
  target_haar := ht
  compare := compare
  preserve := by
    intro s e he p hp
    have := P.reductive.isAffineHom
    have := P.connected.isAffineHom
    have := Y.reductive.isAffineHom
    have : IsAffine P.H.X.left := isAffine_of_isAffineHom P.H.X.hom
    have : IsAffine P.I.X.left := isAffine_of_isAffineHom P.I.X.hom
    have : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
    have := P.reductive.smooth
    have : IsClosedImmersion P.i.hom.hom.left := P.closedI
    have ht' : IsClosed (adelicImage P.i : Set (AdelicGroupPoints F P.H)) :=
      (AdelicGroupPoints.isClosedEmbedding_map F P.I P.H P.i).isClosed_range
    have := AdelicGroupPoints.secondCountableTopology F P.H
    have : LocallyCompactSpace (atOnly (adelicImage P.i) p) :=
      (isClosed_atOnly ht' p).locallyCompactSpace
    have : SecondCountableTopology (atOnly (adelicImage P.i) p) :=
      (isClosed_atOnly ht' p).isClosedEmbedding_subtypeVal.isInducing.secondCountableTopology
    obtain ⟨n, ρ, τ, hm⟩ := innerMatched D P Y
    obtain ⟨U, V, a, h⟩ := charts hm p
    obtain ⟨W, hw, hf⟩ := he.ratio_one hp hm h
    apply image_mass_of_ratio_one (he.comparison.single hp) (source p) (target p)
      (fun r => Subtype.val ⁻¹' U r)
    simpa only [sliceMass, hf] using compare hm p U W 1 hw

end Enlargement.Inner
end Langlands.Stabilization.TwistedElliptic
