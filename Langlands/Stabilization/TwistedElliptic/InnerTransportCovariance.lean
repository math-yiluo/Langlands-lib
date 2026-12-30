import Langlands.Stabilization.TwistedElliptic.InnerMeasure
import Langlands.Stabilization.TwistedElliptic.TraceDensityConjugation
import Langlands.Analysis.Local.QuotientMeasureEquiv

/-! # Transport of the special stabilizer measure between orbit representatives -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

open GroupScheme Global

universe u v

variable {B C : Type v} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
  [Group C] [TopologicalSpace C]
  {K : Type u} [NontriviallyNormedField K] {n d : ℕ}

/-- Restriction of conjugation between corresponding subgroups. -/
def conjugateBetween (S : Subgroup B) {S' : Subgroup B} (g : B)
    (hg : ∀ z, g * z * g⁻¹ ∈ S' ↔ z ∈ S) : S ≃ₜ S' where
  toFun z := ⟨g * z.val * g⁻¹, (hg _).2 z.property⟩
  invFun z := ⟨g⁻¹ * z.val * g, (hg _).1 (by simp [mul_assoc])⟩
  left_inv z := Subtype.ext (by change g⁻¹ * (g * z.val * g⁻¹) * g = z.val; group)
  right_inv z := Subtype.ext (by change g * (g⁻¹ * z.val * g) * g⁻¹ = z.val; group)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

namespace Chart

variable {S S' : Subgroup B} {M : B → Matrix (Fin n) (Fin n) K} (c : Chart S M d)
  (g : B) (hg : ∀ z, g * z * g⁻¹ ∈ S' ↔ z ∈ S)
  (A : (Matrix (Fin n) (Fin n) K)ˣ)
  (hA : ∀ z, M (g * z * g⁻¹) = A.val * M z * (A⁻¹).val)

/-- Conjugate the parameter map and apply the same matrix conjugation to its derivative. -/
def conjugateTo : Chart S' M d where
  param x := conjugateBetween S g hg (c.param x)
  origin := by rw [c.origin]; exact Subtype.ext (show g * 1 * g⁻¹ = 1 by simp)
  radius := c.radius
  positive := c.positive
  chart := (conjugateBetween S g hg).isOpenEmbedding.comp c.chart
  deriv i j := ∑ k, (A⁻¹).val k j • ∑ l, A.val i l • c.deriv l k
  strict i j := by
    change HasStrictFDerivAt (fun x => M (g * (c.param x : B) * g⁻¹) i j) _ 0
    simp only [hA, Matrix.mul_apply]
    exact HasStrictFDerivAt.fun_sum fun k _ =>
      (HasStrictFDerivAt.fun_sum fun l _ => (c.strict l k).const_mul (A.val i l)).mul_const
        ((A⁻¹).val k j)

theorem conjugateTo_tangent (i : Fin d) :
    (c.conjugateTo g hg A hA).tangent i = A.val * c.tangent i * (A⁻¹).val := by
  ext a b
  simp only [tangent, conjugateTo, Matrix.of_apply, Matrix.mul_apply, sum_apply,
    smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem conjugateTo_gram : (c.conjugateTo g hg A hA).gram = c.gram := by
  ext i j
  simp only [gram, Matrix.of_apply, conjugateTo_tangent]
  simp only [mul_assoc, Units.inv_mul_cancel_left]
  rw [Matrix.trace_mul_comm]
  simp [mul_assoc]

theorem conjugateTo_tube (r : ℝ) :
    (c.conjugateTo g hg A hA).tube {1} r = (fun z => g * z * g⁻¹) '' c.tube {1} r := by
  ext z
  simp only [tube, Set.mem_ofPred_eq, Set.mem_singleton_iff, exists_eq_left, mul_one,
    Set.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩

end Chart

theorem LocalRatio.conjugateTo_left {S S' : Subgroup B} {T : Subgroup C}
    (M : B →* (Matrix (Fin n) (Fin n) K)ˣ) {N : C → Matrix (Fin n) (Fin n) K}
    {mult : ℕ} {U : ℝ → Set B} {V : ℝ → Set C} {a : ℝ}
    (h : LocalRatio S T (fun z => (M z).val) N mult U V a)
    (g : B) (hg : ∀ z, g * z * g⁻¹ ∈ S' ↔ z ∈ S) :
    LocalRatio S' T (fun z => (M z).val) N mult
      (fun r => (fun z => g * z * g⁻¹) '' U r) V a := by
  have hM : ∀ z, (M (g * z * g⁻¹)).val = (M g).val * (M z).val * ((M g)⁻¹).val :=
    fun z => by rw [map_mul, map_mul, map_inv]; rfl
  obtain ⟨d, c, e, hc, he, rfl, rfl, rfl⟩ := h
  refine ⟨d, c.conjugateTo g hg (M g) hM, e, ?_, he, ?_, rfl, ?_⟩
  · rwa [Chart.conjugateTo_gram]
  · exact funext fun r => (c.conjugateTo_tube g hg (M g) hM r).symm
  · simp only [Chart.density, Chart.conjugateTo_gram]

variable {F : Type u} [Field F] [NumberField F]
  {H J : GroupScheme (Spec (CommRingCat.of F))}
  {S S' : Subgroup (AdelicGroupPoints F H)} {T : Subgroup (AdelicGroupPoints F J)}

private theorem conjTo_mem_inf_ker (Q : Place F → Prop) (g : AdelicGroupPoints F H)
    (hg : ∀ z, g * z * g⁻¹ ∈ S' ↔ z ∈ S) (z : AdelicGroupPoints F H) :
    let N := ⨅ p, ⨅ _ : Q p, (AdelicGroupPoints.atPlace F H p).toMonoidHom.ker
    g * z * g⁻¹ ∈ S' ⊓ N ↔ z ∈ S ⊓ N := by
  simp only [Subgroup.mem_inf, hg, Subgroup.mem_iInf, MonoidHom.mem_ker, map_mul, map_inv,
    mul_inv_eq_one, mul_eq_left]

theorem conjTo_mem_atOnly (g : AdelicGroupPoints F H)
    (hg : ∀ z, g * z * g⁻¹ ∈ S' ↔ z ∈ S) (p : Place F) (z : AdelicGroupPoints F H) :
    g * z * g⁻¹ ∈ atOnly S' p ↔ z ∈ atOnly S p :=
  conjTo_mem_inf_ker (fun q => q ≠ p) g hg z

theorem conjTo_mem_outside (g : AdelicGroupPoints F H)
    (hg : ∀ z, g * z * g⁻¹ ∈ S' ↔ z ∈ S) (s : Finset (Place F)) (z : AdelicGroupPoints F H) :
    g * z * g⁻¹ ∈ outside S' s ↔ z ∈ outside S s :=
  conjTo_mem_inf_ker (fun p => p ∈ s) g hg z

theorem RatioAt.conjugateTo_left [IsAffine H.X.left] {ρ : MatrixRepresentation H (Fin n)}
    {τ : MatrixRepresentation J (Fin n)} {U V a p} (h : RatioAt S T ρ τ U V a p) (g : AdelicGroupPoints F H)
    (hg : ∀ z, g * z * g⁻¹ ∈ S' ↔ z ∈ S) :
    RatioAt S' T ρ τ (fun r => (fun z => g * z * g⁻¹) '' U r) V a p := by
  cases p with
  | inl w =>
    let : NontriviallyNormedField w.Completion :=
      Langlands.AlgebraicGeometry.PointTopology.infiniteCompletionNontriviallyNormedField w
    exact LocalRatio.conjugateTo_left (K := w.Completion)
      ((ρ.affineMatrix (CommAlgCat.of F w.Completion)).comp
        (AdelicGroupPoints.atInfinitePlace F H w).toMonoidHom) h g (conjTo_mem_atOnly g hg _)
  | inr v =>
    let : NontriviallyNormedField (FiniteCompletion F v) :=
      Valued.toNontriviallyNormedField (FiniteCompletion F v) (WithZero (Multiplicative ℤ))
    exact LocalRatio.conjugateTo_left (K := FiniteCompletion F v)
      ((ρ.affineMatrix (CommAlgCat.of F (FiniteCompletion F v))).comp
        (AdelicGroupPoints.atFinitePlace F H v).toMonoidHom) h g (conjTo_mem_atOnly g hg _)

variable [MeasurableSpace B] [BorelSpace B] {J J' : Subgroup B}

/-- Conjugating a stabilizer measure and including in the ambient group commute. -/
theorem map_conjugate_val (m : Measure J) (e : J ≃ₜ* J') (g : B)
    (he : ∀ a, (e a).val = g * a.val * g⁻¹) :
    (m.map e).map Subtype.val = (m.map Subtype.val).map (MulAut.conj g) := by
  have hc : Continuous (MulAut.conj g : B → B) := by
    change Continuous fun z => g * z * g⁻¹
    fun_prop
  rw [Measure.map_map measurable_subtype_coe (map_continuous e).measurable,
    Measure.map_map hc.measurable measurable_subtype_coe]
  exact congrArg (fun f => m.map f) (funext he)

private theorem map_conjugate_image (m : Measure J) (e : J ≃ₜ* J') (g : B)
    (he : ∀ a, (e a).val = g * a.val * g⁻¹) (A : Set B) :
    ((m.map e).map Subtype.val) (MulAut.conj g '' A) = (m.map Subtype.val) A := by
  let φ : B ≃ₜ B := (Homeomorph.mulLeft g).trans (Homeomorph.mulRight g⁻¹)
  have h : MeasurableEmbedding (MulAut.conj g : B → B) :=
    φ.toMeasurableEquiv.measurableEmbedding
  rw [map_conjugate_val m e g he, h.map_apply, Set.preimage_image_eq _ h.injective]

end Langlands.Stabilization.TwistedElliptic.TraceDensity

namespace Langlands.Stabilization.TwistedElliptic.Enlargement.Inner

open GroupScheme Global Adelic TraceDensity GeometricTransport QuotientIntegration

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R} {D : TwistedInnerForm θ L} {Y : P.Inner D}
  {x x' : WidePoints P.H} {s : Finset (Place F)}

/-- A change of representative introduces an extra geometric stabilizer factor. -/
theorem OutsideMap.conjugateTo_left [IsAffine Y.B.X.left]
    {e : outside (Y.stabilizer x) s ≃ₜ outside (adelicImage P.i) s}
    (h : Y.OutsideMap x s e) (g : AdelicGroupPoints F Y.B)
    (hg : ∀ z, g * z * g⁻¹ ∈ Y.stabilizer x' ↔ z ∈ Y.stabilizer x)
    (hx : x' * (Y.acts x g⁻¹)⁻¹ ∈ (wideMap P.i).range) :
    Y.OutsideMap x' s ((conjugateBetween _ g (conjTo_mem_outside g hg s)).symm.trans e) := by
  intro p hp
  obtain ⟨y, hy⟩ := h p hp
  obtain ⟨z, hz⟩ := hx
  refine ⟨y * (specializePoint P.I p z)⁻¹, fun a => ?_⟩
  rw [Homeomorph.trans_apply, hy]
  change (localMap P.i p y * specializePoint P.H p x) *
    specializePoint P.H p (Y.wide (extend Y.B (g⁻¹ * a.val * g))) *
    (localMap P.i p y * specializePoint P.H p x)⁻¹ = _
  simp only [map_mul, map_inv, ← specializePoint_wideMap, hz, acts]
  group

/-- Pushforward by the actual stabilizer conjugacy preserves the transport normalization. -/
theorem IsTransport.map_conjugate {h : AdelicGroupPoints F Y.B}
    (hx : (Quotient.mk _ x' : LeftQuotient (wideMap P.i).range) = Quotient.mk _ (Y.acts x h))
    {m : Measure (Y.stabilizer x)} (hm : Y.IsTransport x m)
    (e : Y.stabilizer x ≃ₜ* Y.stabilizer x') (he : ∀ a, (e a).val = h⁻¹ * a.val * h) :
    Y.IsTransport x' (m.map e) := by
  have := Y.reductive.isAffineHom
  have : IsAffine Y.B.X.left := isAffine_of_isAffineHom Y.B.X.hom
  let g := h⁻¹
  have hg : ∀ z, g * z * g⁻¹ ∈ Y.stabilizer x' ↔ z ∈ Y.stabilizer x := by
    intro z
    rw [Y.mem_stabilizer_of_mk_eq hx]
    simp [g, mul_assoc]
  have hx' : x' * (Y.acts x g⁻¹)⁻¹ ∈ (wideMap P.i).range := by
    rw [show g⁻¹ = h by exact inv_inv h]
    exact QuotientGroup.rightRel_apply.mp (Quotient.exact hx.symm)
  have he' : ∀ a, (e a).val = g * a.val * g⁻¹ := fun a => by simp only [he, g, inv_inv]
  obtain ⟨hm, hr, di, n, ρ, τ, s, f, U, V, a, hdi, hmch, hf, ha, ⟨C₀, hk, hn⟩, hlim⟩ := hm
  let φ := conjugateBetween _ g (conjTo_mem_outside g hg s)
  have hφ : φ 1 = 1 := Subtype.ext (show g * 1 * g⁻¹ = 1 by simp)
  refine ⟨e.isHaarMeasure_map m, isMulRightInvariant_map e m, di, n, ρ, τ, s, φ.symm.trans f,
    (fun p r => MulAut.conj g '' U p r), V, a, hdi, hmch, hf.conjugateTo_left g hg hx',
    (fun p hp => (ha p hp).conjugateTo_left g hg), ⟨φ '' C₀, hk.image φ.continuous, ?_⟩, ?_⟩
  · simpa only [hφ] using φ.isOpenMap.image_mem_nhds hn
  intro C hC hnC
  obtain ⟨A, rfl⟩ : ∃ A, φ '' A = C := ⟨φ.symm '' C, by rw [Set.image_image]; simp⟩
  have hA : IsCompact A := by simpa [Set.image_image] using hC.image φ.symm.continuous
  have hnA : A ∈ 𝓝 1 := by
    simpa only [Set.preimage_image_eq _ φ.injective] using
      φ.continuous.continuousAt.preimage_mem_nhds (show φ '' A ∈ 𝓝 (φ 1) by rwa [hφ])
  have hin : Subtype.val '' (φ '' A) = MulAut.conj g '' (Subtype.val '' A) := by
    rw [Set.image_image, Set.image_image]
    rfl
  have hout : (φ.symm.trans f) '' (φ '' A) = f '' A := by rw [Set.image_image]; simp
  simp only [hin, hout, box_image, map_conjugate_image m e g he']
  exact hlim A hA hnA

end Langlands.Stabilization.TwistedElliptic.Enlargement.Inner
