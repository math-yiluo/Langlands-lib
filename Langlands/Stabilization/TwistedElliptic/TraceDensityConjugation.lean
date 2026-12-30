import Langlands.Stabilization.TwistedElliptic.SpecialTransport

/-! # Invariance of the trace density under inner conjugation -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Topology Filter
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.TraceDensity

open GroupScheme Global

universe u v

variable {B C : Type v} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
  [Group C] [TopologicalSpace C]
  {K : Type u} [NontriviallyNormedField K] {n d : ℕ}

/-- Restriction of conjugation to an invariant subgroup. -/
def conjugateOn (S : Subgroup B) (g : B)
    (hg : ∀ z, g * z * g⁻¹ ∈ S ↔ z ∈ S) : S ≃ₜ S where
  toFun z := ⟨g * z.val * g⁻¹, (hg _).2 z.property⟩
  invFun z := ⟨g⁻¹ * z.val * g, (hg _).1 (by simp [mul_assoc])⟩
  left_inv z := Subtype.ext (by change g⁻¹ * (g * z.val * g⁻¹) * g = z.val; group)
  right_inv z := Subtype.ext (by change g * (g⁻¹ * z.val * g) * g⁻¹ = z.val; group)
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

namespace Chart

variable {S : Subgroup B} {M : B → Matrix (Fin n) (Fin n) K} (c : Chart S M d)
  (g : B) (hg : ∀ z, g * z * g⁻¹ ∈ S ↔ z ∈ S)
  (A : (Matrix (Fin n) (Fin n) K)ˣ)
  (hA : ∀ z, M (g * z * g⁻¹) = A.val * M z * (A⁻¹).val)

/-- Conjugate the parameter map and apply the same matrix conjugation to its derivative. -/
def conjugate : Chart S M d where
  param x := conjugateOn S g hg (c.param x)
  origin := by rw [c.origin]; exact Subtype.ext (show g * 1 * g⁻¹ = 1 by simp)
  radius := c.radius
  positive := c.positive
  chart := (conjugateOn S g hg).isOpenEmbedding.comp c.chart
  deriv i j := ∑ k, (A⁻¹).val k j • ∑ l, A.val i l • c.deriv l k
  strict i j := by
    change HasStrictFDerivAt (fun x => M (g * (c.param x : B) * g⁻¹) i j) _ 0
    simp only [hA, Matrix.mul_apply]
    exact HasStrictFDerivAt.fun_sum fun k _ =>
      (HasStrictFDerivAt.fun_sum fun l _ => (c.strict l k).const_mul (A.val i l)).mul_const
        ((A⁻¹).val k j)

theorem conjugate_tangent (i : Fin d) :
    (c.conjugate g hg A hA).tangent i = A.val * c.tangent i * (A⁻¹).val := by
  ext a b
  simp only [tangent, conjugate, Matrix.of_apply, Matrix.mul_apply, sum_apply,
    smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem conjugate_gram : (c.conjugate g hg A hA).gram = c.gram := by
  ext i j
  simp only [gram, Matrix.of_apply, conjugate_tangent]
  simp only [mul_assoc, Units.inv_mul_cancel_left]
  rw [Matrix.trace_mul_comm]
  simp [mul_assoc]

theorem conjugate_tube (r : ℝ) :
    (c.conjugate g hg A hA).tube {1} r = (fun z => g * z * g⁻¹) '' c.tube {1} r := by
  ext z
  simp only [tube, Set.mem_ofPred_eq, Set.mem_singleton_iff, exists_eq_left, mul_one,
    Set.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩

end Chart

theorem LocalRatio.conjugate_left {S : Subgroup B} {T : Subgroup C}
    (M : B →* (Matrix (Fin n) (Fin n) K)ˣ) {N : C → Matrix (Fin n) (Fin n) K}
    {mult : ℕ} {U : ℝ → Set B} {V : ℝ → Set C} {a : ℝ}
    (h : LocalRatio S T (fun z => (M z).val) N mult U V a)
    (g : B) (hg : ∀ z, g * z * g⁻¹ ∈ S ↔ z ∈ S) :
    LocalRatio S T (fun z => (M z).val) N mult
      (fun r => (fun z => g * z * g⁻¹) '' U r) V a := by
  have hM : ∀ z, (M (g * z * g⁻¹)).val = (M g).val * (M z).val * ((M g)⁻¹).val :=
    fun z => by rw [map_mul, map_mul, map_inv]; rfl
  obtain ⟨d, c, e, hc, he, rfl, rfl, rfl⟩ := h
  refine ⟨d, c.conjugate g hg (M g) hM, e, ?_, he, ?_, rfl, ?_⟩
  · rwa [Chart.conjugate_gram]
  · exact funext fun r => (c.conjugate_tube g hg (M g) hM r).symm
  · simp only [Chart.density, Chart.conjugate_gram]

variable {F : Type u} [Field F] [NumberField F]
  {H J : GroupScheme (Spec (CommRingCat.of F))}
  {S : Subgroup (AdelicGroupPoints F H)} {T : Subgroup (AdelicGroupPoints F J)}

private theorem conj_mem_inf_ker (Q : Place F → Prop) (g : S) (z : AdelicGroupPoints F H) :
    let N := ⨅ p, ⨅ _ : Q p, (AdelicGroupPoints.atPlace F H p).toMonoidHom.ker
    g.val * z * g.val⁻¹ ∈ S ⊓ N ↔ z ∈ S ⊓ N := by
  simp only [Subgroup.mem_inf, S.mul_mem_cancel_right (S.inv_mem g.property),
    S.mul_mem_cancel_left g.property, Subgroup.mem_iInf, MonoidHom.mem_ker, map_mul, map_inv,
    mul_inv_eq_one, mul_eq_left]

theorem conj_mem_atOnly (g : S) (p : Place F) (z : AdelicGroupPoints F H) :
    g.val * z * g.val⁻¹ ∈ atOnly S p ↔ z ∈ atOnly S p :=
  conj_mem_inf_ker (fun q => q ≠ p) g z

theorem conj_mem_outside (g : S) (s : Finset (Place F)) (z : AdelicGroupPoints F H) :
    g.val * z * g.val⁻¹ ∈ outside S s ↔ z ∈ outside S s :=
  conj_mem_inf_ker (fun p => p ∈ s) g z

theorem RatioAt.pos {ρ : MatrixRepresentation H (Fin n)}
    {τ : MatrixRepresentation J (Fin n)} {U V a p} (h : RatioAt S T ρ τ U V a p) : 0 < a := by
  cases p with
  | inl w =>
    let : NontriviallyNormedField w.Completion :=
      Langlands.AlgebraicGeometry.PointTopology.infiniteCompletionNontriviallyNormedField w
    exact LocalRatio.pos h
  | inr v =>
    let : NontriviallyNormedField (FiniteCompletion F v) :=
      Valued.toNontriviallyNormedField (FiniteCompletion F v) (WithZero (Multiplicative ℤ))
    exact LocalRatio.pos h

theorem RatioAt.conjugate_left [IsAffine H.X.left] {ρ : MatrixRepresentation H (Fin n)}
    {τ : MatrixRepresentation J (Fin n)} {U V a p} (h : RatioAt S T ρ τ U V a p) (g : S) :
    RatioAt S T ρ τ (fun r => (fun z => g.val * z * g.val⁻¹) '' U r) V a p := by
  cases p with
  | inl w =>
    let : NontriviallyNormedField w.Completion :=
      Langlands.AlgebraicGeometry.PointTopology.infiniteCompletionNontriviallyNormedField w
    exact LocalRatio.conjugate_left (K := w.Completion)
      ((ρ.affineMatrix (CommAlgCat.of F w.Completion)).comp
        (AdelicGroupPoints.atInfinitePlace F H w).toMonoidHom) h g.val (conj_mem_atOnly g _)
  | inr v =>
    let : NontriviallyNormedField (FiniteCompletion F v) :=
      Valued.toNontriviallyNormedField (FiniteCompletion F v) (WithZero (Multiplicative ℤ))
    exact LocalRatio.conjugate_left (K := FiniteCompletion F v)
      ((ρ.affineMatrix (CommAlgCat.of F (FiniteCompletion F v))).comp
        (AdelicGroupPoints.atFinitePlace F H v).toMonoidHom) h g.val (conj_mem_atOnly g _)

omit [IsTopologicalGroup B] [TopologicalSpace B] [NumberField F] in
/-- The ordered product defining a box commutes with every group automorphism. -/
theorem box_image (e : B ≃* B) (s : Finset (Place F)) (D : Set B)
    (U : Place F → ℝ → Set B) (r : ℝ) :
    box s (e '' D) (fun p r => e '' U p r) r = e '' box s D U r := by
  ext z
  constructor
  · rintro ⟨_, ⟨b, hb, rfl⟩, f, hf, rfl⟩
    refine ⟨b * (s.toList.map (e.symm ∘ f)).prod, ⟨b, hb, e.symm ∘ f, ?_, rfl⟩, ?_⟩
    · intro p hp
      obtain ⟨a, ha, h⟩ := hf p hp
      simpa [Function.comp_apply, ← h]
    · simp [map_mul, map_list_prod, List.map_map, Function.comp_def]
  · rintro ⟨_, ⟨b, hb, f, hf, rfl⟩, rfl⟩
    refine ⟨e b, ⟨b, hb, rfl⟩, e ∘ f, fun p hp => ⟨f p, hf p hp, rfl⟩, ?_⟩
    simp only [map_mul, map_list_prod, List.map_map]

end Langlands.Stabilization.TwistedElliptic.TraceDensity

namespace Langlands.Stabilization.TwistedElliptic.Enlargement.Inner

open GroupScheme Global Adelic TraceDensity GeometricTransport

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R} {D : TwistedInnerForm θ L} {Y : P.Inner D}
  {x : WidePoints P.H} {s : Finset (Place F)}

/-- Correct the geometric conjugator by the inverse image of a stabilizer element. -/
theorem OutsideMap.conjugate_left [IsAffine Y.B.X.left]
    {e : outside (Y.stabilizer x) s ≃ₜ outside (adelicImage P.i) s}
    (h : Y.OutsideMap x s e) (g : Y.stabilizer x) :
    Y.OutsideMap x s ((conjugateOn _ g.val (conj_mem_outside g s)).symm.trans e) := by
  intro p hp
  obtain ⟨y, hy⟩ := h p hp
  obtain ⟨z, hz⟩ := (Y.mem_stabilizer x g.val).mp g.property
  refine ⟨y * (specializePoint P.I p z)⁻¹, fun a => ?_⟩
  rw [Homeomorph.trans_apply, hy]
  change (localMap P.i p y * specializePoint P.H p x) *
    specializePoint P.H p (Y.wide (extend Y.B (g.val⁻¹ * a.val * g.val))) *
    (localMap P.i p y * specializePoint P.H p x)⁻¹ = _
  simp only [map_mul, map_inv, ← specializePoint_wideMap, hz]
  group

end Langlands.Stabilization.TwistedElliptic.Enlargement.Inner
