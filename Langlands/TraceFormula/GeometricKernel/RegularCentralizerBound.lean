import Langlands.TraceFormula.GeometricKernel.FlagTranslation

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.Ordinary.Truncation.Data

open GroupScheme GroupScheme.RealTorusSpace Global AdelicGroupPoints ArthurTruncation
  TwistedParabolic GeometricKernel GeometricKernel.Adelic RestrictionSplitCentre
  Endoscopy.SimultaneousTransfer QuotientIntegration BaseChange

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (D : Data F G) {θ : G ≅ G} (b : BasedAction D.i D.ν θ)
  (hθ : FixesPair D.i D.ν θ) (hb : b.Transports) (s : Regular θ)

attribute [local instance] Data.mono

local notation "A" => AdelicGroupPoints F G
local notation "Γ" => AdelicGroupPoints.rationalSubgroup F G
local notation "H" => normOneSubgroup F G
local notation "C" => twistedCentralizer (normOneTwist θ) (normOnePoint (regularPoint s))
local notation "Δ" => Subgroup.subgroupOf (rationalNormOneSubgroup F G) (C)
local notation "W" => flagWeight D.reductive D.maximal D.reflections b D.iwasawa D.restriction

open scoped ENNReal
local notation "j₀" => regularCentralizerInclusion s
local notation "weight" => centralizerFlagWeight D.reductive D.maximal D.reflections b
  D.iwasawa D.restriction
local notation "density" => centralizerFlagDensity D.reductive D.maximal D.reflections b
  D.iwasawa D.restriction

attribute [local instance] leftQuotient_borelSpace
attribute [local instance high] leftQuotientMeasurableSpace


open TwistedParabolic.OrbitCones ArthurParabolicSpaces

local notation "Q" => LeftQuotient (Δ)
local notation "L₀" => project D.reductive D.maximal D.reflections b.perm
local notation "ht" => height D.maximal D.iwasawa D.restriction
local notation "t₀" => fun I q => Subtype.val (flagLift D.reductive D.maximal D.generic b hb I hθ s q)
local notation "Ξ" => Σ I : Index b.perm, incidentFlags b I s
local notation "δ" => regularPoint s

private theorem recover_sum {X Y α : Type*} (T : Y → X → X)
    (hT : ∀ a b x, T a (T b x) = T b (T a x)) (P : (X → ℂ) → Prop)
    (hz : P 0) (hs : ∀ f g, P f → P g → P (fun x => f x - g x))
    (ht' : ∀ y f, P f → P (fun x => f (T y x)))
    (J : Finset α) (g : ℕ → X → ℂ) (f : α → ℕ → X → ℂ)
    (hg : ∀ n x, g n x = ∑ i ∈ J, f i n x)
    (hf : ∀ i ∈ J, ∃ y, ∀ n x, f i (n + 1) (T y x) = f i n x)
    (hp : ∀ n, P (g (n + 1))) : P (g 0) := by
  induction J using Finset.induction_on generalizing g f with
  | empty => rwa [show g 0 = 0 by ext x; simp [hg]]
  | @insert i J hi ih =>
    obtain ⟨a,ha⟩ := hf i (Finset.mem_insert_self i J)
    have d := ih (fun n x => g (n + 1) (T a x) - g n x)
      (fun j n x => f j (n + 1) (T a x) - f j n x)
      (fun n x => by simp only [hg,Finset.sum_insert hi,ha,add_sub_add_left_eq_sub,
        Finset.sum_sub_distrib])
      (fun j hj => by
        obtain ⟨b',hb'⟩ := hf j (Finset.mem_insert_of_mem hj)
        exact ⟨b',fun n x => by rw [hT a b',hb',hb']⟩)
      (fun n => hs _ _ (ht' a _ (hp (n + 1))) (hp n))
    simpa only [sub_sub_cancel] using hs _ _ (ht' a _ (hp 0)) d

variable (M : OrbitalMeasures θ (regularPoint s))

/-- Absolute centralizer integral of the signed flag sum, in the rational
normalization. Every unitary character gives the same absolute integral. -/
def regularFlagMajorant (p : V D.torus) (x : H) : ℝ :=
  ∫ q, ‖density p (δ) 1 x q‖ ∂M.rational

theorem regularFlagMajorant_eq (ω : A →* Circle) (p : V D.torus) (x : H) :
    D.regularFlagMajorant b s M p x = ∫ q, ‖density p (δ) ω x q‖ ∂M.rational := by
  simp only [regularFlagMajorant,centralizerFlagDensity,norm_mul,Circle.norm_coe,one_mul]

include hθ hb

set_option maxHeartbeats 1500000 in
/-- Recover any property of the flag sum stable under differences and
centralizer translations from its values deep in the chamber. -/
theorem flagWeight_recover (P : ((H) → ℂ) → Prop) (hz : P 0)
    (hs : ∀ f g, P f → P g → P (fun x => f x - g x))
    (ht' : ∀ (a : C) f, P f → P (fun x => f (a.val * x)))
    (c : ℝ) (hd : ∀ t, D.chamber.Deep c t → P (fun x => W t (δ).val x.val))
    (p : V D.torus) : P (fun x => W p (δ).val x.val) := by
  obtain ⟨u,hu⟩ := D.chamber.exists_step c p
  let := indices D.reductive D.maximal b.perm
  let : ∀ I : Index b.perm, Fintype (incidentFlags b I s) := fun I =>
    (finite_incidentFlags D.reductive D.maximal D.generic b hb I hθ s).fintype
  let g (n : ℕ) (x : H) := W (p + n • u) (δ).val x.val
  let f (i : Ξ) (n : ℕ) (x : H) : ℂ := (-1 : ℂ) ^ exponent b.perm i.1 *
    (strict b.perm i.1 (L₀ i.1 (ht (t₀ i.1 i.2 * x.val) - (p + n • u))) : ℂ)
  have hcomm (a b' : C) (x : H) : a.val * (b'.val * x) = b'.val * (a.val * x) := by
    rw [← mul_assoc,← mul_assoc,← Subgroup.coe_mul,regularNormOneCentralizer_comm s]
    rfl
  suffices P (g 0) by simpa only [g,zero_smul,add_zero] using this
  refine recover_sum (fun (a : C) (x : H) => a.val * x) hcomm P hz hs ht' Finset.univ g f
    ?_ ?_ (fun n => hd _ (hu n))
  · intro n x
    simp only [g,flagWeight_eq_levi_sum D.reductive D.maximal D.generic b hb hθ s
      D.reflections D.iwasawa D.restriction,Fintype.sum_sigma,f,tsum_fintype,
      Finset.mul_sum,tauHat]
  · rintro ⟨I,q⟩ _
    let a := D.flagShift b hθ hb s I q (L₀ I u)
    refine ⟨a,fun n x => ?_⟩
    have he : L₀ I (ht (t₀ I q * ((a.val * x).val)) - (p + (n + 1) • u)) =
        L₀ I (ht (t₀ I q * x.val) - (p + n • u)) := by
      change L₀ I (ht (t₀ I q * ((j₀ a).val * x.val)) - _) = _
      rw [flagHeight_translate D.reductive D.maximal D.generic D.reflections b D.iwasawa
        D.restriction hb hθ s I q,D.flagHeight_shift,add_smul,one_smul,← add_assoc,
        ← sub_sub,map_sub]
      abel
    simp only [f,he]

set_option maxHeartbeats 1600000 in
theorem regularFlagDensity_bound (p : V D.torus) (X : Set (H)) (hX : IsCompact X) :
    ∃ K : Set (Q), IsCompact K ∧ ∃ B : ℝ, ∀ (ω : A →* Circle), ∀ x ∈ X,
      Function.support (density p (δ) ω x) ⊆ K ∧ ∀ q, ‖density p (δ) ω x q‖ ≤ B := by
  let P (f : (H) → ℂ) := ∀ Y : Set (H), IsCompact Y →
    ∃ K : Set (Q), IsCompact K ∧ ∃ B : ℝ, ∀ x ∈ Y,
      Function.support (fun q : Q => f (q.out.val * x)) ⊆ K ∧ ∀ q : Q, ‖f (q.out.val * x)‖ ≤ B
  obtain ⟨C₀,T₀,hCK,hcov⟩ := iwasawaSiegelCovering F G D.torus D.i D.ν D.reductive
    D.maximal D.generic D.K D.iwasawa D.restriction
  have hrel := (iwasawaSiegelPartitionStatement_of_reduction parabolicSpacesComparison
    iwasawaSiegelReduction F G D.torus D.i D.ν D.reductive D.maximal D.generic D.reflections
    D.K D.iwasawa D.restriction).2
  obtain ⟨c,hred⟩ := exists_flagReduction D.reductive D.maximal D.generic D.reflections b
    D.iwasawa D.restriction C₀ hCK T₀ hθ hb hcov hrel
  have h : P (fun x => W p (δ).val x.val) := by
    apply D.flagWeight_recover b hθ hb s P _ _ _ c _ p
    · exact fun _ _ => ⟨∅,isCompact_empty,0,by simp⟩
    · intro f g hf hg Y hY
      obtain ⟨K,hK,B,hB⟩ := hf Y hY
      obtain ⟨L,hL,R,hR⟩ := hg Y hY
      refine ⟨K ∪ L,hK.union hL,B + R,fun x hx => ⟨?_,fun q =>
        (norm_sub_le _ _).trans (add_le_add ((hB x hx).2 q) ((hR x hx).2 q))⟩⟩
      intro q hq
      by_cases hz : f (q.out.val * x) = 0
      · exact Or.inr ((hR x hx).1 (show g (q.out.val * x) ≠ 0 from fun hg' => hq (by simp [hz,hg'])))
      exact Or.inl ((hB x hx).1 hz)
    · intro a f hf Y hY
      obtain ⟨K,hK,B,hB⟩ := hf _ (hY.image (continuous_const.mul continuous_id :
        Continuous (fun y : H => a.val * y)))
      refine ⟨K,hK,B,fun x hx => ?_⟩
      have he (q : Q) : a.val * (q.out.val * x) = q.out.val * (a.val * x) := by
        rw [← mul_assoc,← mul_assoc,← Subgroup.coe_mul,regularNormOneCentralizer_comm s]
        rfl
      simp only [he]
      exact hB _ ⟨x,hx,rfl⟩
    · intro t ht' Y hY
      have h : Continuous (fun x : H => x.val⁻¹ * (δ).val * adelicPointsIso F θ x.val) :=
        (continuous_subtype_val.inv.mul_const _).mul ((adelicPointsIso F θ).continuous.comp
          continuous_subtype_val)
      obtain ⟨E⟩ := hred t (fun a ha => ht' ⟨a,ha⟩) _ (hY.image h)
      obtain ⟨K,hK,B,hB⟩ := FlagReduction.centralizer_compact_bound D.generic (δ) hY E hb
      refine ⟨K,hK,B,fun x hx => ?_⟩
      have h₁ := hB 1 (fun _ _ => rfl) x hx
      unfold centralizerFlagDensity at h₁
      simpa only [MonoidHom.one_apply,Circle.coe_one,one_mul] using h₁
  obtain ⟨K,hK,B,hB⟩ := h X hX
  refine ⟨K,hK,B,fun ω x hx => ⟨?_,?_⟩⟩
  · intro q hq
    apply (hB x hx).1
    intro hz
    change W p (δ).val (q.out.val * x).val = 0 at hz
    exact hq (by rw [centralizerFlagDensity,hz,mul_zero])
  · intro q
    rw [centralizerFlagDensity,norm_mul,Circle.norm_coe,one_mul]
    exact (hB x hx).2 q

set_option maxHeartbeats 1600000 in
/-- Absolute integrability of the inner rational quotient integral and a
bound uniform on compact sets of representatives, at every parameter. -/
theorem regularFlagMajorant_bound (p : V D.torus) (X : Set (H)) (hX : IsCompact X) :
    ∃ R : ℝ, ∀ ω : A →* Circle, Continuous ω → (∀ a ∈ Γ, ω a = 1) → ∀ x ∈ X,
      HasCompactSupport (density p (δ) ω x) ∧ Integrable (density p (δ) ω x) M.rational ∧
      ‖weight p (δ) ω M x‖ ≤ D.regularFlagMajorant b s M p x ∧
      D.regularFlagMajorant b s M p x ≤ R := by
  obtain ⟨K,hK,B,hB⟩ := D.regularFlagDensity_bound b hθ hb s p X hX
  have hΔ : IsDiscrete (Δ : Set (C)) := (isDiscrete_rationalNormOneSubgroup F G).preimage
    continuous_subtype_val.continuousOn Subtype.val_injective
  let := leftQuotient_t2Space (Δ) ((Δ).isClosed_of_isDiscrete hΔ)
  let := M.rational_compatible.regular
  have hfin : M.rational K < ⊤ := hK.measure_lt_top
  refine ⟨B * M.rational.real K,?_⟩
  intro ω hω hΓ x hx
  let g := density p (δ) ω x
  obtain ⟨hs,hbound⟩ := hB ω x hx
  have hm : Measurable g := measurable_centralizerFlagDensity D.generic (δ) ω hb hω hΓ x
  rw [D.regularFlagMajorant_eq b s M ω p x]
  refine ⟨HasCompactSupport.of_support_subset_isCompact hK hs,?_,
    norm_integral_le_integral_norm g,?_⟩
  · let : IsFiniteMeasure (M.rational.restrict K) := ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
    exact (integrableOn_iff_integrable_of_support_subset hs).mp
      (Integrable.of_bound hm.aestronglyMeasurable _ (Filter.Eventually.of_forall hbound))
  · have hz (q : Q) (hq : q ∉ K) : ‖g q‖ = 0 :=
      norm_eq_zero.mpr (Classical.byContradiction fun h => hq (hs h))
    change (∫ q, ‖g q‖ ∂M.rational) ≤ _
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz]
    refine (Real.le_norm_self _).trans (norm_setIntegral_le_of_norm_le_const hfin ?_)
    intro q _
    rw [norm_norm]
    exact hbound q

theorem integrable_regularFlagDensity {ω : A →* Circle} (hω : Continuous ω)
    (hΓ : ∀ a ∈ Γ, ω a = 1) (p : V D.torus) (x : H) :
    Integrable (density p (δ) ω x) M.rational := by
  obtain ⟨_,h⟩ := D.regularFlagMajorant_bound b hθ hb s M p {x} isCompact_singleton
  exact (h ω hω hΓ x rfl).2.1

end Langlands.TraceFormula.Ordinary.Truncation.Data
