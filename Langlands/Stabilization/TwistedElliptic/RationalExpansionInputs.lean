import Langlands.Stabilization.TwistedElliptic.RationalExpansion
import Langlands.Stabilization.TwistedElliptic.ConnectedTamagawa
import Langlands.Stabilization.TwistedElliptic.SplitMeasure
import Langlands.Stabilization.TwistedElliptic.OrbitMeasure

/-! # The analytic and conjugation inputs of Labesse's rational expansion V.1.2 -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer Endoscopy Endoscopy.SimultaneousTransfer

universe u

set_option autoImplicit false

/-- Convergence of the integrals defining `f⁰` and the twisted orbital integrals
`O_{δ,ω}(f⁰)` at the elliptic points (Labesse 2004, V.1, pp. 521–523). -/
def OrbitalConvergenceStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G),
    IsQuasiSemisimple θ 1 → SplitRegular θ →
    ∀ (M : EllipticMeasures hG θ) (ω : Character G) (f : Test G),
      TrivialOnRational ω → IsTest hG f →
      (∀ y : AdelicGroupPoints F G,
        Integrable (fun z : positiveTwistedCentre θ => f (z.val * y)) M.dz) ∧
      ∀ p, M.OrbitalConverges p ω (fixedAverage M.dz f)

/-- Only finitely many elliptic rational twisted conjugacy classes have an adelic
twisted conjugate in `A_L · Ω` for a compact set `Ω`. -/
def EllipticFinitenessStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G),
    IsQuasiSemisimple θ 1 → SplitRegular θ →
    ∀ (Γ : Set (EllipticPoint hG θ)), IsGamma hG θ Γ →
    ∀ Ω : Set (AdelicGroupPoints F G), IsCompact Ω →
      {p : Γ | ∃ (z : positiveTwistedCentre θ) (x : AdelicGroupPoints F G),
        z.val * adelicEndpoint θ p.val.val x ∈ Ω}.Finite

/-- The Tamagawa covolume, the index `ι_G` and the orbital integral are invariant
under rational twisted conjugation of the elliptic point. -/
def ConjugationInvarianceStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (M : EllipticMeasures hG θ)
    (p q : EllipticPoint hG θ), (rationalTwist θ).IsConjugate ⊤ p.val q.val →
      M.tau p = M.tau q ∧ iota hG θ p.val = iota hG θ q.val ∧
      ∀ (ω : Character G) (f : Test G), TrivialOnRational ω →
        M.orbital p ω f = M.orbital q ω f

namespace RationalExpansion

/-- The Library statements from which the rational expansion is derived. -/
structure Inputs : Prop where
  tamagawa : ConnectedTamagawaStatement.{u}
  split : SplitMeasureStatement.{u}
  quasi : QuasiTamagawaStatement.{u}
  orbit : OrbitMeasureStatement.{u}
  convergence : OrbitalConvergenceStatement.{u}
  finiteness : EllipticFinitenessStatement.{u}
  invariance : ConjugationInvarianceStatement.{u}

section Conjugacy

variable {X Y : Type*} [Group X] (B : TwistedSpace X Y)

theorem isConjugate_refl (p : Y) : B.IsConjugate ⊤ p p :=
  ⟨1, Subgroup.mem_top _, by rw [TwistedSpace.conj, inv_one, B.one_left, B.right_one]⟩

theorem isConjugate_symm {p q : Y} (h : B.IsConjugate ⊤ p q) : B.IsConjugate ⊤ q p := by
  obtain ⟨x, -, hx⟩ := h
  refine ⟨x⁻¹, Subgroup.mem_top _, ?_⟩
  rw [← hx, ← B.conj_mul, mul_inv_cancel, TwistedSpace.conj, inv_one, B.one_left, B.right_one]

theorem isConjugate_trans {p q r : Y} (h : B.IsConjugate ⊤ p q) (h' : B.IsConjugate ⊤ q r) :
    B.IsConjugate ⊤ p r := by
  obtain ⟨x, -, hx⟩ := h
  obtain ⟨y, -, hy⟩ := h'
  exact ⟨x * y, Subgroup.mem_top _, by rw [B.conj_mul, hx, hy]⟩

end Conjugacy

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {hG : IsConnectedReductive G} {θ : G ≅ G}

/-- Rational twisted conjugacy of elliptic points. -/
def conjugacySetoid (hG : IsConnectedReductive G) (θ : G ≅ G) :
    Setoid (EllipticPoint hG θ) where
  r p q := (rationalTwist θ).IsConjugate ⊤ p.val q.val
  iseqv := ⟨fun p => isConjugate_refl _ p.val, fun h => isConjugate_symm _ h,
    fun h h' => isConjugate_trans _ h h'⟩

theorem exists_isGamma (hG : IsConnectedReductive G) (θ : G ≅ G) :
    ∃ Γ, IsGamma hG θ Γ := by
  let _ : Setoid (EllipticPoint hG θ) := conjugacySetoid hG θ
  refine ⟨Set.range (fun c : Quotient (conjugacySetoid hG θ) => c.out), fun p => ?_⟩
  refine ⟨⟨(⟦p⟧ : Quotient (conjugacySetoid hG θ)).out, ⟨_, rfl⟩⟩,
    isConjugate_symm _ (Quotient.mk_out p), ?_⟩
  rintro ⟨q, c, rfl⟩ hq
  have hc : c = ⟦p⟧ := by
    rw [← Quotient.out_eq c]
    exact Quotient.sound (isConjugate_symm _ hq)
  subst hc
  rfl

/-- The representative in `Δ` of the class of a representative in `Γ`. -/
def transfer {Γ Δ : Set (EllipticPoint hG θ)} (hΔ : IsGamma hG θ Δ) (p : Γ) : Δ :=
  (hΔ p.val).exists.choose

theorem transfer_conj {Γ Δ : Set (EllipticPoint hG θ)} (hΔ : IsGamma hG θ Δ) (p : Γ) :
    (rationalTwist θ).IsConjugate ⊤ p.val.val (transfer hΔ p).val.val :=
  (hΔ p.val).exists.choose_spec

theorem transfer_bijective {Γ Δ : Set (EllipticPoint hG θ)} (hΓ : IsGamma hG θ Γ)
    (hΔ : IsGamma hG θ Δ) : Function.Bijective (transfer (Γ := Γ) hΔ) := by
  constructor
  · intro p p' h
    have h1 := transfer_conj hΔ p
    have h2 := transfer_conj hΔ p'
    rw [h] at h1
    exact (hΓ p.val).unique (isConjugate_refl _ _)
      (isConjugate_trans _ h1 (isConjugate_symm _ h2))
  · intro q
    obtain ⟨p, hp, -⟩ := hΓ q.val
    refine ⟨p, (hΔ p.val).unique (transfer_conj hΔ p) (isConjugate_symm _ hp)⟩

theorem dg_eq (H : Inputs.{u}) (M N : EllipticMeasures hG θ) : M.dg = N.dg :=
  (H.tamagawa hG).2.2.2.unique M.ambient N.ambient

theorem dz_eq (H : Inputs.{u}) (M N : EllipticMeasures hG θ) (p : EllipticPoint hG θ) :
    M.dz = N.dz :=
  ((H.split hG θ).2.2.2 ⟨p.val, p.property⟩).unique M.split N.split

theorem di_eq (H : Inputs.{u}) (M N : EllipticMeasures hG θ) (p : EllipticPoint hG θ) :
    M.di p = N.di p :=
  (H.quasi hG θ p.val p.property.1).2.2.1.unique (M.centralizer p).choose_spec.1
    (N.centralizer p).choose_spec.1

theorem dq_eq (H : Inputs.{u}) (M N : EllipticMeasures hG θ) (p : EllipticPoint hG θ) :
    M.dq p = N.dq p := by
  have hdg : N.dg.IsHaarMeasure := by
    obtain ⟨_, t, h, -⟩ := N.ambient
    exact h.1
  have hM := M.quotient p
  rw [di_eq H M N p, dg_eq H M N] at hM
  exact ((H.orbit hG θ p.val p.property.1).1.2 (N.di p) N.dg
    (N.centralizer p).choose_spec.2.1 hdg).unique hM (N.quotient p)

theorem term_eq (H : Inputs.{u}) (M N : EllipticMeasures hG θ) (ω : Character G) (f : Test G)
    (p : EllipticPoint hG θ) : M.term ω f p = N.term ω f p := by
  have ht : M.tau p = N.tau p := by
    apply M.tau_eq p
    rw [di_eq H M N p]
    exact (N.centralizer p).choose_spec.2
  unfold EllipticMeasures.term EllipticMeasures.orbital
  rw [ht, dz_eq H M N p, dq_eq H M N p]

theorem term_conj (H : Inputs.{u}) (M : EllipticMeasures hG θ) {ω : Character G} (f : Test G)
    (hω : TrivialOnRational ω) {p q : EllipticPoint hG θ}
    (h : (rationalTwist θ).IsConjugate ⊤ p.val q.val) : M.term ω f p = M.term ω f q := by
  obtain ⟨ht, hi, ho⟩ := H.invariance hG θ M p q h
  unfold EllipticMeasures.term
  rw [ht, hi, ho ω _ hω]

theorem orbital_eq_zero (M : EllipticMeasures hG θ) (p : EllipticPoint hG θ) (ω : Character G)
    (f : Test G) (h : ∀ (z : positiveTwistedCentre θ) (x : AdelicGroupPoints F G),
      f (z.val * adelicEndpoint θ p.val x) = 0) :
    M.orbital p ω (fixedAverage M.dz f) = 0 := by
  unfold EllipticMeasures.orbital
  split_ifs
  · have h0 : orbitIntegrand p ω (fixedAverage M.dz f) = 0 := by
      funext q
      simp [orbitIntegrand, fixedAverage, h]
    rw [h0]
    exact integral_zero _ _
  · rfl

theorem summable_term (H : Inputs.{u}) (hθ : IsQuasiSemisimple θ 1) (hr : SplitRegular θ)
    (M : EllipticMeasures hG θ) {Γ : Set (EllipticPoint hG θ)} (hΓ : IsGamma hG θ Γ)
    (ω : Character G) (f : Test G) (hf : IsTest hG f) :
    Summable (fun p : Γ => M.term ω f p.val) := by
  apply summable_of_hasFiniteSupport
  show (Function.support _).Finite
  refine (H.finiteness hG θ hθ hr Γ hΓ (tsupport f) hf.2.1.isCompact).subset ?_
  intro p hp
  by_contra hne
  apply hp
  simp only [Set.mem_ofPred_eq, not_exists] at hne
  show M.term ω f p.val = 0
  unfold EllipticMeasures.term
  rw [orbital_eq_zero M p.val ω f (fun z x => image_eq_zero_of_notMem_tsupport (hne z x)),
    mul_zero]

theorem measures_nonempty (H : Inputs.{u}) (hG : IsConnectedReductive G) (θ : G ≅ G) :
    Nonempty (EllipticMeasures hG θ) := by
  obtain ⟨dg, hdg⟩ := (H.tamagawa hG).2.2.2.exists
  obtain ⟨dz, hdz⟩ := (H.split hG θ).2.2.1
  have hq := fun p : EllipticPoint hG θ => H.quasi hG θ p.val p.property.1
  choose di hdi using fun p : EllipticPoint hG θ => (hq p).2.2.1.exists
  have ht := fun p => ((hq p).2.2.2 (di p) (hdi p)).exists
  have hgH : dg.IsHaarMeasure := by
    obtain ⟨_, t, h, -⟩ := hdg
    exact h.1
  choose dq hdq using fun p : EllipticPoint hG θ =>
    ((H.orbit hG θ p.val p.property.1).1.2 (di p) dg (ht p).choose_spec.2.1 hgH).exists
  exact ⟨EllipticMeasures.mk dg dz di dq hdg hdz ht hdq⟩

/-- Well-definedness of the rational sum on the right of Labesse's Proposition V.1.2
under the measure, convergence, finiteness and conjugation invariance hypotheses. -/
theorem of_inputs (H : Inputs.{u}) : RationalExpansionStatement.{u} := by
  intro F _ _ G hG θ hθ hr
  refine ⟨measures_nonempty H hG θ, exists_isGamma hG θ, ?_⟩
  intro M Γ hΓ ω f hω hf
  obtain ⟨h1, h2⟩ := H.convergence hG θ hθ hr M ω f hω hf
  refine ⟨h1, h2, summable_term H hθ hr M hΓ ω f hf, ?_⟩
  intro N Δ hΔ
  unfold EllipticMeasures.ellipticTrace
  congr 1
  rw [← (Equiv.ofBijective _ (transfer_bijective hΓ hΔ)).tsum_eq]
  refine tsum_congr fun p => ?_
  rw [Equiv.ofBijective_apply, ← term_eq H M N]
  exact term_conj H M f hω (transfer_conj hΔ p)

end RationalExpansion

end Langlands.Stabilization.TwistedElliptic
