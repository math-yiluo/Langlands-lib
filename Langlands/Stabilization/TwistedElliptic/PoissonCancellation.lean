import Langlands.Stabilization.TwistedElliptic.PoissonInputs
import Langlands.Stabilization.TwistedElliptic.AdelicCosetEndpointProof

/-! # Cancellation on rational localization fibres -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.Kappa.Poisson

open GroupScheme Global Centralizer

universe u

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {hG : IsConnectedReductive G} {θ : G ≅ G}
  (p : EllipticPoint hG θ) (R : Resolution p) (r : Kernel p → EllipticPoint hG θ)
  (ha : R.Abelianization) (l : Kernel p → Space p) (dx : Volume p) (M : EllipticMeasures hG θ)
  {ω : Character G} (f : Test G)

theorem compose_translate {x y z : Space p} {a b : AdelicGroupPoints F G}
    (h : x.IsTranslate a y) (k : y.IsTranslate b z) : x.IsTranslate (a * b) z := by
  intro U u t
  rw [h U u t, k U u _, mul_assoc]
  rw [MonObj.comp_mul]

theorem inverse_translate {x y : Space p} {a : AdelicGroupPoints F G}
    (h : x.IsTranslate a y) : y.IsTranslate a⁻¹ x := by
  intro U u t
  rw [h U u _]
  change _ ↔ t * (u ≫ (a : _ ⟶ G.X)⁻¹) * (u ≫ a) ∈ _
  rw [GrpObj.comp_inv, inv_mul_cancel_right]

/-- Choose the character value of a transporter, used only on the indicated orbit. -/
def phase (ω : Character G) (x c : Space p) : Circle :=
  ω (Classical.epsilon fun g => x.IsTranslate g c)

theorem phase_eq (hl : Localization p R r l) (k : Kernel p) (hk : TrivialOnStable ω (r k))
    {c : Space p} {a : AdelicGroupPoints F G} (hc : (l k).IsTranslate a c) :
    phase p ω (l k) c = ω a := by
  have ht := Classical.epsilon_spec (show ∃ g, (l k).IsTranslate g c from ⟨a, hc⟩)
  have he := hk _ ((hl.stabilizer k _).mp (compose_translate p ht (inverse_translate p hc)))
  rw [map_mul, map_inv, mul_inv_eq_one] at he
  exact he

/-- Pull a single function on the common orbit back through the quotient at `k`. -/
theorem integral_phase (hl : Localization p R r l) {ν : Fibres p dx}
    (hm : RationalMeasures p r l dx M ν) (k j : Kernel p)
    (hk : TrivialOnStable ω (r k)) (w : Circle)
    (hw : ∀ (c : Space p) (a : AdelicGroupPoints F G), (l k).IsTranslate a c →
      phase p ω (l j) c = w * ω a) :
    piece p dx ν (fun c => (phase p ω (l j) c : ℂ) * f (Kappa.endpoint p c)) (orbit p (l k)) =
      (w : ℂ) * M.orbital (r k) ω f := by
  let := dx.topology
  let := borel (Space p)
  let := borel (RationalOrbit (r k))
  obtain ⟨y, hy, hym, he⟩ := hm k
  unfold piece EllipticMeasures.orbital
  rw [he, hym.integral_map, ite_eq_left hk, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with a
  have hy' := hy a.out
  change (l k).IsTranslate a.out (y (Quotient.mk _ a.out)) at hy'
  rw [Quotient.out_eq] at hy'
  have hδ := endpoint_eq p (y a) (adelicCosetEndpoint hG θ p.val (y a)) (hl.translate _ _ _ hy')
  rw [hw _ _ hy', hδ, Circle.coe_mul, mul_assoc]
  rfl

theorem orbital_transport (hl : Localization p R r l) {ν : Fibres p dx}
    (hm : RationalMeasures p r l dx M ν) (k j : Kernel p)
    (hk : TrivialOnStable ω (r k)) (hj : TrivialOnStable ω (r j))
    (u : AdelicGroupPoints F G) (hu : (l j).IsTranslate u (l k)) :
    M.orbital (r j) ω f = (ω u : ℂ) * M.orbital (r k) ω f := by
  have h1 := integral_phase p R r l dx M f hl hm j j hj 1 (by
    intro c a h
    rw [one_mul, phase_eq p R r l hl j hj h])
  have h2 := integral_phase p R r l dx M f hl hm k j hk (ω u) (by
    intro c a h
    rw [phase_eq p R r l hl j hj (compose_translate p hu h), map_mul])
  have he : orbit p (l j) = orbit p (l k) := Quot.sound ⟨u, hu⟩
  rw [he, Circle.coe_one, one_mul] at h1
  exact h1.symm.trans h2

/-- The volume and the common fibre cardinal give equality of the two covolumes. -/
theorem tau_eq (hex : Exact p R r ha l) (a : ℝ) (hd : R.d ≠ 0)
    (hv : ∀ k, a = M.tau (r k) * b (r k) * R.d)
    (k j : Kernel p) (he : orbit p (l j) = orbit p (l k)) : M.tau (r j) = M.tau (r k) := by
  have hc (i : Kernel p) : Nat.card {m // orbit p (l m) = orbit p (l i)} = b (r i) :=
    Nat.card_congr (hex.twist i).2.some
  have h := (hv j).symm.trans (hv k)
  rw [← hc j, ← hc k, he] at h
  have := (hex.twist k).1
  have : Nonempty (B (r k)) := ⟨(hex.twist k).2.some ⟨k, rfl⟩⟩
  rw [hc k] at h
  have hb : (b (r k) : ℝ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := B (r k))).ne'
  exact mul_right_cancel₀ hb (mul_right_cancel₀ (by exact_mod_cast hd : (R.d : ℝ) ≠ 0) h)

/-- Orthogonality for a permutation carrying a common nontrivial multiplier. -/
theorem tsum_cancel {A : Type*} (v : A → ℂ) (σ : Equiv.Perm A) (w : Circle) (hw : w ≠ 1)
    (h : ∀ k, v (σ k) = (w : ℂ) * v k) : (∑' k, v k) = 0 := by
  have he : (∑' k, v k) = (w : ℂ) * ∑' k, v k := by
    rw [← tsum_mul_left]
    exact (σ.tsum_eq v).symm.trans (tsum_congr h)
  have h0 : ((w : ℂ) - 1) * (∑' k, v k) = 0 := by rw [sub_mul, one_mul, ← he, sub_self]
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (fun h1 => hw (Subtype.ext h1)))

/-- Localization onto the neutral obstruction and sizes of its fibres. -/
theorem localization_map (hex : Exact p R r ha l) :
    ∃ g : Kernel p → Neutral p R ha, (∀ k, (g k).val = orbit p (l k)) ∧
      Function.Surjective g ∧ (∀ d, Finite {j // g j = d}) ∧
      ∀ k, Nat.card {j // g j = g k} = b (r k) := by
  let g : Kernel p → Neutral p R ha := fun k =>
    ⟨orbit p (l k), (hex.image _).mpr ⟨k, rfl⟩⟩
  have hg : Function.Surjective g := by
    intro d
    obtain ⟨k, hk⟩ := (hex.image d.val).mp d.property
    exact ⟨k, Subtype.ext hk⟩
  have he (k : Kernel p) : Nonempty ({j // g j = g k} ≃ B (r k)) := by
    obtain ⟨e⟩ := (hex.twist k).2
    exact ⟨(Equiv.subtypeEquivRight (fun j => show g j = g k ↔
      orbit p (l j) = orbit p (l k) from Subtype.ext_iff)).trans e⟩
  refine ⟨g, fun _ => rfl, hg, ?_, fun k => Nat.card_congr (he k).some⟩
  intro d
  obtain ⟨k, rfl⟩ := hg d
  have := (hex.twist k).1
  exact Finite.of_equiv _ (he k).some.symm

/-- The support of a rational summand can meet only orbits seen by the
compact support of the test with trivial character. -/
theorem rational_summable (hl : Localization p R r l) (g : Kernel p → Neutral p R ha)
    (hg : ∀ k, (g k).val = orbit p (l k)) (hfin : ∀ d, Finite {k // g k = d})
    (good : Good p R dx 1 (fixedAverage M.dz f))
    (hinc : letI := dx.topology
            ∀ C : Set (Space p), IsCompact C →
              {d : Neutral p R ha | ∃ c ∈ C, orbit p c = d.val}.Finite) :
    Summable (fun k => signedTerm M ω f (r k)) := by
  let := dx.topology
  let C := tsupport (integrand p R 1 (fixedAverage M.dz f))
  have hs := hinc C good.2.1
  apply summable_of_hasFiniteSupport
  refine (hs.biUnion (fun d _ => Set.finite_coe_iff.mp (hfin d))).subset ?_
  intro k hk
  refine Set.mem_iUnion₂.mpr ⟨g k, ?_, rfl⟩
  by_contra hmiss
  apply hk
  have hz (x : AdelicGroupPoints F G) :
      fixedAverage M.dz f (adelicEndpoint θ (r k).val x) = 0 := by
    obtain ⟨c, hc, _⟩ := ha.2.2.2.1 (l k) x
    have hnot : c ∉ C := fun h =>
      hmiss ⟨c, h, ((Quot.sound ⟨x, hc⟩ : orbit p (l k) = orbit p c).symm.trans (hg k).symm)⟩
    have hδ := endpoint_eq p c (adelicCosetEndpoint hG θ p.val c) (hl.translate k x c hc)
    rw [← hδ, ← norm_eq_zero, ← norm_integrand p R 1]
    exact norm_eq_zero.mpr (image_eq_zero_of_notMem_tsupport hnot)
  have hzero : orbitIntegrand (r k) ω (fixedAverage M.dz f) = fun _ => 0 := by
    funext a
    rw [orbitIntegrand, hz, mul_zero]
  simp [signedTerm, EllipticMeasures.orbital, hzero]

/-- A kernel element visible to the character forces cancellation over a
whole localization fibre, including the covolumes and the rational signs. -/
theorem fibre_zero (hsign : OrbitalSignStatement.{u}) (hl : Localization p R r l)
    (hex : Exact p R r ha l) {ν : Fibres p dx} (hm : RationalMeasures p r l dx M ν)
    (a : ℝ) (hd : R.d ≠ 0) (hv : ∀ k, a = M.tau (r k) * b (r k) * R.d)
    (d : Neutral p R ha) (ht : let A := {k // orbit p (l k) = d.val}
      (∀ k : A, ¬TrivialOnStable ω (r k.val)) ∨
      ∃ w : Circle, w ≠ 1 ∧ ∃ σ : Equiv.Perm A, ∀ k : A,
        TrivialOnStable ω (r k.val) ∧
        ∃ u, (l (σ k).val).IsTranslate u (l k.val) ∧ ω u = w) :
    (∑' k : {k // orbit p (l k) = d.val}, signedTerm M ω f (r k.val)) = 0 := by
  rcases ht with hn | ⟨w, hw, σ, hσ⟩
  · refine (tsum_congr (g := fun _ => (0 : ℂ)) ?_).trans tsum_zero
    intro k
    rw [signedTerm, M.orbital_zero _ _ _ (hn k), mul_zero]
  refine tsum_cancel _ σ w hw ?_
  intro k
  obtain ⟨hk, u, hu, he⟩ := hσ k
  have htau := tau_eq p R r ha l M hex a hd hv k.val (σ k).val
    ((σ k).property.trans k.property.symm)
  have hs := ((hsign hG θ p.val p.property.1).2.2 _ _ (hl.endpoint (σ k).val)).2
    u _ _ hu (hl.endpoint k.val)
  have ho := orbital_transport p R r l dx M (fixedAverage M.dz f) hl hm k.val (σ k).val
    hk (hσ (σ k)).1 u hu
  unfold signedTerm
  rw [htau, hs, ho, he]
  ring

/-- An empty matching fibre gives zero after regrouping the rational series. -/
theorem empty_fibre (hmatch : PoissonMatchingStatement.{u})
    (htransport : PoissonTransportStatement.{u}) (hθ : IsQuasiSemisimple θ 1)
    (hs : SplitRegular θ) (hc : R.CharacterProperties) (hw : TrivialOnRational ω)
    (hempty : ¬ Nonempty (Matching p R ω))
    (hsign : OrbitalSignStatement.{u}) (hl : Localization p R r l)
    (hex : Exact p R r ha l) {ν : Fibres p dx} (hm : RationalMeasures p r l dx M ν)
    (a : ℝ) (hd : R.d ≠ 0) (hv : ∀ k, a = M.tau (r k) * b (r k) * R.d)
    (good : Good p R dx 1 (fixedAverage M.dz f))
    (hinc : letI := dx.topology
            ∀ C : Set (Space p), IsCompact C →
              {d : Neutral p R ha | ∃ c ∈ C, orbit p c = d.val}.Finite) :
    HasSum (fun k => signedTerm M ω f (r k)) 0 := by
  have hn : ¬ ∀ x z, R.HasAmbientAb x z → R.ambientToClasses z = 1 → ω x = 1 :=
    fun h => hempty (hmatch hG θ hθ hs p R ha hc ω hw h)
  push Not at hn
  obtain ⟨x, z, hx, hz, hwx⟩ := hn
  have ht := htransport hG θ hθ hs p R ha r l hl hex ω hw x z hx hz hwx
  obtain ⟨g, hg, _, hfin, _⟩ := localization_map p R r ha l hex
  have hsum := rational_summable p R r ha l dx M (ω := ω) f hl g hg hfin good hinc
  have hzsum : (∑' k, signedTerm M ω f (r k)) = 0 := by
    rw [← (hsum.hasSum.tsum_fiberwise g).tsum_eq]
    refine (tsum_congr (g := fun _ => (0 : ℂ)) ?_).trans tsum_zero
    intro d
    let e := Equiv.subtypeEquivRight (fun k => show g k = d ↔ orbit p (l k) = d.val by
      rw [Subtype.ext_iff, hg])
    exact (e.tsum_eq (fun k => signedTerm M ω f (r k.val))).trans
      (fibre_zero p R r ha l dx M f hsign hl hex hm a hd hv d (ht d))
  exact hzsum ▸ hsum.hasSum

end Langlands.Stabilization.TwistedElliptic.Kappa.Poisson
