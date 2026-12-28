import Langlands.Stabilization.TwistedElliptic.PoissonCancellation
import Langlands.Stabilization.TwistedElliptic.PeriodInversion

/-! # Signed Poisson summation from localization and disintegration -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer Kappa

universe u

namespace Kappa.Poisson

/-- Regroup finitely supported orbit integrals with the multiplicity of each fibre. -/
theorem sum_over_fibres {A D : Type*} (g : A → D) (hg : Function.Surjective g)
    (fin : ∀ d, Finite {a // g a = d}) (f : A → ℂ) (j : D → ℂ) (c : ℂ)
    (hs : (Function.support j).Finite)
    (h : ∀ a, (Nat.card {x // g x = g a} : ℂ) * f a = c * j (g a)) :
    HasSum f (c * ∑' d, j d) := by
  classical
  have he (d : D) (a : A) (ha : g a = d) :
      f a = c * j d / (Nat.card {x // g x = d} : ℂ) := by
    subst d
    have := fin (g a)
    have : Nonempty {x // g x = g a} := ⟨a, rfl⟩
    apply (eq_div_iff (by exact_mod_cast (Nat.card_pos (α := {x // g x = g a})).ne')).mpr
    rw [mul_comm, h]
  have sum : Summable f := by
    apply summable_of_hasFiniteSupport
    refine (hs.biUnion (fun d _ => Set.finite_coe_iff.mp (fin d))).subset ?_
    intro a ha
    refine Set.mem_iUnion₂.mpr ⟨g a, ?_, rfl⟩
    intro hz
    apply ha
    rw [he (g a) a rfl, hz, mul_zero, zero_div]
  have hp (d : D) : (∑' a : {a // g a = d}, f a.val) = c * j d := by
    have := fin d
    have : Nonempty {a // g a = d} := nonempty_subtype.mpr (hg d)
    let := Fintype.ofFinite {a // g a = d}
    rw [tsum_fintype]
    simp only [fun a : {a // g a = d} => he d a.val a.property, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    exact mul_div_cancel₀ _ (by exact_mod_cast Fintype.card_ne_zero)
  have ht := sum.hasSum.tsum_fiberwise g
  have heq : (∑' a, f a) = c * ∑' d, j d := by
    rw [← ht.tsum_eq, ← tsum_mul_left]
    exact tsum_congr hp
  exact heq ▸ sum.hasSum

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {hG : IsConnectedReductive G} {θ : G ≅ G}
  (p : EllipticPoint hG θ) (R : Resolution p) (r : Kernel p → EllipticPoint hG θ)
  (ha : R.Abelianization) (l : Kernel p → Space p) (dx : Volume p) (M : EllipticMeasures hG θ)
  {ω : Character G} (κ : Matching p R ω) (f : Test G)

include ha κ in
theorem trivial_at (hl : Localization p R r l) (k : Kernel p) : TrivialOnStable ω (r k) := by
  intro g hg
  have he := pairing_translate p R ha κ.val ω κ.property ((hl.stabilizer k g).mpr hg)
  exact mul_left_cancel (he.symm.trans (mul_one _).symm)

include ha in
theorem integrand_at (hs : OrbitalSignStatement.{u}) (hl : Localization p R r l)
    (k : Kernel p) (g : AdelicGroupPoints F G) (c : Space p) (hc : (l k).IsTranslate g c) :
    integrand p R κ.val f c =
      ((OrbitalSign.value θ (adelicPoint (r k).val)).val : ℂ) *
      ((ω g : ℂ) * f (adelicEndpoint θ (r k).val g)) := by
  have hx := hl.translate k g c hc
  have hδ := endpoint_eq p c (adelicCosetEndpoint hG θ p.val c) hx
  have hsign := ((hs hG θ p.val p.property.1).2.2 _ _ (hl.endpoint k)).2 g c _ hc hx
  have hpair : pairing p R κ.val (l k) = 1 := by
    change κ.val (relative p R (l k)) = 1
    rw [hl.principal, map_one]
  unfold integrand weight sign
  rw [pairing_translate p R ha κ.val ω κ.property hc, hpair, one_mul, hδ, ← hsign, mul_assoc]

include ha in
theorem piece_at (hs : OrbitalSignStatement.{u}) (hl : Localization p R r l)
    {ν : Fibres p dx} (hm : RationalMeasures p r l dx M ν) (k : Kernel p) :
    piece p dx ν (integrand p R κ.val f) (orbit p (l k)) =
      ((OrbitalSign.value θ (adelicPoint (r k).val)).val : ℂ) * M.orbital (r k) ω f := by
  let := dx.topology
  let := borel (Space p)
  let := borel (RationalOrbit (r k))
  obtain ⟨y, hy, hym, he⟩ := hm k
  unfold piece EllipticMeasures.orbital
  rw [he, hym.integral_map, ite_eq_left (trivial_at p R r ha l κ hl k), ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with a
  have hy' := hy a.out
  change (l k).IsTranslate a.out (y (Quotient.mk _ a.out)) at hy'
  rw [Quotient.out_eq] at hy'
  exact integrand_at p R r ha l κ f hs hl k a.out (y a) hy'

/-- Exactness supplies finite fibres of the localization onto the neutral obstruction. -/
theorem rational_sum (hs : OrbitalSignStatement.{u}) (hl : Localization p R r l)
    (hex : Exact p R r ha l) {de : Haar p R} {ν : Fibres p dx}
    (hm : RationalMeasures p r l dx M ν) (t : ℝ) (hd : R.d ≠ 0)
    (hv : ∀ k, de.real Set.univ * t = M.tau (r k) * b (r k) * R.d)
    (hf : (Function.support (fun d : Neutral p R ha =>
      piece p dx ν (integrand p R κ.val (fixedAverage M.dz f)) d.val)).Finite) :
    HasSum (fun k => signedTerm M ω f (r k))
      ((t : ℂ) / R.d * ((de.real Set.univ : ℂ) *
        density p R ha dx ν (integrand p R κ.val (fixedAverage M.dz f)) 1)) := by
  obtain ⟨g, hloc, hg, hfin, hc⟩ := localization_map p R r ha l hex
  rw [← mul_assoc]
  refine sum_over_fibres g hg hfin _ _ _ hf ?_
  intro k
  have hvol : (de.real Set.univ : ℂ) * t = (M.tau (r k) : ℂ) * b (r k) * R.d := by
    exact_mod_cast hv k
  have hscale : (t : ℂ) / R.d * de.real Set.univ = (M.tau (r k) : ℂ) * b (r k) := by
    rw [div_mul_eq_mul_div, mul_comm (t : ℂ), hvol, mul_div_cancel_right₀ _ (by exact_mod_cast hd)]
  change _ = _ * piece p dx ν _ (g k).val
  rw [hc k, hscale, hloc k, piece_at p R r ha l dx M κ _ hs hl hm]
  unfold signedTerm
  ring

/-- Twisting a matching character by the dual of the obstruction group inserts
exactly its value on the obstruction into the integrand. -/
theorem twist_integrand (e : PontryaginDual R.E ≃ₜ* R.K₁)
    (he : ∀ (χ : PontryaginDual R.E) (x : R.ClassH0),
      (e χ).val x = χ (QuotientGroup.mk' R.ambientToClasses.range x))
    (χ : PontryaginDual R.E) (c : Space p) :
    integrand p R (κ.val * (e χ).val) f c =
      (χ (obstruction p R ha (orbit p c)) : ℂ) * integrand p R κ.val f c := by
  have hp : pairing p R (κ.val * (e χ).val) c =
      pairing p R κ.val c * χ (obstruction p R ha (orbit p c)) := by
    change κ.val (relative p R c) * (e χ).val (relative p R c) = _
    rw [he]
    rfl
  unfold integrand weight
  rw [hp, Circle.coe_mul]
  ring

/-- Reindex along the whole matching fibre before applying compact inversion. -/
theorem character_sum (hc : R.CharacterProperties) (hdet : Detects p R)
    {de : Haar p R} {ν : Fibres p dx} (hm : Compatible p R r ha l dx M de ν)
    (hu : SmoothDensity p R ha dx M ν) (hf : IsTest hG f)
    (good : Good p R dx κ.val (fixedAverage M.dz f)) :
    HasSum (fourierTerm p R dx M ω f)
      ((de.real Set.univ : ℂ) * density p R ha dx ν
        (integrand p R κ.val (fixedAverage M.dz f)) 1) := by
  let := dx.topology
  let := borel (Space p)
  let := borel R.E
  let : BorelSpace R.E := ⟨rfl⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, hcpt, e, he⟩ := hc
  have : CompactSpace R.E := hcpt
  have : de.IsHaarMeasure := hm.1
  let φ := integrand p R κ.val (fixedAverage M.dz f)
  obtain ⟨hcφ, _, hw⟩ := hm.2.2.2 φ good.1 good.2.1
  obtain ⟨U, hU⟩ := hu κ.val f hf
  let b := e.toMulEquiv.toEquiv.trans (matchEquiv p R hdet κ)
  apply b.hasSum_iff.mp
  refine (period_inversion U de (density p R ha dx ν φ) hcφ hU).congr_fun ?_
  intro χ
  change orbital p R dx (κ.val * (e χ).val) (fixedAverage M.dz f) = _
  refine Eq.trans ?_ (hw (fun x => (χ x : ℂ)) (continuous_subtype_val.comp χ.continuous))
  apply integral_congr_ae
  filter_upwards with c
  exact twist_integrand p R ha κ _ e he χ c

end Kappa.Poisson

open Kappa.Poisson

/-- The signed orbital identity with the full matching fibre and the original normalization. -/
theorem orbitalPoissonReduction : OrbitalPoissonReductionStatement.{u} := by
  intro hap hab hchar hind hmeas hsign horb hex hmatch htransport hdis hvol F _ _ G hG θ hθ hs p R
  have hd := detects_of_approximation hap p R
  refine ⟨hd, ?_⟩
  intro dx hx M t ht r hr ω f hw hf
  have ha := hab hG θ p.val p.property.1 R
  have hc := (hchar hG θ p.val p.property.1 R).1
  have hreg := ((hmeas hG θ p.val p.property.1).2 dx hx).1
  obtain ⟨l, hl, he⟩ := hex hG θ hθ hs p R ha r hr
  obtain ⟨de, ν, hcomp, hu, hinc⟩ := hdis hG θ hθ hs p R ha hc r l hl he dx hx hreg M
  have hv := hvol hG θ hθ hs p R ha hc r l hl he dx hx M t ht de ν hcomp
  have := (hind hG θ p.val p.property.1 R).1
  have hne : R.d ≠ 0 := (Nat.card_pos (α := R.DegreeOneCokernel)).ne'
  by_cases hm : Nonempty (Matching p R ω)
  · obtain ⟨κ⟩ := hm
    have good := (((horb hG θ hθ hs p dx hx).2 R κ.val).2 f hf).2 M.dz M.split
    have hfourier := character_sum p R r ha l dx M κ f hc hd hcomp hu hf good
    have hfin := (hcomp.2.2.2 _ good.1 good.2.1).2.1 1
    refine ⟨hfourier.summable, ?_⟩
    rw [fourierSum, hfourier.tsum_eq]
    exact rational_sum p R r ha l dx M κ f hsign hl he hcomp.2.1 t hne hv hfin
  · have : IsEmpty (Matching p R ω) := not_nonempty_iff.mp hm
    have good := (((horb hG θ hθ hs p dx hx).2 R 1).2 f hf).2 M.dz M.split
    refine ⟨Summable.of_finite, ?_⟩
    rw [fourierSum, tsum_empty, mul_zero]
    exact empty_fibre p R r ha l dx M f hmatch htransport hθ hs hc hw hm hsign hl he
      hcomp.2.1 _ hne hv good hinc

end Langlands.Stabilization.TwistedElliptic
