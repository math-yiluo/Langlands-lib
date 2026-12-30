import Langlands.Stabilization.TwistedElliptic.CriterionTateInjection
import Langlands.Stabilization.TwistedElliptic.FundamentalTateProof
import Langlands.ClassFieldTheory.Global.IdeleCoefficientSequence
import Langlands.ClassFieldTheory.Global.IdeleSemilocal
import Langlands.ClassFieldTheory.Global.LocalClassExtension
import Langlands.ClassFieldTheory.Local.FundamentalConsequencesProof

/-! # Injectivity in degree two for the diagonal of a lattice tensored with units -/

noncomputable section
universe u

open CategoryTheory NumberField
open scoped MonoidalCategory

namespace Langlands.Stabilization.TwistedElliptic.Adelic

open Global Global.CompletionPadic Global.AdelicFunctoriality
open ClassFieldTheory.Global ClassFieldTheory.Local FundamentalClass Tate
open scoped Global.AdelicFunctoriality.FiniteExtension

set_option backward.isDefEq.respectTransparency false

/-- The diagonal of principal idèles induces an injection on second
cohomology after tensoring with a lattice that has no nonzero invariants
under a finite-place decomposition group. -/
def IdeleLatticeInjectionStatement : Prop :=
  ∀ {F E : Type u} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] (v : Global.FinitePlace F) (q : Global.FinitePlace E)
    [q.asIdeal.LiesOver v.asIdeal]
    (X : Rep.{u} IntegralScalar.{u} Gal(E/F)) [Module.Free IntegralScalar.{u} X],
    (∀ x : X, (∀ d : CompletionGalois v q, X.ρ (decompositionHom v q d) x = x) → x = 0) →
    Function.Injective
      (groupCohomology.map (MonoidHom.id Gal(E/F)) (principalIdeleCoefficients F E ⊗ₘ 𝟙 X) 2).hom

variable {F E : Type u} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E]

attribute [local instance] relativeIdeleAction relativeIdeleClassAction
  isGalois_adicCompletion FiniteExtension.local_finite

private theorem compatibility :
    LocalCompatibility (fun p _ => (localRelativeClassFormation.{u} p).choose)
      fundamentalClasses.{u} :=
  (fundamentalClass_exists (fun p _ => (localRelativeClassFormation.{u} p).choose)
    fun p _ => ⟨(localRelativeClassFormation.{u} p).choose_spec.2.1,
      (localRelativeClassFormation.{u} p).choose_spec.1⟩).choose_spec.2.2.2

private theorem lift_restriction {H : Type u} [Group H] (d : H →* Gal(E/F))
    (hd : Function.Injective d) (z : H × H → Ideles E)
    (hz : ∀ k l m, z (k * l, m) * z (k, l) = (d k • z (l, m)) * z (k, l * m))
    (y : RelativeIdeleCocycle F E) (hy : y.cohomologyClass = fundamentalClasses F E)
    (a : H → IdeleClassGroup (𝓞 E) E)
    (ha : ∀ k l, QuotientGroup.mk (z (k, l)) * a (k * l) =
      a k * (d k • a l) * y (d k, d l)) :
    ∃ w : groupCohomology (Rep.res d.range.subtype (relativeIdeleRepresentation F E)) 2,
      (groupCohomology.map (MonoidHom.id d.range)
        ((Rep.resFunctor d.range.subtype).map (ideleQuotientCoefficients F E)) 2).hom w =
      (groupCohomology.map d.range.subtype (𝟙 _) 2).hom (fundamentalClasses F E) := by
  let e := (MonoidHom.ofInjective hd).symm
  have he (g : d.range) : d (e g) = (g : Gal(E/F)) :=
    congrArg Subtype.val ((MonoidHom.ofInjective hd).apply_symm_apply g)
  let c : groupCohomology.cocycles₂ (Rep.res d.range.subtype (relativeIdeleRepresentation F E)) :=
    ⟨fun p => Additive.ofMul (z (e p.1, e p.2)), by
      rw [groupCohomology.mem_cocycles₂_iff]
      intro g h j
      change Additive.ofMul (z (e (g * h), e j)) + Additive.ofMul (z (e g, e h)) =
        Additive.ofMul (relativeIdeleAut F E g (z (e h, e j))) +
          Additive.ofMul (z (e g, e (h * j)))
      rw [map_mul, map_mul, ← ofMul_mul, ← ofMul_mul, hz, he]
      rfl⟩
  refine ⟨groupCohomology.H2π _ c, ?_⟩
  rw [← hy, groupCohomology.H2π_comp_map_apply]
  change _ = (groupCohomology.map d.range.subtype (𝟙 _) 2).hom
    (groupCohomology.H2π _ (NormalizedTwoCocycle.toCocycle₂ y))
  rw [groupCohomology.H2π_comp_map_apply, groupCohomology.H2π_eq_iff]
  refine ⟨fun g => Additive.ofMul (a (e g)), ?_⟩
  funext ⟨g, h⟩
  have hgh := ha (e g) (e h)
  rw [he, he] at hgh
  change (Additive.ofMul (relativeIdeleClassAut F E g (a (e h))) -
      Additive.ofMul (a (e (g * h))) + Additive.ofMul (a (e g)) :
        Additive (IdeleClassGroup (𝓞 E) E)) =
    Additive.ofMul (QuotientGroup.mk (z (e g, e h))) - Additive.ofMul (y (g, h))
  rw [map_mul e]
  apply Additive.toMul.injective
  simp only [toMul_add, toMul_sub, toMul_ofMul]
  have k : (QuotientGroup.mk (z (e g, e h)) : IdeleClassGroup (𝓞 E) E) =
      a (e g) * relativeIdeleClassAut F E g (a (e h)) * y (g, h) / a (e g * e h) :=
    eq_div_of_mul_eq' hgh
  rw [k]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div]
  abel

/-- The local fundamental class, supported at one finite place upstairs,
lifts the restricted global fundamental class. -/
theorem finite_fundamental_lift (v : Global.FinitePlace F) (q : Global.FinitePlace E)
    [q.asIdeal.LiesOver v.asIdeal] :
    let D := (decompositionHom v q).range
    ∃ w : groupCohomology (Rep.res D.subtype (relativeIdeleRepresentation F E)) 2,
      (groupCohomology.map (MonoidHom.id D)
        ((Rep.resFunctor D.subtype).map (ideleQuotientCoefficients F E)) 2).hom w =
      (groupCohomology.map D.subtype (𝟙 _) 2).hom (fundamentalClasses F E) := by
  have hI := (localRelativeClassFormation.{u} (residuePrime v)).choose_spec.2.1
  obtain ⟨⟨c, hc, -⟩, -⟩ := InvariantFamily.fundamentalClasses_of_relativeImages _ hI.2.1
    (padicField v) (q.adicCompletion E)
  obtain ⟨z, rfl⟩ := CompletionUnitCocycle.cohomologyClass_surjective v q c
  obtain ⟨y, hy⟩ := RelativeIdeleCocycle.cohomologyClass_surjective (fundamentalClasses F E)
  obtain ⟨a, ha⟩ := compatibility F E v q (CompletionUnitCocycle.toCocycle₂ z) y hc hy
  refine lift_restriction _ (decompositionHom_injective v q)
    (fun p => IdeleGroup.ofAdicCompletion (𝓞 E) E q (z p)) ?_ y hy a ha
  intro g h k
  have hz := congrArg (IdeleGroup.ofAdicCompletion (𝓞 E) E q) (z.cocycle g h k)
  rw [map_mul, map_mul] at hz
  rw [hz]
  exact congrArg (· * _) (relativeIdeleAut_decompositionHom_ofAdicCompletion v q g (z (h, k))).symm

set_option maxHeartbeats 800000 in
theorem ideleLatticeInjection : IdeleLatticeInjectionStatement.{u} := by
  intro F E _ _ _ _ _ _ v q _ X _ hx
  classical
  let D := (decompositionHom v q).range
  let _ := Fintype.ofFinite Gal(E/F)
  let _ := Fintype.ofFinite D
  let _ := Fintype.ofFinite (Gal(E/F) ⧸ D)
  obtain ⟨w, hw⟩ := finite_fundamental_lift v q
  have h : ∀ x : X, (∀ d : D, X.ρ d x = x) → x = 0 :=
    fun x h => hx x fun d => h ⟨_, d, rfl⟩
  exact tensor_injective_two_of_tate_lift D X (S := ideleCoefficientSequence F E)
    (ideleCoefficientSequence_shortExact F E) h
    (fundamentalClasses F E) (fundamentalTate F E) w hw

end Langlands.Stabilization.TwistedElliptic.Adelic
