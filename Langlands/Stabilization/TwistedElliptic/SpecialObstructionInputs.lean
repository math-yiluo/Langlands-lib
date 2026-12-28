import Langlands.Stabilization.TwistedElliptic.SpecialFactorization
import Langlands.Stabilization.TwistedElliptic.ThreeToriKernel

/-! # Cohomological inputs to the variation argument of V.3.1 -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField NumberField.AdeleRing

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R} {D : TwistedInnerForm θ L}
  {x y : WidePoints P.H} {δ : AdelicGroupPoints F G}

/-- A relative adelic cycle supported on the finite adeles. -/
def TorusResolution.TrivialAtInfinity (R : TorusResolution M.i) (c : R.tori.adelic.cycles) : Prop :=
  ∀ v : NumberField.InfinitePlace F,
    (∀ p, atInfinity R.Ssc.toGrp v (c.val.1 p) = 1) ∧
    (∀ σ, atInfinity R.Tsc.toGrp v (c.val.2.1 σ) = 1) ∧
    atInfinity R.V.toGrp v c.val.2.2 = 1

/-- The approximation step of IV.1.2 before passing to the cokernel. -/
def RelativeClassApproximationStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (_hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) {q : Geom L.group} {M : StableModel L q}
    (R : TorusResolution M.i), D.IsSpecialPoint q → ∀ t : R.AdelicH0,
    ∃ (c e : R.tori.adelic.cycles) (u : R.AmbientH0), R.TrivialAtInfinity c ∧
      R.tori.projection.triples e.val = 1 ∧
      t = R.tori.adelic.classOf c * R.tori.adelic.classOf e * R.fromAmbient.onH0 u

namespace Enlargement.Factorization

/-- The three adelic components before projecting to adelic classes. -/
def adelicTriple (A : P.Factorization D x)
    (d : Gal F × Gal F → WidePoints R.Ssc.toGrp) (w : Gal F → WidePoints R.Tsc.toGrp) :
    R.tori.adelic.Triples := (d, w, wideMap P.v A.t)

/-- A solution to the two defect equations with its unprojected cochain. -/
def Computes (A : P.Factorization D x) (z : R.tori.adelic.Triples) : Prop :=
  A.StableEquation z.1 ∧ A.AmbientEquation z.2.1 ∧ z.2.2 = wideMap P.v A.t

end Enlargement.Factorization

/-- The differential depends only on the common geometric cochains in IV.2. -/
def TransporterDifferentialStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    {θ : G ≅ G} {L : QuasiSplitChart F} (D : TwistedInnerForm θ L)
    {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
    (P : Enlargement M R), D.IsSpecialPoint q → ∀ {x y : WidePoints P.H}
      (A : P.Factorization D x) (B : P.Factorization D y),
      A.U = B.U → A.z = B.z → A.b = B.b → ∀ z z' : R.tori.adelic.Triples,
      A.Computes z → B.Computes z' → R.tori.adelic.differential z = R.tori.adelic.differential z'

/-- Realize the action of a finite-adelic class on an admissible transporter.
The adelic representative may change by a boundary. -/
def FiniteTransporterRealizationStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (_hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) {q : Geom L.group} {M : StableModel L q}
    {R : TorusResolution M.i} (P : Enlargement M R), D.IsSpecialPoint q →
    ∀ (δ : AdelicGroupPoints F G) (x : WidePoints P.H), P.IsTransporter D δ x →
    ∀ (A : P.Factorization D x) (z : R.tori.adelic.Triples), A.Computes z →
    ∀ c : R.tori.adelic.cycles, R.TrivialAtInfinity c →
    ∃ (y : WidePoints P.H) (B : P.Factorization D y) (c' : R.tori.adelic.cycles),
      P.Admissible D y ∧ (∀ v, atInfinity P.H v y = atInfinity P.H v x) ∧
      R.tori.adelic.classOf c' = R.tori.adelic.classOf c ∧ B.Computes (z * c'.val)

namespace Enlargement

theorem exists_computes (ht : TransporterClassStatement.{u}) (hq : D.IsSpecialPoint q)
    (hx : P.IsTransporter D δ x) (A : P.Factorization D x) :
    ∃ z, A.Computes z := by
  obtain ⟨c, h⟩ := (ht D P δ x hq hx).2
  obtain ⟨d, w, _, _, hs, hw, _⟩ := ((h A).1 c).mpr rfl
  exact ⟨A.adelicTriple d w, hs, hw, rfl⟩

/-- A raw solution of the equations gives a lift of the assigned class of the coset. -/
theorem lift_of_computes (ht : TransporterClassStatement.{u}) (hq : D.IsSpecialPoint q)
    (hd : P.Descent D) {a : P.Space D} (ha : Quotient.mk _ x = a.val)
    (A : P.Factorization D x) {z : R.tori.adelic.Triples} (hz : A.Computes z) :
    ∃ t : R.tori.lifts, t.val = z ∧ R.tori.projectedClass t = P.classOf D a := by
  have hx := (((hd.2.2 a).2 x ha).1 (P.endpoint D a)).mpr rfl
  obtain ⟨c, h⟩ := (ht D P _ x hq hx).2
  obtain ⟨d, w, v⟩ := z
  obtain ⟨hs, hw, hv⟩ := hz
  change v = _ at hv
  subst v
  obtain ⟨hd', hw', hc⟩ := (h A).2 d w hs hw
  let t : R.tori.lifts := ⟨A.adelicTriple d w, ⟨⟨hd', hw'⟩, hc⟩⟩
  have he : A.Represents (R.tori.projectedClass t) := ⟨d, w, hd', hw', hs, hw, hc, rfl⟩
  obtain ⟨B, hb⟩ := ((hd.2.2 a).2 x ha).2
  exact ⟨t, rfl, (((h A).1 _).mp he).trans (((h B).1 _).mp hb).symm⟩

theorem class_ratio_mem (hc : SpecialCentreStatement.{u}) (ht : TransporterClassStatement.{u})
    (he : TransporterDifferentialStatement.{u}) (hq : D.IsSpecialPoint q) (hd : P.Descent D)
    (a b : P.Space D) : P.classOf D b / P.classOf D a ∈ R.tori.projection.onH0.range := by
  obtain ⟨x, ha, hx, _⟩ : P.HasImage D a (P.image D a) := Classical.epsilon_spec (hd.2.2 a).1.exists
  obtain ⟨y, hb, hy, _⟩ : P.HasImage D b (P.image D b) := Classical.epsilon_spec (hd.2.2 b).1.exists
  obtain ⟨A, B, hU, hz, hB⟩ := exists_aligned_factorizations hc hq hd ht hx hy
  obtain ⟨w, hw⟩ := exists_computes ht hq hx A
  obtain ⟨w', hw'⟩ := exists_computes ht hq hy B
  obtain ⟨t, rfl, hta⟩ := lift_of_computes ht hq hd ha A hw
  obtain ⟨s, rfl, hsb⟩ := lift_of_computes ht hq hd hb B hw'
  rw [← hta, ← hsb]
  exact R.tori.div_mem_range_of_differential_eq s t (he D P hq A B hU hz hB _ _ hw hw').symm

/-- A change by a finite-adelic cycle on the transporter equations gives the
corresponding change on the quotient space, preserving all infinite endpoints. -/
theorem realize_finite_cycle (ht : TransporterClassStatement.{u})
    (hf : FiniteTransporterRealizationStatement.{u}) (hG : IsConnectedReductive G)
    (hq : D.IsSpecialPoint q) (hd : P.Descent D) (a : P.Space D)
    (c : R.tori.adelic.cycles) (hc : R.TrivialAtInfinity c) :
    ∃ b : P.Space D,
      (∀ v : NumberField.InfinitePlace F,
        AdelicGroupPoints.atInfinitePlace F G v (P.endpoint D b) =
        AdelicGroupPoints.atInfinitePlace F G v (P.endpoint D a)) ∧
      P.classOf D b = P.classOf D a * R.tori.projection.onH0 (R.tori.adelic.classOf c) := by
  obtain ⟨x, ha, hx, A, _⟩ : P.HasImage D a (P.image D a) :=
    Classical.epsilon_spec (hd.2.2 a).1.exists
  obtain ⟨z, hz⟩ := exists_computes ht hq hx A
  obtain ⟨y, B, c', hy, hinf, he, hB⟩ := hf hG D P hq _ x hx A z hz c hc
  obtain ⟨b, hb⟩ := (hd.1 y).mp hy
  have hby := (((hd.2.2 b).2 y hb).1 (P.endpoint D b)).mpr rfl
  refine ⟨b, fun v => endpoint_eq_at_infinity hG hby hx v (hinf v), ?_⟩
  obtain ⟨t, rfl, ht'⟩ := lift_of_computes ht hq hd ha A hz
  obtain ⟨s, hs, hs'⟩ := lift_of_computes ht hq hd hb B hB
  rw [← ht', ← hs', ← he]
  let X : R.tori.classes.cycles := ⟨R.tori.projection.triples t.val, t.property.2⟩
  let Y : R.tori.classes.cycles := ⟨R.tori.projection.triples s.val, s.property.2⟩
  change R.tori.classes.classOf Y = R.tori.classes.classOf X *
    R.tori.classes.classOf (R.tori.projection.cycles c')
  rw [← map_mul]
  apply congrArg
  apply Subtype.ext
  exact (congrArg R.tori.projection.triples hs).trans (map_mul _ _ _)

theorem variation_of_inputs (hc : SpecialCentreStatement.{u}) (ht : TransporterClassStatement.{u})
    (he : TransporterDifferentialStatement.{u}) (hr : RelativeClassApproximationStatement.{u})
    (hf : FiniteTransporterRealizationStatement.{u}) (hG : IsConnectedReductive G)
    (hq : D.IsSpecialPoint q) (hd : P.Descent D) : P.Variation D := by
  refine ⟨class_ratio_mem hc ht he hq hd, ?_⟩
  intro a t
  obtain ⟨c, e, u, hfin, hdiag, rfl⟩ := hr hG D R hq t
  obtain ⟨b, hinf, hb⟩ := realize_finite_cycle ht hf hG hq hd a c hfin
  have hd' : R.tori.projection.onH0 (R.tori.adelic.classOf e) = 1 := by
    have h : R.tori.projection.cycles e = 1 := Subtype.ext hdiag
    change R.tori.classes.classOf (R.tori.projection.cycles e) = 1
    rw [h, map_one]
  refine ⟨b, hinf, u⁻¹, ?_⟩
  rw [hb, map_mul, map_mul, hd', mul_one, map_inv]
  change (R.tori.projection.onH0 (R.fromAmbient.onH0 u))⁻¹ = _
  rw [← mul_assoc, div_mul_eq_div_div, div_self', one_div]

end Enlargement

/-- Reduction of both cohomological inputs of V.3.1. -/
def SpecialObstructionReductionStatement : Prop :=
  ThreeToriKernelFinitenessStatement.{u} → SpecialCentreStatement.{u} →
  SpecialSpaceStatement.{u} → TransporterClassStatement.{u} →
  TransporterDifferentialStatement.{u} → RelativeClassApproximationStatement.{u} →
  FiniteTransporterRealizationStatement.{u} → SpecialObstructionStatement.{u}

theorem specialObstructionStatement_of_inputs : SpecialObstructionReductionStatement.{u} := by
  intro hk hc hs ht he hr hf F _ _ G hG θ L D q M R hq
  refine ⟨R.separation_iff_finite_kerOne.mpr (hk R.tori), fun P => ?_⟩
  exact Enlargement.variation_of_inputs hc ht he hr hf hG hq (hs hG D P hq).1

end Langlands.Stabilization.TwistedElliptic
