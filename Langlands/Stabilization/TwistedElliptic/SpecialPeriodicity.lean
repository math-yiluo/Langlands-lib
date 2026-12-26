import Langlands.Stabilization.TwistedElliptic.SpecialComparison

/-! # Periodicity of the special κ-orbital integrals and summability -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer

universe u

/-- Only finitely many continuous characters are trivial on a subgroup of finite index. -/
theorem finite_annihilator {A : Type*} [CommGroup A] [TopologicalSpace A]
    (N : Subgroup A) [N.FiniteIndex] :
    {χ : PontryaginDual A | ∀ x ∈ N, χ x = 1}.Finite := by
  let e : {χ : PontryaginDual A | ∀ x ∈ N, χ x = 1} → (A ⧸ N →* ℂˣ) := fun χ =>
    Circle.toUnits.comp (QuotientGroup.lift N (χ.val : A →* Circle)
      (fun x hx => χ.property x hx))
  refine Set.finite_coe_iff.mp (Finite.of_injective e ?_)
  intro χ ψ h
  apply Subtype.ext
  apply PontryaginDual.ext
  intro x
  have hx := congrArg (fun φ : A ⧸ N →* ℂˣ => ((φ (QuotientGroup.mk x) : ℂˣ) : ℂ)) h
  exact Subtype.ext hx

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R} {D : TwistedInnerForm θ L}

namespace TorusResolution

/-- Two characters with the same restriction differ by one matching the
trivial character. -/
theorem innerMatches_div {ω : Character G} {κ ψ : R.K} (hk : R.InnerMatches D κ ω)
    (hl : R.InnerMatches D ψ ω) : R.InnerMatches D (ψ / κ) 1 := by
  intro g z hz
  change R.bracket ψ z / R.bracket κ z = 1
  rw [hl g z hz, hk g z hz, div_self']

end TorusResolution

namespace Enlargement.Volume

variable (dx : P.Volume D)

/-- The κ-orbital integrals of `f` are covariant for every character under one
subgroup `U` of the classes whose join with the ambient image has finite index. -/
def Periodic (f : Test G) : Prop :=
  ∃ U : Subgroup R.ClassH0, (R.ambientToClasses.range ⊔ U).FiniteIndex ∧
    ∀ (κ : R.K) (u : R.ClassH0), u ∈ U → dx.orbital κ f = (κ u : ℂ) * dx.orbital κ f

theorem eq_one_of_periodic {f : Test G} {U : Subgroup R.ClassH0}
    (hc : ∀ (κ : R.K) (u : R.ClassH0), u ∈ U → dx.orbital κ f = (κ u : ℂ) * dx.orbital κ f)
    {κ : R.K} (hκ : dx.orbital κ f ≠ 0) {u : R.ClassH0} (hu : u ∈ U) : κ u = 1 :=
  Subtype.ext (mul_right_cancel₀ hκ ((hc κ u hu).symm.trans (one_mul _).symm))

/-- Periodicity leaves only finitely many nonzero terms in the character sum,
once the matching characters for the trivial character lie in `K₁`. -/
theorem finite_support (ω : Character G) (f : Test G)
    (hd : ∀ κ : R.K, R.InnerMatches D κ 1 → κ ∈ R.K₁) (h : dx.Periodic f) :
    (Function.support fun κ : R.Fibre D ω => dx.orbital κ.val f).Finite := by
  obtain ⟨U, hU, hc⟩ := h
  rcases Set.eq_empty_or_nonempty
    (Function.support fun κ : R.Fibre D ω => dx.orbital κ.val f) with he | ⟨κ₀, h₀⟩
  · rw [he]
    exact Set.finite_empty
  have hS := finite_annihilator (R.ambientToClasses.range ⊔ U)
  refine Set.Finite.subset (Set.Finite.preimage
    (f := fun κ : R.Fibre D ω => κ.val / κ₀.val) ?_ hS) ?_
  · intro a _ b _ hab
    exact Subtype.ext (div_left_injective hab)
  · intro κ hκ
    have hk1 : κ.val / κ₀.val ∈ R.K₁ := hd _ (R.innerMatches_div κ₀.property κ.property)
    intro x hx
    obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup.mp hx
    obtain ⟨w, rfl⟩ := hy
    change (κ.val / κ₀.val) (R.ambientToClasses w * z) = 1
    rw [map_mul, hk1 w, one_mul]
    change κ.val z / κ₀.val z = 1
    rw [eq_one_of_periodic dx hc hκ hz, eq_one_of_periodic dx hc h₀ hz, div_one]

theorem summable_of_periodic (ω : Character G) (f : Test G)
    (hd : ∀ κ : R.K, R.InnerMatches D κ 1 → κ ∈ R.K₁) (h : dx.Periodic f) :
    Summable fun κ : R.Fibre D ω => dx.orbital κ.val f :=
  summable_of_hasFiniteSupport (dx.finite_support ω f hd h)

end Enlargement.Volume

/-- A sufficient condition for summability in the setting of Labesse (2004), V.3.
It asks for periodicity of the special κ-orbital integrals of a test function and
of each fixed central average at an elliptic special point. -/
def SpecialPeriodicityStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) {q : Geom L.group} {M : StableModel L q}
    {R : TorusResolution M.i} {P : Enlargement M R} (dx : P.Volume D),
    D.IsSpecialPoint q → M.Elliptic → IsQuasiSemisimple θ 1 → SplitRegular θ → dx.Tamagawa →
    ∀ f : Test G, IsTest hG f →
      dx.Periodic f ∧ ∀ dz : Measure (positiveTwistedCentre θ),
        IsTwistedHaar hG θ dz → dx.Periodic (fixedAverage dz f)

/-- Proposition V.3.1 with convergence, from periodicity and the inputs of
`Enlargement.Volume.comparison_of_summable`. -/
theorem specialComparison_of_periodicity (hp : SpecialPeriodicityStatement.{u})
    (ho : SpecialObstructionStatement.{u}) (hsp : SpecialSpaceStatement.{u})
    (hl : LanglandsCriterionStatement.{u}) (ht : RationalTransportStatement.{u})
    (ha : AdelicAbelianizationStatement.{u}) (hb : SpecialBracketStatement.{u})
    (hm : SpecialMeasureStatement.{u}) : SpecialComparisonStatement.{u} := by
  intro F _ _ G hG θ L D q M R P dx hq he hqs hsr hdx ω f _ hf
  obtain ⟨hp₁, hp₂⟩ := hp hG D dx hq he hqs hsr hdx f hf
  have hd := (hb hG D R hq).2.1
  refine ⟨dx.comparison_of_summable ω f hG hq he hdx
    (dx.summable_of_periodic ω f hd hp₁) ho hsp hl ht ha hb hm, fun dz hz => ?_⟩
  exact dx.comparison_of_summable ω (fixedAverage dz f) hG hq he hdx
    (dx.summable_of_periodic ω _ hd (hp₂ dz hz)) ho hsp hl ht ha hb hm

end Langlands.Stabilization.TwistedElliptic
