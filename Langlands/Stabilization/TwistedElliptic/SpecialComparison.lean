import Langlands.Stabilization.TwistedElliptic.RationalTransport
import Langlands.Stabilization.TwistedElliptic.SpecialObstruction
import Langlands.Stabilization.TwistedElliptic.Prestabilization

/-! # The character sum at a special point and at its rational preimages -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer

universe u

/-- Pull characters back along a topological group isomorphism. -/
def pullCharacters {A B : Type u} [CommGroup A] [CommGroup B]
    [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalGroup A] [IsTopologicalGroup B]
    (C : A ≃ₜ* B) : PontryaginDual B ≃ PontryaginDual A where
  toFun := PontryaginDual.map (C : A →ₜ* B)
  invFun := PontryaginDual.map (C.symm : B →ₜ* A)
  left_inv κ := PontryaginDual.ext fun x => congrArg κ (C.apply_symm_apply x)
  right_inv κ := PontryaginDual.ext fun x => congrArg κ (C.symm_apply_apply x)

theorem pullCharacters_apply {A B : Type u} [CommGroup A] [CommGroup B]
    [TopologicalSpace A] [TopologicalSpace B] [IsTopologicalGroup A] [IsTopologicalGroup B]
    (C : A ≃ₜ* B) (κ : PontryaginDual B) (z : A) : pullCharacters C κ z = κ (C z) := rfl

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {hG : IsConnectedReductive G} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {P : Enlargement M R} {D : TwistedInnerForm θ L}

namespace Enlargement

private theorem compare_tests {X Y Z : Type u} (a : X → Y → Prop) (b : X → Z → Prop)
    (l : Y → Circle) (r : Z → Circle) (ω : X → Circle)
    (ha : ∀ g, ∃ y, a g y) (hb : ∀ g, ∃ z, b g z)
    (h : ∀ g y z, a g y → b g z → l y = r z) :
    (∀ g z, b g z → r z = ω g) ↔ (∀ g y, a g y → l y = ω g) := by
  constructor
  · intro hr g y hy
    obtain ⟨z, hz⟩ := hb g
    exact (h g y z hy hz).trans (hr g z hz)
  · intro hl g z hz
    obtain ⟨y, hy⟩ := ha g
    exact (h g y z hy hz).symm.trans (hl g y hy)

section

variable {p : EllipticPoint hG θ} {T : Kappa.Resolution p} {w : Geom L.group}
  {C : T.ClassH0 ≃ₜ* R.ClassH0} (hc : P.Compatible D T w C)
  (ha : T.Abelianization) (hi : ∀ g, ∃ z, R.HasInnerAb D g z)
  (ω : Character G)

include hc ha hi in
theorem matches_iff (κ : R.K) :
    R.InnerMatches D κ ω ↔ T.Matches (pullCharacters C κ) ω := by
  refine compare_tests T.HasAmbientAb (R.HasInnerAb D) (T.bracket (pullCharacters C κ))
    (R.bracket κ) ω ?_ hi ?_
  · obtain ⟨a, hA⟩ := ha.2.2.1
    exact fun g => ⟨a g, (hA g _).mpr rfl⟩
  · intro g z z' hz hz'
    exact (pullCharacters_apply C κ (T.ambientToClasses z)).trans (congrArg κ (hc.1 g z z' hz hz'))

/-- Pullback restricts to the full matching fibres, possibly empty. -/
def rationalFibre (hc : P.Compatible D T w C) (ha : T.Abelianization)
    (hi : ∀ g, ∃ z, R.HasInnerAb D g z) (ω : Character G) :
    R.Fibre D ω ≃ Kappa.Matching p T ω :=
  (pullCharacters C).subtypeEquiv (matches_iff (p := p) hc ha hi ω)

include hc ha in
theorem pairing_rational (κ : R.K) (c : Kappa.Space p) (a : P.Space D)
    (h : ∀ x, Quotient.mk _ x = a.val ↔ P.Corresponds D w c x) :
    P.pairing D κ a = Kappa.pairing p T (pullCharacters C κ) c := by
  have hz : T.HasAb c (Kappa.ab p T c) := Classical.epsilon_spec (ha.2.1 c).exists
  exact congrArg κ (hc.2 c a _ h hz).symm

include hc ha hi in
theorem rational_sum (dx : P.Volume D) (dc : Kappa.Volume p) (hd : dx.AtRational dc w)
    (f : Test G) (hs : Summable fun κ : R.Fibre D ω => dx.orbital κ.val f) :
    HasSum (fun ν : Kappa.Matching p T ω => Kappa.orbital p T dc ν.val f)
      (dx.characterSum ω f) := by
  let e := rationalFibre (p := p) hc ha hi ω
  apply e.hasSum_iff.mp
  have he : (fun ν : Kappa.Matching p T ω => Kappa.orbital p T dc ν.val f) ∘ e =
      fun κ : R.Fibre D ω => dx.orbital κ.val f := by
    funext κ
    exact (dx.orbital_rational p T dc w hd κ.val (pullCharacters C κ.val) f
      (pairing_rational (p := p) hc ha κ.val)).symm
  rw [he]
  exact hs.hasSum

end

namespace Volume

variable (dx : P.Volume D) (ω : Character G) (f : Test G)

/-- The two assertions of V.3.1 with convergence on both sides. -/
def Comparison (hG : IsConnectedReductive G) : Prop :=
  (Summable fun κ : R.Fibre D ω => dx.orbital κ.val f) ∧
  (dx.characterSum ω f ≠ 0 → ∃ p : EllipticPoint hG θ, D.SpecialPrenorm p.val q) ∧
  ∀ (p : EllipticPoint hG θ), D.SpecialPrenorm p.val q →
    ∀ (T : Kappa.Resolution p) (dc : Kappa.Volume p), IsCosetTamagawa dc →
    HasSum (fun ν : Kappa.Matching p T ω => Kappa.orbital p T dc ν.val f)
      (dx.characterSum ω f)

theorem averaged_eq (M' : EllipticMeasures hG θ) (N : StableMeasures hG θ)
    (h : dx.Comparison ω (fixedAverage M'.dz f) hG)
    (p : EllipticPoint hG θ) (hp : D.SpecialPrenorm p.val q) :
    dx.characterSum ω (fixedAverage M'.dz f) = M'.characterSum N ω f p :=
  (h.2.2 p hp (N.resolution p) (N.dx p) (N.normalized p)).tsum_eq.symm

/-- Reduction of V.3.1 at one test function to summability, the Langlands
criterion and the geometric and cohomological comparisons. -/
theorem comparison_of_summable (hG : IsConnectedReductive G)
    (hq : D.IsSpecialPoint q) (he : M.Elliptic) (hdx : dx.Tamagawa)
    (hs : Summable fun κ : R.Fibre D ω => dx.orbital κ.val f)
    (ho : SpecialObstructionStatement.{u}) (hsp : SpecialSpaceStatement.{u})
    (hl : LanglandsCriterionStatement.{u}) (ht : RationalTransportStatement.{u})
    (ha : AdelicAbelianizationStatement.{u}) (hb : SpecialBracketStatement.{u})
    (hm : SpecialMeasureStatement.{u}) : dx.Comparison ω f hG := by
  refine ⟨hs, ?_, ?_⟩
  · intro hn
    obtain ⟨hsep,hv⟩ := ho hG D R hq
    obtain ⟨p,hp⟩ := dx.prenorm_of_nonzero ω f hG hq hsep (hv P)
      (hsp hG D P hq).1 hl hn
    obtain ⟨A, hA, hsA, w, hw, hw'⟩ := hp
    have hwq := hw.trans hA
    have hp' := (ht hG D M p w hwq ⟨A, hA, hsA, hw'⟩).2.1.mpr he
    exact ⟨⟨p,hp'⟩, A, hA, hsA, w, hw, hw'⟩
  · rintro p ⟨A, hA, hsA, w, hw, hw'⟩ T dc hdc
    have hwq := hw.trans hA
    obtain ⟨C, _, hC⟩ := (ht hG D M p.val w hwq ⟨A, hA, hsA, hw'⟩).2.2 T R
    have hd := ((hm hG D P hq).2 dx hdx).2.2.2 p.val w p.property.1 hwq
      ⟨A, hA, hsA, hw'⟩ dc hdc
    obtain ⟨b, hB⟩ := (hb hG D R hq).1
    exact rational_sum (p := p) (hC P) (ha hG θ _ p.property.1 T)
      (fun g => ⟨b g, (hB g _).mpr rfl⟩) ω dx dc hd f hs

end Volume
end Enlargement

/-- The special character sum of Labesse V.3.1, also for the central
average appearing in Theorem V.3.2. -/
def SpecialComparisonStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) {q : Geom L.group} {M : StableModel L q}
    {R : TorusResolution M.i} {P : Enlargement M R} (dx : P.Volume D),
    D.IsSpecialPoint q → M.Elliptic → IsQuasiSemisimple θ 1 → SplitRegular θ → dx.Tamagawa →
    ∀ (ω : Character G) (f : Test G), TrivialOnRational ω → IsTest hG f →
      dx.Comparison ω f hG ∧ ∀ dz : Measure (positiveTwistedCentre θ),
        IsTwistedHaar hG θ dz → dx.Comparison ω (fixedAverage dz f) hG

end Langlands.Stabilization.TwistedElliptic
