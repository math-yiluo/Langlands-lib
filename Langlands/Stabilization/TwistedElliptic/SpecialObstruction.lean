import Langlands.Stabilization.TwistedElliptic.SpecialBracket
import Langlands.Stabilization.TwistedElliptic.LanglandsCriterion

/-! # The obstruction to a nonzero special character sum -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Adelic Centralizer

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}

namespace TorusResolution

variable (R : TorusResolution M.i)

/-- The quotient detected by the characters `K₀` in V.3.1. -/
abbrev DefectGroup := R.ClassH0 ⧸ R.tori.projection.onH0.range

def Separation : Prop :=
  Finite R.DefectGroup ∧ Finite R.K₀ ∧
    ∀ z : R.ClassH0, (∀ χ : R.K₀, χ.val z = 1) → z ∈ R.tori.projection.onH0.range

end TorusResolution

namespace Enlargement

variable (P : Enlargement M R) (D : TwistedInnerForm θ L)

/-- Differences come from the adelic group. Modulo the ambient group,
arbitrary adelic differences can be realized by changing only finite places. -/
def Variation : Prop :=
  (∀ a b : P.Space D, P.classOf D b / P.classOf D a ∈ R.tori.projection.onH0.range) ∧
  ∀ (a : P.Space D) (t : R.AdelicH0), ∃ b : P.Space D,
    (∀ w : NumberField.InfinitePlace F,
      AdelicGroupPoints.atInfinitePlace F G w (P.endpoint D b) =
      AdelicGroupPoints.atInfinitePlace F G w (P.endpoint D a)) ∧
    P.classOf D b / (P.classOf D a * R.tori.projection.onH0 t) ∈ R.ambientToClasses.range

theorem constant_of_variation (h : P.Variation D) (χ : R.K₀) (a b : P.Space D) :
    χ.val (P.classOf D b) = χ.val (P.classOf D a) := by
  obtain ⟨t, ht⟩ := h.1 a b
  apply div_eq_one.mp
  rw [← map_div, ← ht]
  exact χ.property t

theorem correct (h : P.Variation D) (hd : P.Descent D) (a : P.Space D)
    (ha : P.classOf D a ∈ R.tori.projection.onH0.range) :
    ∃ b : P.Space D, 1 ∈ P.obs D (P.endpoint D b) := by
  obtain ⟨t, ht⟩ := ha
  obtain ⟨b, _, hb⟩ := h.2 a t⁻¹
  rw [map_inv, ht, mul_inv_cancel, div_one] at hb
  exact ⟨b, P.classOf D b, (P.obs_iff D hd _ _).mpr ⟨b, rfl, rfl⟩,
    (QuotientGroup.eq_one_iff _).mpr hb⟩

namespace Volume

variable {P D} (dx : P.Volume D) (ω : Character G) (f : Test G)

theorem class_of_nonzero (hs : R.Separation) (hv : P.Variation D)
    (hn : dx.characterSum ω f ≠ 0) (a : P.Space D) :
    P.classOf D a ∈ R.tori.projection.onH0.range := by
  apply hs.2.2
  intro χ
  by_contra h
  exact hn (dx.sum_zero ω f χ _ h (P.constant_of_variation D hv χ a))

/-- The vanishing assertion of V.3.1, reduced to the two cohomological
properties and the descent and Langlands criteria. -/
theorem prenorm_of_nonzero (hG : IsConnectedReductive G) (hq : D.IsSpecialPoint q)
    (hs : R.Separation) (hv : P.Variation D) (hd : P.Descent D)
    (hl : LanglandsCriterionStatement.{u}) (hn : dx.characterSum ω f ≠ 0) :
    ∃ p : rationalPoints G, D.SpecialPrenorm p q := by
  cases isEmpty_or_nonempty (P.Space D) with
  | inl he =>
    have : IsEmpty (P.Space D) := he
    exact (hn (by simp [characterSum, orbital_empty])).elim
  | inr he =>
    obtain ⟨a⟩ := he
    obtain ⟨b, hb⟩ := P.correct D hv hd a (dx.class_of_nonzero ω f hs hv hn a)
    have hevery := (P.locallyEverywhere_iff D hd hq (P.endpoint D b)).mpr ⟨b, rfl⟩
    obtain ⟨p, _, _, hp⟩ := (hl hG D P _ hevery).mp hb
    exact ⟨p, hp⟩

end Volume
end Enlargement

/-- Finiteness, character separation and finite-adelic variation in V.3.1. -/
def SpecialObstructionStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (_hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) {q : Geom L.group} {M : StableModel L q}
    (R : TorusResolution M.i), D.IsSpecialPoint q →
    R.Separation ∧ ∀ P : Enlargement M R, P.Variation D

end Langlands.Stabilization.TwistedElliptic
