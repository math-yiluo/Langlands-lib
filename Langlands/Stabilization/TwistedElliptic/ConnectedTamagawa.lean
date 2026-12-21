import Langlands.Stabilization.TwistedElliptic.SplitMeasure
import Langlands.Stabilization.TwistedElliptic.StableIndex

/-! # Tamagawa covolumes and the cohomological normalization for connected groups -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped ENNReal CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Global.AdelicGroupPoints Adelic

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}

/-- Measures on an actual adelic group with the Borel measurable structure. -/
abbrev AdelicMeasure (G : GroupScheme (Spec (CommRingCat.of F))) :=
  Measure (AdelicGroupPoints F G)

/-- Inverse image of the unit box in logarithmic coordinates on the whole group. -/
def logStrip {n : ℕ} (χ : Fin n → rationalCharacters G) : Set (AdelicGroupPoints F G) :=
  {g | ∀ j, dualEval F G (χ j) (characterLog F G g) ∈ Set.Ico 0 1}

/-- The covolume on the norm-one quotient, computed by restricting the quotient
by rational points to a unit strip and dividing by the mass of the split box. -/
def IsCovolume (m : AdelicMeasure G) (t : ℝ) : Prop :=
  m.IsHaarMeasure ∧ 0 < t ∧ Finite (characterTorsion G) ∧
  (∃ (n : ℕ) (χ : Fin n → rationalCharacters G), IsCharacterBasis χ) ∧
  (∃ s, IsFundamentalDomain (rationalSubgroup F G) s m) ∧
  ∀ (n : ℕ) (χ : Fin n → rationalCharacters G), IsCharacterBasis χ →
    ∀ s, IsFundamentalDomain (rationalSubgroup F G) s m →
      (Nat.card (characterTorsion G) : ℝ) * (m (s ∩ logStrip χ)).toReal = t

theorem IsCovolume.unique {m : AdelicMeasure G} {t t' : ℝ}
    (h : IsCovolume m t) (h' : IsCovolume m t') : t = t' := by
  obtain ⟨n, χ, hχ⟩ := h.2.2.2.1
  obtain ⟨s, hs⟩ := h.2.2.2.2.1
  exact (h.2.2.2.2.2 n χ hχ s hs).symm.trans (h'.2.2.2.2.2 n χ hχ s hs)

/-- A class in `H¹(F,G)` trivial over the geometric adelic coefficients.
The connected case computes the kernel of localization at all places. -/
def IsLocallyTrivial (c : GaloisH1 G) : Prop :=
  ∃ (z : GaloisZ1 G) (x : Lie.AffinePoints G (GeomAdeles F)),
    Quotient.mk _ z = c ∧ ∀ σ : Gal F,
      diagonal G (z.val.val σ) = x * (action G σ x)⁻¹

/-- The localization kernel for a connected reductive group. -/
abbrev ShaOne (G : GroupScheme (Spec (CommRingCat.of F))) :=
  {c : GaloisH1 G // IsLocallyTrivial c}

/-- Corollary 3.6 of Labesse (2001) in the connected case, expressed
by the ambient complex of an identity inclusion resolution. -/
def HasConnectedOrder (hG : IsConnectedReductive G) (t : ℝ) : Prop :=
  letI := hG.smooth
  letI := hG.isAffineHom
  ∃ R : TorusResolution (𝟙 G),
    t = (Nat.card R.AmbientClassH1 : ℝ) / Nat.card (ShaOne G)

/-- Characterization by the cohomological covolume. -/
def IsConnectedTamagawa (m : AdelicMeasure G) : Prop :=
  ∃ (hG : IsConnectedReductive G) (t : ℝ), IsCovolume m t ∧ HasConnectedOrder hG t

/-- Finiteness and independence of the cohomological order and the unique
Haar measure with that normalization. -/
def ConnectedTamagawaStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G),
    letI := hG.smooth
    letI := hG.isAffineHom
    Finite (ShaOne G) ∧ Nonempty (TorusResolution (𝟙 G)) ∧
    (∀ R : TorusResolution (𝟙 G), Finite R.AmbientClassH1 ∧
      ∀ S : TorusResolution (𝟙 G), Nat.card R.AmbientClassH1 = Nat.card S.AmbientClassH1) ∧
    ∃! m : AdelicMeasure G, IsConnectedTamagawa m

end Langlands.Stabilization.TwistedElliptic
