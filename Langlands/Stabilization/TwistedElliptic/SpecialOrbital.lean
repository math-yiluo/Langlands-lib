import Langlands.Stabilization.TwistedElliptic.SpecialMeasure
import Langlands.Stabilization.TwistedElliptic.KappaOrbital

/-! # Orbital integrals at special points -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer

universe u

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} {θ : G ≅ G} {L : QuasiSplitChart F}
  {q r : Geom L.group} {M : StableModel L q} {R : TorusResolution M.i}
  {N : StableModel L r} {S : TorusResolution N.i}

namespace Enlargement

variable (P : Enlargement M R) (D : TwistedInnerForm θ L)

def sign (a : P.Space D) : ℤˣ := OrbitalSign.value θ (P.endpoint D a)

def pairing (κ : R.K) (a : P.Space D) : Circle := κ (P.classOf D a)

/-- The integrand of V.3 with the product of local Kottwitz signs. -/
def integrand (κ : R.K) (f : Test G) (a : P.Space D) : ℂ :=
  ((P.sign D a).val : ℂ) * (P.pairing D κ a : ℂ) * f (P.endpoint D a)

theorem norm_integrand (κ : R.K) (f : Test G) (a : P.Space D) :
    ‖P.integrand D κ f a‖ = ‖f (P.endpoint D a)‖ := by
  unfold integrand
  rcases Int.units_eq_one_or (P.sign D a) with h | h <;> simp [h]

namespace Volume

variable {P D} {Q : Enlargement N S} (dx : P.Volume D)

/-- The integral on `A(𝔸,δ*,L)`. -/
def orbital (κ : R.K) (f : Test G) : ℂ :=
  letI := dx.topology
  letI := borel (P.Space D)
  ∫ a, P.integrand D κ f a ∂dx.measure

theorem orbital_empty [IsEmpty (P.Space D)] (κ : R.K) (f : Test G) :
    dx.orbital κ f = 0 := by
  let := dx.topology
  let := borel (P.Space D)
  exact integral_of_isEmpty

/-- The covariance used for the annihilator in Proposition V.3.1. -/
theorem orbital_mul (χ κ : R.K) (f : Test G) (z : Circle)
    (hχ : ∀ a : P.Space D, χ (P.classOf D a) = z) :
    dx.orbital (χ * κ) f = (z : ℂ) * dx.orbital κ f := by
  let := dx.topology
  let := borel (P.Space D)
  unfold orbital
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with a
  have hp : P.pairing D (χ * κ) a = z * P.pairing D κ a := by
    change χ (P.classOf D a) * P.pairing D κ a = _
    rw [hχ]
  rw [integrand, hp, integrand, Circle.coe_mul]
  ring

/-- Equality of the integrals follows from equality of character evaluations
on the graph of a measure-preserving change of special point. -/
theorem orbital_compare (dz : Q.Volume D) (y : Geom L.group) (h : dx.Compare dz y)
    (κ : R.K) (ν : S.K) (f : Test G)
    (hk : ∀ a b, Related D P Q y a b → P.pairing D κ a = Q.pairing D ν b) :
    dx.orbital κ f = dz.orbital ν f := by
  let := dx.topology
  let := dz.topology
  let := borel (P.Space D)
  let := borel (Q.Space D)
  have : BorelSpace (P.Space D) := ⟨rfl⟩
  have : BorelSpace (Q.Space D) := ⟨rfl⟩
  obtain ⟨e, he, hr, hend⟩ := h
  unfold orbital
  rw [← he.integral_comp e.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with a
  have hp := hk a (e a) ((hr a (e a)).mpr rfl)
  simp only [integrand, sign, hp, hend]

/-- Comparison with the ordinary κ-orbital integral at a rational prenorm. -/
theorem orbital_rational {hG : IsConnectedReductive G} (p : EllipticPoint hG θ)
    (T : Kappa.Resolution p) (dc : Kappa.Volume p) (w : Geom L.group)
    (h : dx.AtRational dc w) (κ : R.K) (ν : T.K) (f : Test G)
    (hk : ∀ (c : Kappa.Space p) (a : P.Space D),
      (∀ x, Quotient.mk _ x = a.val ↔ P.Corresponds D w c x) →
      P.pairing D κ a = Kappa.pairing p T ν c) :
    dx.orbital κ f = Kappa.orbital p T dc ν f := by
  let := dx.topology
  let := dc.topology
  let := borel (P.Space D)
  let := borel (Kappa.Space p)
  have : BorelSpace (P.Space D) := ⟨rfl⟩
  have : BorelSpace (Kappa.Space p) := ⟨rfl⟩
  obtain ⟨e, he, hr, hend⟩ := h
  unfold orbital Kappa.orbital
  rw [← he.integral_comp e.measurableEmbedding]
  apply integral_congr_ae
  filter_upwards with c
  have hc : c.HasEndpoint θ p.val (P.endpoint D (e c)) := (hend c _).mpr rfl
  have hδ : P.endpoint D (e c) = Kappa.endpoint p c :=
    (hend c _).mp (Classical.epsilon_spec ⟨_, hc⟩)
  simp only [integrand, sign, hδ, hk c (e c) (hr c),
    Kappa.integrand, Kappa.weight, Kappa.sign]

def Geometry : Prop :=
  letI := dx.topology
  IsProperMap (P.endpoint D) ∧
    IsProperMap (fun t : positiveTwistedCentre θ × P.Space D => t.1.val * P.endpoint D t.2) ∧
    (∀ a, ∃! z, OrbitalSign.HasSign θ (P.endpoint D a) z) ∧
    IsLocallyConstant (P.sign D) ∧ ∀ κ : R.K, Continuous (P.pairing D κ)

def Good (κ : R.K) (f : Test G) : Prop :=
  letI := dx.topology
  letI := borel (P.Space D)
  Continuous (P.integrand D κ f) ∧ HasCompactSupport (P.integrand D κ f) ∧
    Integrable (P.integrand D κ f) dx.measure

end Volume
end Enlargement

/-- Geometry and absolute integrability for the special space in V.3. -/
def SpecialOrbitalStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) {θ : G ≅ G} {L : QuasiSplitChart F}
    (D : TwistedInnerForm θ L) {q : Geom L.group} {M : StableModel L q}
    {R : TorusResolution M.i} (P : Enlargement M R), D.IsSpecialPoint q →
    IsQuasiSemisimple θ 1 → SplitRegular θ →
    ∀ dx : P.Volume D, dx.Tamagawa → dx.Geometry ∧
      ∀ (κ : R.K) (f : Test G), IsTest hG f → dx.Good κ f ∧
        ∀ dz : Measure (positiveTwistedCentre θ), IsTwistedHaar hG θ dz →
          dx.Good κ (fixedAverage dz f)

end Langlands.Stabilization.TwistedElliptic
