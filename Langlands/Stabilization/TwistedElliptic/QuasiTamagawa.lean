import Langlands.Stabilization.TwistedElliptic.OrbitMeasure
import Langlands.Global.AdelicGroupLocalPoints

/-! # Component factors in Tamagawa measure for stable centralizers -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open scoped CategoryTheory.MonObj ENNReal

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme Global Centralizer QuotientIntegration

universe u

variable {F : Type u} [Field F] (I : GroupScheme (Spec (CommRingCat.of F)))
  [Smooth I.X.hom] [IsAffineHom I.X.hom]

namespace Components

/-- The components reached by points over the given extension. -/
abbrev Image (K : Type u) [Field K] [Algebra F K] :=
  LeftQuotient ((identityComponent I).affinePointsTarget (identityComponentι I)
    (CommAlgCat.of F K)).range

/-- All Galois-fixed geometric components, including those without a point over `K`. -/
abbrev Fixed (K : Type u) [Field K] [Algebra F K] :=
  {q : Image I (AlgebraicClosure K) //
    ∀ (x : Lie.AffinePoints I (AlgebraicClosure K)), Quotient.mk _ x = q →
      ∀ σ : Gal K, Quotient.mk _ (Lie.affineMap I (σ.restrictScalars F).toAlgHom x) = q}

def orders (K : Type u) [Field K] [Algebra F K] : ℕ × ℕ :=
  (Nat.card (Image I K), Nat.card (Fixed I K))

variable [NumberField F]

def localOrders : Place F → ℕ × ℕ
  | .inl w => orders I w.Completion
  | .inr v => orders I (FiniteCompletion F v)

/-- Total mass of the component quotient locally. -/
def factor (v : Place F) : ℝ :=
  ((localOrders I v).1 : ℝ) / (localOrders I v).2

theorem factor_eq_one {v : Place F} (h : 0 < (localOrders I v).1)
    (e : (localOrders I v).1 = (localOrders I v).2) : factor I v = 1 := by
  unfold factor
  rw [← e]
  exact div_self (by positivity)

/-- Good reduction and Lang's theorem give equality at almost all places. -/
def HasLocalOrders : Prop :=
  (∀ v, 0 < (localOrders I v).1 ∧ (localOrders I v).1 ≤ (localOrders I v).2) ∧
  {v | (localOrders I v).1 ≠ (localOrders I v).2}.Finite

def mass : ℝ := ∏' v, factor I v

theorem mass_bounds (h : HasLocalOrders I) : 0 < mass I ∧ mass I ≤ 1 := by
  classical
  have hpos (v : Place F) : 0 < ((localOrders I v).2 : ℝ) := by
    exact_mod_cast lt_of_lt_of_le (h.1 v).1 (h.1 v).2
  have hp (v : Place F) : 0 < factor I v :=
    div_pos (by exact_mod_cast (h.1 v).1) (hpos v)
  have hprod : mass I = ∏ v ∈ h.2.toFinset, factor I v := by
    apply tprod_eq_prod
    intro v hv
    exact factor_eq_one I (h.1 v).1 (by simpa using hv)
  rw [hprod]
  refine ⟨Finset.prod_pos (fun v _ => hp v), Finset.prod_le_one₀ (fun v _ => (hp v).le) ?_⟩
  intro v _
  exact (div_le_one (hpos v)).mpr (by exact_mod_cast (h.1 v).2)

end Components

variable [NumberField F]

/-- Use the Tamagawa scale on the connected group and divide by the order
of the local component group on each local component reached by points. -/
def IsQuasiTamagawa (m : AdelicMeasure I) : Prop :=
  Components.HasLocalOrders I ∧ 0 < Components.mass I ∧
  ∃ (m₀ : AdelicMeasure (identityComponent I)) (dq : OrbitMeasure (identityComponentι I)),
    IsConnectedTamagawa m₀ ∧ IsOrbitMeasure (identityComponentι I) m₀ m dq ∧
    dq Set.univ = ENNReal.ofReal (Components.mass I)

/-- Tamagawa measure and Tamagawa number with the component and character
torsion factors in Labesse (2001), §1.2. -/
def HasTamagawa (m : AdelicMeasure I) (t : ℝ) : Prop :=
  IsQuasiTamagawa I m ∧ IsCovolume m t

def QuasiTamagawaStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G),
    IsQuasiSemisimple θ p →
    let I := stable hG θ p
    Components.HasLocalOrders I ∧ 0 < Components.mass I ∧
    (∃! m, IsQuasiTamagawa I m) ∧
    ∀ m, IsQuasiTamagawa I m → ∃! t, HasTamagawa I m t

end Langlands.Stabilization.TwistedElliptic
