import Langlands.TraceFormula.Ordinary.LocalTrace.CompactCentralTrace
import Langlands.TraceFormula.Ordinary.LocalTrace.SpectralRGroup
import Langlands.TraceFormula.Ordinary.LocalTrace.SchwartzPassage
import Langlands.GroupScheme.Torus.MaximalAmbient
import Langlands.GroupScheme.Rational.RootAnnihilatorCentralityStatement
import Langlands.AlgebraicGeometry.PointTopology.RationalPointEvaluation

/-! # The two invariant expansions on the points of a torus -/

noncomputable section
set_option autoImplicit false

open MeasureTheory Langlands.GroupScheme AlgebraicGeometry
open Langlands.AlgebraicGeometry.PointTopology
open scoped Classical

universe u

namespace Langlands.TraceFormula.Ordinary.LocalTrace.CompactTorus

section Discrete

variable (T : Type u)

/-- Weyl and R-group data in the single Levi case for a torus. -/
def rData : RGroupParams.{u,0,0} T where
  V _ := Fin 0 → ℝ
  W _ := Unit
  weyl _ := {
    act := 1
    W₀ := ⊥
    R := ⊤
    normal := inferInstance
    isComplement := Subgroup.isComplement'_bot_top }
  r _ := 1

theorem index_one (τ : T) : (rData T).index τ = 1 := by
  let _ : Subsingleton ((rData T).V τ) := inferInstanceAs (Subsingleton (Fin 0 → ℝ))
  exact (rData T).index_of_subsingleton τ

/-- Each parameter forms its own orbit under the zero twisting group. -/
def orbits : DiscreteOrbits.{u,0,u} T Unit where
  Orbit := T
  base := id
  twist _ := id
  RGroup _ := ULift.{u} Unit
  r _ := 1
  stabilizer _ := ⊥

theorem weight_one (τ : (orbits T).Orbit) : (orbits T).weight τ = 1 := by
  have h₁ : Subsingleton ((orbits T).RGroup τ) :=
    inferInstanceAs (Subsingleton (ULift.{u} Unit))
  have h₂ : Nat.card (Subgroup.centralizer {(orbits T).r τ}) = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
  have h₃ : Nat.card ((orbits T).stabilizer τ) = 1 :=
    Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, inferInstance⟩
  rw [DiscreteOrbits.weight, h₂, h₃]
  simp

variable [MeasurableSpace T]

theorem orbits_measure : (orbits T).measure (Measure.dirac ()) = Measure.count := by
  rw [DiscreteOrbits.measure, Measure.count]
  congr 1
  funext τ
  rw [weight_one, one_smul]
  change (Measure.dirac ()).map (fun _ => (show T from τ)) = Measure.dirac (show T from τ)
  rw [Measure.map_dirac' measurable_const]

end Discrete

/-- A connected reductive group with maximal split torus and a proof that
the group itself is a torus. -/
structure Model (F : Type u) [Field F] extends LeviSystem F where
  torus : IsTorus G

namespace Model

variable {F : Type u} [Field F] (A : Model F)

section Points

open scoped CategoryTheory.MonObj

theorem levi_eq (L : A.toLeviSystem.Levi) : L = A.toLeviSystem.ambient := by
  let _ := A.torus.isCommMonObj
  have h : torusCentralizer A.i = ⊤ := by
    apply (isCentral_iff_torusCentralizer_eq_top A.i).mp
    intro X t Y a y
    exact mul_comm _ _
  have hm := A.toLeviSystem.minimal_le L
  rw [h] at hm
  exact le_antisymm (A.toLeviSystem.le_ambient L) hm

theorem levis : Subsingleton A.toLeviSystem.Levi :=
  ⟨fun L M => (A.levi_eq L).trans (A.levi_eq M).symm⟩

abbrev Points := rationalPoints A.G

@[instance_reducible] def pointGroup : CommGroup A.Points := by
  let _ := A.torus.isCommMonObj
  unfold Points
  infer_instance

theorem affine : IsAffine A.G.X.left := by
  have := A.reductive.isAffineHom
  exact isAffine_of_isAffineHom A.G.X.hom

theorem finiteType : LocallyOfFiniteType A.G.X.hom := by
  have := A.reductive.smooth
  infer_instance

end Points

attribute [local instance] affine finiteType pointGroup levis

variable [TopologicalSpace F]

@[instance_reducible] def pointTopology : TopologicalSpace A.Points :=
  rationalPointTopology F A.G.X

attribute [local instance] pointTopology

theorem pointIsTopologicalGroup [IsTopologicalRing F] : IsTopologicalGroup A.Points :=
  rationalPoint_isTopologicalGroup F A.G

theorem pointLocallyCompact [IsTopologicalRing F] [T2Space F] [LocallyCompactSpace F] :
    LocallyCompactSpace A.Points :=
  rationalPoint_locallyCompactSpace F A.G

attribute [local instance] pointIsTopologicalGroup pointLocallyCompact

variable (Z : Subgroup A.Points) (ζ : Z →* Circle) [MeasurableSpace (A.Points ⧸ Z)]
  (μ : Measure (A.Points ⧸ Z)) (K : Subgroup A.Points)

/-- In relative rank zero, the height takes values in the zero vector space. -/
def truncationData : TruncationData A.Points (Fin 0 → ℝ) where
  K := K
  M₀ := ⊤
  height _ := 0
  weyl := {1}

/-- Use the quotient by `Z` also for the outer integral. -/
def tests : Tests A.toLeviSystem where
  rank _ := Module.finrank ℤ (cocharacterLattice A.T)
  Test _ := Test Z ζ × Test Z ζ
  J _ f := localDistribution μ μ (A.truncationData K) ⊥ (fun _ : Empty => 0) 1 f.1.val f.2.val
  lift L M h := False.elim (h.ne (Subsingleton.elim M L))

def geometry : Geometric (A.tests Z ζ μ K) where
  Class _ := A.Points ⧸ Z
  μ _ := μ
  orbital _ _ q f := orbital f.1 f.2 q

def spectrum : Spectral (A.tests Z ζ μ K) where
  Param _ := Param Z ζ
  meas _ := ⊤
  μ _ := @Measure.count (Param Z ζ) ⊤
  index _ τ := (rData (Param Z ζ)).index τ
  trace _ f := spectral f.1 f.2 μ
  character _ _ f := spectral f.1 f.2 μ

theorem index_normalization :
    (A.spectrum Z ζ μ K).IndexIsRGroup (fun _ => rData (Param Z ζ)) :=
  fun _ _ => rfl

theorem measure_normalization :
    (A.spectrum Z ζ μ K).MeasureIsDiscrete (A := fun _ => Unit)
      (fun _ => orbits (Param Z ζ)) (fun _ => Measure.dirac ()) :=
  fun _ => (@orbits_measure (Param Z ζ) ⊤).symm

theorem canonical : (A.spectrum Z ζ μ K).Canonical :=
  ⟨fun _ _ _ => rfl, fun L M h => False.elim (h.ne (Subsingleton.elim M L))⟩

theorem invariant_eq_J (L : A.toLeviSystem.Levi) (f : (A.tests Z ζ μ K).Test L) :
    (A.tests Z ζ μ K).invariant L f = (A.tests Z ζ μ K).J L f := by
  rw [Tests.invariant_eq, Fintype.sum_subsingleton _ L, dite_eq_right (lt_irrefl _), sub_zero]

variable [IsTopologicalRing F] [BorelSpace (A.Points ⧸ Z)]
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

theorem geometricExpansion : (A.geometry Z ζ μ K).Expansion := by
  intro L f
  rw [Geometric.side, Fintype.sum_subsingleton _ L, ite_eq_left le_rfl, Tests.coeff_self, one_mul]
  change localDistribution μ μ (A.truncationData K) ⊥ (fun _ : Empty => 0) 1
    f.1.val f.2.val = ∫ q, orbital f.1 f.2 q ∂μ
  exact distribution_eq f.1 f.2 μ (A.truncationData K) rfl (Finset.singleton_nonempty _) μ _ _ _

variable [CompactSpace (A.Points ⧸ Z)]

omit [IsTopologicalRing F] [μ.IsMulLeftInvariant] in
theorem geometricIntegrable : (A.geometry Z ζ μ K).Integrable := by
  apply Geometric.integrable_of_orbital
  intro L M _ f
  exact integrable_orbital f.1 f.2 μ

variable [T2Space F] [LocallyCompactSpace F] [μ.WeaklyRegular]
  (hZ : IsClosed (Z : Set A.Points)) (hζ : Continuous ζ)

include hZ hζ

theorem spectralIntegrable (L : A.toLeviSystem.Levi) (f : (A.tests Z ζ μ K).Test L) :
    Integrable (fun τ => (A.spectrum Z ζ μ K).index L τ *
      (A.spectrum Z ζ μ K).trace L f τ) ((A.spectrum Z ζ μ K).μ L) := by
  let _ : MeasurableSpace (Param Z ζ) := ⊤
  let _ : MeasurableSingletonClass (Param Z ζ) := ⟨fun _ => trivial⟩
  change Integrable (fun τ => ((rData (Param Z ζ)).index τ : ℂ) * spectral f.1 f.2 μ τ)
    Measure.count
  simp only [index_one, Complex.ofReal_one, one_mul]
  exact integrable_spectral f.1 f.2 μ hZ hζ

theorem spectralExpansion : (A.spectrum Z ζ μ K).Expansion := by
  intro L f
  rw [A.geometricExpansion Z ζ μ K L f, Geometric.side, Spectral.side,
    Fintype.sum_subsingleton _ L, Fintype.sum_subsingleton _ L, ite_eq_left le_rfl,
    ite_eq_left le_rfl]
  let _ : MeasurableSpace (Param Z ζ) := ⊤
  let _ : MeasurableSingletonClass (Param Z ζ) := ⟨fun _ => trivial⟩
  congr 1
  change (∫ q, orbital f.1 f.2 q ∂μ) =
    ∫ τ, ((rData (Param Z ζ)).index τ : ℂ) * spectral f.1 f.2 μ τ ∂Measure.count
  simp only [index_one, Complex.ofReal_one, one_mul]
  exact (integral_spectral f.1 f.2 μ hZ hζ).symm

theorem invariantExpansions (L : A.toLeviSystem.Levi) (f : (A.tests Z ζ μ K).Test L) :
    (A.tests Z ζ μ K).invariant L f = (A.geometry Z ζ μ K).invariantSide L f ∧
    (A.tests Z ζ μ K).invariant L f = (A.spectrum Z ζ μ K).discrete L f :=
  ⟨(A.geometry Z ζ μ K).invariant_eq_invariantSide
    (A.geometricExpansion Z ζ μ K) (A.geometricIntegrable Z ζ μ K) L f,
    (A.spectrum Z ζ μ K).invariant_eq_discrete
      (A.spectralExpansion Z ζ μ K hZ hζ) (A.canonical Z ζ μ K) L f⟩

/-- The invariant local formula on two central Schwartz tests. -/
theorem schwartz [Nonempty (HarishChandraSchwartz.CompactOpenSubgroup A.Points)]
    {Ξ σ : A.Points → ℝ} (f g : CentralSchwartz Ξ σ Z ζ) :
    (A.geometry Z ζ μ K).invariantSide A.toLeviSystem.ambient
        (Test.ofSchwartz f, Test.ofSchwartz g) =
      (A.spectrum Z ζ μ K).discrete A.toLeviSystem.ambient
        (Test.ofSchwartz f, Test.ofSchwartz g) := by
  obtain ⟨h₁, h₂⟩ := A.invariantExpansions Z ζ μ K hZ hζ A.toLeviSystem.ambient
    (Test.ofSchwartz f, Test.ofSchwartz g)
  exact h₁.symm.trans h₂

end Model

end Langlands.TraceFormula.Ordinary.LocalTrace.CompactTorus
