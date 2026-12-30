import Langlands.Stabilization.TwistedElliptic.PairExpansionUnitary
import Langlands.Stabilization.TwistedElliptic.PairExpansionDetectionProof
import Langlands.Stabilization.TwistedElliptic.SpecialPrenormMatrix
import Langlands.Stabilization.Geometric.Descent.SL2Pair.Height
import Langlands.GroupScheme.SplitExistence.ExtPoints
import Langlands.GroupScheme.MultiplicativeGeometry
import Langlands.GroupScheme.MultiplicativePointTopology
import Langlands.GroupScheme.Rational.SplitTorusFactorization

/-! # Consequences of the unitary matrix obstruction for the pair expansion -/

noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic

open GroupScheme GroupScheme.TorusExistence Global Centralizer Geometric.Descent

universe u

namespace PairExpansion

section Center

set_option backward.isDefEq.respectTransparency false

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}

private theorem gm_fourth_root
    (x : Geom (Gm (Spec (CommRingCat.of F))).toGrp) : ∃ y, y ^ 4 = x := by
  let e : Geom (Gm (Spec (CommRingCat.of F))).toGrp ≃* (AlgebraicClosure F)ˣ :=
    Gm.affineUnitsEquiv (CommRingCat.of F) (CommAlgCat.of F (AlgebraicClosure F))
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (e x).val (show 0 < 4 by decide)
  have hn : z ≠ 0 := fun h => (e x).ne_zero (by rw [← hz, h]; simp)
  refine ⟨e.symm (Units.mk0 z hn), e.injective ?_⟩
  rw [map_pow, MulEquiv.apply_symm_apply]
  exact Units.ext hz

/-- A bound on the exponent of the geometric centre kills all central
cocharacters. This argument also applies to the stable subgroup. -/
private theorem trivial_of_exponent [IsSeparated G.X.hom]
    (he : ∀ z : Geom G, (∀ t : Geom G, z * t = t * z) → z ^ 4 = 1) :
    HasTrivialSplitCenter G := by
  intro ν hν
  apply Grp.hom_ext
  apply SplitExistence.ext_of_extPoints (AlgebraicClosure F)
  intro x
  rw [Grp.zero_hom, Mon.zero_hom, ← Hom.one_def, MonObj.comp_one]
  change GaloisH1.onPoints ν x = 1
  obtain ⟨y, rfl⟩ := gm_fourth_root (F := F) x
  rw [map_pow]
  exact he _ (fun t => (commute_of_mem_center (hν _ y) t).eq)

private theorem splitComponent_of_trivial [IsSeparated G.X.hom]
    (hz : HasTrivialSplitCenter G) : IsSplitComponent (trivialTorusHom G) := by
  refine ⟨⟨⟨isSplitTorus_splitTorus PEmpty, isClosedSubgroup_trivialTorusHom G⟩,
    TrivialQuotient.central⟩, ?_⟩
  intro A i hi f _
  have ha : 𝟙 A = 0 := by
    apply hi.1.1.hom_ext_of_cocharacters_over_field
    intro ν
    rw [Category.comp_id, comp_zero]
    have hv : CommGroupScheme.groupHom ν = 0 := by
      have := hi.1.2.mono_overHom
      apply Grp.hom_ext
      apply (cancel_mono i.hom.hom).mp
      exact congrArg (fun g => g.hom.hom)
        ((hz _ (hi.2.comp (CommGroupScheme.groupHom ν))).trans zero_comp.symm)
    exact congrArg Additive.ofMul hv
  refine ⟨0, TrivialQuotient.hom_ext _ _, ?_⟩
  rw [zero_comp]
  exact (congrArg (fun g => CommGroupScheme.groupHom g) ha).symm

variable [CharZero F]

private theorem ambient_trivial (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G)
    (he : ∀ z : Geom G, (∀ t ∈ geomStable hG θ p, z * t = t * z) → z ^ 4 = 1) :
    HasTrivialSplitCenter G := by
  have := hG.isAffineHom
  exact trivial_of_exponent fun z hz => he z fun t _ => hz t

private theorem stable_trivial (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G)
    (he : ∀ z : Geom G, (∀ t ∈ geomStable hG θ p, z * t = t * z) → z ^ 4 = 1) :
    HasTrivialSplitCenter (stable hG θ p) := by
  have := hG.isAffineHom
  have : IsAffineHom (stable hG θ p).X.hom := (stableCentralizer hG θ p).1.isAffineHom
  apply trivial_of_exponent
  intro z hz
  apply StableIndexCount.stable_injective hG θ p
  rw [map_pow, map_one]
  apply he
  rintro _ ⟨t, rfl⟩
  exact (map_mul (GaloisH1.onPoints (stableι hG θ p)) z t).symm.trans
    ((congrArg (GaloisH1.onPoints (stableι hG θ p)) (hz t)).trans (map_mul _ _ _))

/-- The matrix commutant bound forces the split components on both sides of
the ellipticity condition to be trivial. -/
theorem elliptic_of_commutant (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G)
    (hq : IsQuasiSemisimple θ p)
    (he : ∀ z : Geom G, (∀ t ∈ geomStable hG θ p, z * t = t * z) → z ^ 4 = 1) :
    IsElliptic hG θ p := by
  have := hG.isAffineHom
  have := hG.smooth
  have : IsAffineHom (stable hG θ p).X.hom := (stableCentralizer hG θ p).1.isAffineHom
  have hs := splitComponent_of_trivial (stable_trivial hG θ p he)
  have ha := splitComponent_of_trivial (ambient_trivial hG θ p he)
  refine ⟨hq, trivialTorus F, trivialTorusHom _, hs, ?_⟩
  rw [TrivialQuotient.hom_ext (_ ≫ stableι hG θ p) (trivialTorusHom G)]
  refine ⟨ha.1.1, ?_, ?_⟩
  · rw [TrivialQuotient.range_eq_bot]
    intro T
    change (⊥ : Subgroup (T ⟶ G.X)) ≤ (twistedCenter θ).carrier T
    exact bot_le
  intro B b hb hbt
  have hc : IsCentral b := (isCentral_iff_range_le_center b).mpr
    fun T _ hx => (hbt T hx).1
  obtain ⟨g, hg⟩ := ha.exists_factor hb.1 hc
  intro T x hx
  obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hx
  refine SubgroupFunctor.mem_range.mpr ⟨y ≫ g.hom.hom, ?_⟩
  rw [Category.assoc, ← Grp.comp_hom_hom, hg]

end Center

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- Triviality of the split centre kills the space on which the quotient
difference acts. -/
theorem splitRegular_of_commutant (hG : IsConnectedReductive G) (θ : G ≅ G) (p : rationalPoints G)
    (he : ∀ z : Geom G, (∀ t ∈ geomStable hG θ p, z * t = t * z) → z ^ 4 = 1) :
    SplitRegular θ := by
  have := (ambient_trivial hG θ p he).characters hG
  have : Subsingleton (AdelicGroupPoints.RealCharacterDual F G) := by
    change Subsingleton (rationalCharacters G →+ ℝ)
    exact ⟨fun a b => AddMonoidHom.ext fun χ => by rw [Subsingleton.elim χ 0, map_zero, map_zero]⟩
  unfold SplitRegular
  rw [Subsingleton.elim (quotientDifference θ) 1]
  exact isUnit_one

/-- In the necessary direction the individual summability in the pair
expansion suffices for regrouping. -/
theorem ellipticPrenorms_of_pairExpansion (hx : RationalExpansionStatement.{u})
    (hm : HomogeneousMeasureStatement.{u}) (hi : EllipticIndexStatement.{u})
    (he : OrbitalSignStatement.{u}) (hp : OrbitalPoissonStatement.{u})
    (ha : SpecialPairsStatement.{u}) (hv : SpecialMeasureStatement.{u})
    (hc : SpecialComparisonStatement.{u}) (hexp : PairExpansionStatement.{u}) :
    EllipticPrenorms.{u} := by
  apply ellipticPrenorms_of_vanishing hx hm hi he hp
  have hb : RationalBlocksStatement.{u} :=
    rationalBlocks_of_summability (rationalSummability_of_expansion hx)
  have hs : PrestabilizationStatement.{u} := prestabilization_of_poisson hm hi ellipticClasses hb he hp
  let H : Comparisons.{u} := ⟨ha, specialIndex, specialBracket, hv⟩
  intro F _ _ G hG θ L D hθ hreg M N S hS ω f hw hf
  obtain ⟨Γ, hΓ⟩ := (ellipticClasses hG θ).2.1
  obtain ⟨⟨P, hP⟩, ht⟩ := hexp hG D hθ hreg ω hw
  obtain ⟨hsum, hpair⟩ := ht M N Γ P hΓ hP f hf
  obtain ⟨hn, hpre⟩ := (hs hG θ hθ hreg).2 M N
  obtain ⟨_, hblocks, htrace⟩ := hpre Γ S hΓ hS ω f hw hf
  have hspecial (X : SpecialData D) (hx : X.Elliptic) :=
    (hc hG D X.dx X.special hx hθ hreg X.normalized ω f hw hf).2 M.dz M.split
  have hr := sum_realized_blocks hG H hS hP M N f hspecial hblocks
  have h := hr.unique (hsum.hasSum.tsum_fiberwise (project hG H (P := P)))
  have hn' : (M.twistedTau N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hn.ne'
  have hall := mul_left_cancel₀ hn' (htrace.symm.trans hpair)
  let T : Set S := {p | ∃ q, D.SpecialPrenorm p.val.val q}
  exact add_eq_left.mp (((hblocks.subtype T).tsum_add_tsum_compl
    (hblocks.subtype Tᶜ)).trans (hall.trans h.symm))

end PairExpansion

/-- The matrix obstruction lies in the elliptic locus and, under the global
comparison inputs, contradicts the elliptic pair expansion. -/
theorem pairExpansionUnitary : PairExpansionUnitaryStatement.{u} := by
  intro F _ _ G hG θ L D σ ρ a P hq hσ ha hb hi hdet hsurj hgal horig hfull
  have he := SpecialPrenormObstruction.unitary_commutant hG θ 1 ρ a ha hi hdet hsurj hfull
  have hell := PairExpansion.elliptic_of_commutant hG θ 1 hq he
  have hreg := PairExpansion.splitRegular_of_commutant hG θ 1 he
  have hno := SpecialPrenormObstruction.unitary_obstruction hG 1 D σ hσ ρ σ.toRingEquiv.toRingHom
    a ha hb hdet hsurj hgal horig hfull
  have hmiss : ¬ PairExpansion.EllipticPrenorms.{u} := by
    intro hall
    obtain ⟨q, h⟩ := hall hG D hq hreg ⟨1, hell⟩
    exact hno q h
  refine ⟨hell, hreg, hno, hmiss, ?_⟩
  intro hx hm hi he hp ha hv hc hexp
  exact hmiss (PairExpansion.ellipticPrenorms_of_pairExpansion hx hm hi he hp ha hv hc hexp)

end Langlands.Stabilization.TwistedElliptic
