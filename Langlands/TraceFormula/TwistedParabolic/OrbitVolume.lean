import Langlands.TraceFormula.TwistedParabolic.FoldedCone
import Langlands.TraceFormula.TwistedParabolic.ConeDescent
import Langlands.Global.AdelicRelativeTruncationGammaTermConeFit

/-! # The signed volume polynomial on the space of orbit weights -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.TraceFormula.TwistedParabolic.OrbitCones

open GroupScheme GroupScheme.RealTorusSpace GroupScheme.ArthurRelative
  ProjectionProof ConeMatrices Analysis.ConeIntegral Analysis.PolyExpLimit

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {θ : G ≅ G} (b : BasedAction i ν θ)

local notation "Δ" => simpleRelativeRoots i ν
local notation "R" => roots b.perm
local notation "S" => rootFinset hG hi b
local notation "K₀" => S Set.univ
local notation "hK₀" => rootFinset_subset hG hi b Set.univ
local notation "A₀" => fun I => {a // a ∈ K₀ \ S I}
local notation "O₀" => fun I : Index b.perm => {o // o ∈ Iᶜ}
local notation "Y" => Relative b.perm
local notation "L₀" => project hG hi D b.perm
local notation "H₀" => fixedLevel hG hi hν D b
local notation "Γ₀" => gamma hG hi hν D b
local notation "v₀" => fun I => splitCoordinateVector hG hi ν D (S I) K₀ hK₀

/-- Orbit of an ordinary simple root outside the Levi. -/
def outsideOrbit (I : Index b.perm) (a : A₀ I) : O₀ I :=
  let d : Δ := ⟨a.val, hK₀ (Finset.mem_sdiff.mp a.property).1⟩
  ⟨orbit b.perm d, fun h => (Finset.mem_sdiff.mp a.property).2 (by
    rw [← Finset.mem_coe, coe_rootFinset]
    exact (mem_roots _ _ d).mpr h)⟩

local notation "p₀" => outsideOrbit hG hi b

theorem outsideOrbit_surjective (I : Index b.perm) : Function.Surjective (p₀ I) := by
  intro o
  have ha : o.val.out.val ∈ K₀ \ S I := by
    rw [Finset.mem_sdiff, ← Finset.mem_coe, ← Finset.mem_coe (s := S I),
      coe_rootFinset, coe_rootFinset, mem_roots, orbit_out, mem_roots, orbit_out]
    exact ⟨Set.mem_univ _, o.property⟩
  exact ⟨⟨_,ha⟩, Subtype.ext (orbit_out b o.val)⟩

set_option maxHeartbeats 800000 in
theorem splitCoordinateVector_repeatCoord (I : Index b.perm) (H : V T) :
    v₀ I (repeatCoord (p₀ I) (L₀ I H)) = H₀ I H := by
  have hI := rootFinset_mono hG hi b (Set.subset_univ I)
  have hf := fixedLevel_mem hG hi hν D b I H
  have hh : H₀ I H ∈ D.leviCorootSpace (S I : Set (characterLattice T))
      (K₀ : Set (characterLattice T)) := by
    rw [coe_rootFinset, coe_rootFinset, roots_top]
    exact hf.1
  apply sub_eq_zero.mp
  refine eq_zero_of_mem_leviCorootSpace hG hi D hν hI hK₀ (Submodule.sub_mem _
    ⟨splitCoordinateVector_mem_rootAnnihilator hG hi D hν hI hK₀ _,
      splitCoordinateVector_mem_span hG hi D hI hK₀ _⟩ hh) ?_
  intro a
  rw [map_sub, weight_splitCoordinateVector hG hi D hν hI hK₀, sub_eq_zero,
    coe_rootFinset, roots_top]
  let d : Δ := ⟨a.val, hK₀ (Finset.mem_sdiff.mp a.property).1⟩
  rw [weight_fixed hG hi hν D b hf.1.2 hf.2 d]
  exact (congrFun (project_fixedLevel hG hi hν D b I H) (p₀ I a)).symm

/-- Restricted root, written in the coordinates of the remaining orbit weights. -/
def orbitRootForm (I : Index b.perm) (o : O₀ I) : Y I →ₗ[ℝ] ℝ :=
  (eval T o.val.out.val).comp ((v₀ I).comp (repeatCoord (p₀ I)))

local notation "a₀" => orbitRootForm hG hi D b
local notation "w₀" => fun I (o : O₀ I) => (LinearMap.proj o : Y I →ₗ[ℝ] ℝ)

include hν in
theorem orbitRootForm_project (I : Index b.perm) (o : O₀ I) (H : V T) :
    a₀ I o (L₀ I H) = rootValue hG hi hν D b H I o.val := by
  change eval T _ (v₀ I (repeatCoord (p₀ I) (L₀ I H))) = _
  rw [splitCoordinateVector_repeatCoord hG hi hν D b]
  rfl

include hν in
theorem coneRootForm_repeatCoord (I : Index b.perm) (a : A₀ I) (y : Y I) :
    coneRootForm hG hi ν D (S I) K₀ hK₀ a (repeatCoord (p₀ I) y) = a₀ I (p₀ I a) y := by
  obtain ⟨H,rfl⟩ := project_surjective hG hi hν D b I y
  rw [orbitRootForm_project hG hi hν D b]
  change eval T a.val (v₀ I (repeatCoord (p₀ I) (L₀ I H))) = _
  rw [splitCoordinateVector_repeatCoord hG hi hν D b]
  exact (rootValue_orbit hG hi hν D b H I ⟨a.val, hK₀ (Finset.mem_sdiff.mp a.property).1⟩).symm

set_option maxHeartbeats 800000 in
theorem gamma_eq_gammaProd (I : Index b.perm) (H X : V T) :
    letI := orbitFintype hG hi b
    (Γ₀ H X I Set.univ : ℂ) = gammaProd (a₀ I) (w₀ I) (L₀ I H) (L₀ I X) := by
  let := orbitFintype hG hi b
  rw [gamma, transition_apply _ _ (Set.subset_univ I), gammaProd]
  rw [Int.cast_prod]
  refine (Finset.prod_subtype (p := fun o => o ∈ Iᶜ) (F := inferInstance) _ ?_ _).trans ?_
  · intro o
    simp
  refine Finset.prod_congr rfl fun o _ => ?_
  simp only [rootTest, weightTest, weightValue_top, map_sub, sub_pos,
    orbitRootForm_project hG hi hν D b, Int.cast_sub, apply_ite (Int.cast : ℤ → ℂ),
    Int.cast_one, Int.cast_zero]
  rfl

/-- Signed volume in the actual orbit coordinates for the interval from `I` to the top. -/
def gammaVolume (I : Index b.perm) (m : Measure (Y I)) : Y I → ℂ :=
  letI := orbitFintype hG hi b
  signedVolume m (a₀ I) (w₀ I)

include hν in
set_option maxHeartbeats 800000 in
theorem gammaVolume_mem_homPol (I : Index b.perm) (m : Measure (Y I)) [m.IsAddHaarMeasure] :
    gammaVolume hG hi D b I m ∈ homPol (Y I) (exponent b.perm I) := by
  let := orbitFintype hG hi b
  have hI := rootFinset_mono hG hi b (Set.subset_univ I)
  rw [exponent, Nat.card_eq_fintype_card]
  exact signedVolume_mem_homPol_of_surjective (p₀ I) (coneRootForm_repeatCoord hG hi hν D b I)
    (outsideOrbit_surjective hG hi b I) m (mixed_bijective hG hi D hν hI hK₀)
    (cone_support_bounded hG hi D hν hI hK₀) (coneNegativeForm (S I) K₀)
    (coneNegativeForm_neg hG hi D hν hI hK₀)

end Langlands.TraceFormula.TwistedParabolic.OrbitCones
