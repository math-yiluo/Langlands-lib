import Langlands.TraceFormula.TwistedParabolic.ConeDescent

/-! # Measurability of the relative cone factors -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical Pointwise

namespace Langlands.TraceFormula.TwistedParabolic.OrbitCones

open GroupScheme GroupScheme.RealTorusSpace GroupScheme.ArthurRelative
  ProjectionProof ConeMatrices Global AdelicGroupPoints ArthurTruncation ArthurParabolicSpaces

variable {F : Type} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
  (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {θ : G ≅ G} (b : BasedAction i ν θ)

local notation "Δ" => simpleRelativeRoots i ν
local notation "R" => roots b.perm
local notation "πₐ" => levelProjection hG hi ν D
local notation "W" => orbitWeight hG hi D b.perm
local notation "fixH" => fixedHeight hG hi hν D b
local notation "B₀" => dual hG hi hν D b
local notation "Γ₀" => gamma hG hi hν D b
local notation "L₀" => project hG hi D b.perm

variable [NumberField F]
  {K : Subgroup (AdelicGroupPoints F G)}
  (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))

local notation "A" => AdelicGroupPoints F G
local notation "ht" => height hi hK hρ

/-- Any linear coordinate of the fixed relative height is continuous on the group. -/
theorem continuous_fixedHeight (l : V T →ₗ[ℝ] ℝ) (t : V T) :
    Continuous (fun x : A => l (fixH (ht x - t))) := by
  let := orbitFintype hG hi b
  let E := b.fixedRelative D (R ∅) Δ
  let e := LinearEquiv.ofBijective ((L₀ ∅).domRestrict E) (bijective_ker hG hi hν D b ∅).1
  let a := l.comp (E.subtype.comp e.symm.toLinearMap)
  have hp : Continuous (fun x : A => L₀ ∅ (ht x - t)) := by
    apply continuous_pi
    intro o
    simp only [map_sub, Pi.sub_apply]
    exact (continuous_orbitWeight_height hG hi hν D b hK hρ o.val).sub continuous_const
  exact a.continuous_of_finiteDimensional.comp hp

private theorem measurable_weightTest (J : Index b.perm) (o : Orbit b.perm) (t : V T) :
    Measurable (fun x : A => weightTest hG hi hν D b (ht x - t) J o) := by
  let l := (W o).comp (LinearMap.id - πₐ (R J))
  have h := continuous_fixedHeight hG hi hν D b hK hρ l t
  exact Measurable.ite (isOpen_lt continuous_const h).measurableSet measurable_const measurable_const

theorem measurable_dual (I J : Index b.perm) (t : V T) :
    Measurable (fun x : A => (B₀ (ht x - t) I J : ℂ)) := by
  let := orbitFintype hG hi b
  suffices h : Measurable (fun x : A => B₀ (ht x - t) I J) from
    (measurable_of_countable (Int.cast : ℤ → ℂ)).comp h
  by_cases hIJ : I ⊆ J
  · simp only [dual, signedDual, transition_apply _ _ hIJ, Pi.zero_apply]
    refine Finset.measurable_prod _ fun o _ => ?_
    exact measurable_const.sub (measurable_weightTest hG hi hν D b hK hρ J o t)
  · simp only [dual, signedDual, transition_of_not_subset _ _ hIJ]
    exact measurable_const

theorem measurable_shiftGamma (J : Index b.perm) (t : V T) (z : A) :
    Measurable (fun x : A => (shiftGamma hG hi hν D b hK hρ J t x z : ℂ)) := by
  let := orbitFintype hG hi b
  suffices h : Measurable (fun x : A => shiftGamma hG hi hν D b hK hρ J t x z) from
    (measurable_of_countable (Int.cast : ℤ → ℂ)).comp h
  have he (x : A) : ht x - t - (ht x - ht (x * z)) = ht (x * z) - t := by abel
  simp only [shiftGamma, gamma, transition_apply _ _ (Set.subset_univ J), he]
  refine Finset.measurable_prod _ fun o _ => ?_
  refine Measurable.sub ?_ ((measurable_weightTest hG hi hν D b hK hρ Set.univ o t).comp
    (measurable_mul_const z))
  have h := continuous_fixedHeight hG hi hν D b hK hρ ((eval T o.out.val).comp (πₐ (R J))) t
  exact Measurable.ite (isOpen_lt continuous_const h).measurableSet measurable_const measurable_const

end Langlands.TraceFormula.TwistedParabolic.OrbitCones
