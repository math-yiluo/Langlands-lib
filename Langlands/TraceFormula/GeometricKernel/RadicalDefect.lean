import Langlands.TraceFormula.GeometricKernel.RadicalDilation
import Langlands.TraceFormula.GeometricKernel.RadicalSlice
import Langlands.TraceFormula.GeometricKernel.StructureProof
import Langlands.GroupScheme.Dynamic.LeviCocharacterCombination

/-! # Twisted conjugation as a Haar-preserving change of radical variable -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Opposite
open scoped CategoryTheory.MonObj

namespace Langlands.TraceFormula.GeometricKernel

open GroupScheme GroupScheme.RelativeRoot Global AdelicGroupPoints TwistedParabolic

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

section Dynamic

variable [Smooth G.X.hom] (χ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (ψ : G ≅ G)
  (he : CoordinateWeights.IsEquivariant (AutomorphicAction.conjugation χ)
    (AutomorphicAction.conjugation χ) ψ.hom.hom.hom)

include he in
omit [NumberField F] in
private theorem comp_mem_dynamic {T : Over (Spec (CommRingCat.of F))} {x : T ⟶ G.X}
    (hx : x ∈ (Dynamic.unipotent χ).carrier T) :
    x ≫ ψ.hom.hom.hom ∈ (Dynamic.unipotent χ).carrier T := by
  rw [dynamicUnipotent_eq_weightFiltration, weightFiltration] at hx ⊢
  rw [← semigroupSubgroup_map_equivariant_iso _ _ ψ he]
  exact ⟨x, hx, rfl⟩

/-- The defect of a point under an equivariant automorphism on the radical. -/
def radicalDefect (A : CommAlgCat (CommRingCat.of F)) (x : radicalPoints χ A) :
    radicalPoints χ A :=
  ⟨x.val⁻¹ * (x.val ≫ ψ.hom.hom.hom), mul_mem (inv_mem x.property)
    (comp_mem_dynamic χ ψ he x.property)⟩

local notation "R" => CommRingCat.of F
local notation "B" => CommAlgCat.of R (Adeles F)
local notation "U" => radicalPoints χ B

include he in
set_option maxHeartbeats 800000 in
/-- Rational surjectivity of the defect implies adelic Haar preservation. -/
theorem measurePreserving_radicalDefect
    (hs : ∀ y ∈ (Dynamic.unipotent χ).carrier (Over.mk (𝟙 _)),
      ∃ x ∈ (Dynamic.unipotent χ).carrier (Over.mk (𝟙 _)), x⁻¹ * (x ≫ ψ.hom.hom.hom) = y)
    (dn : Measure U) [dn.IsHaarMeasure] :
    MeasurePreserving (radicalDefect χ ψ he B) dn dn := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  refine RadicalCoordinates.measurePreserving (radicalDefect χ ψ he) ?_ ?_ ?_ dn
  · intro A A' f u v hv
    change v.val⁻¹ * (v.val ≫ ψ.hom.hom.hom) =
      G.affinePointMap f (u.val⁻¹ * (u.val ≫ ψ.hom.hom.hom))
    rw [hv, map_mul, map_inv, affinePointMap_apply, affinePointMap_apply, Category.assoc]
  · intro A t u v hv
    have hi := he _ t u.val
    rw [AutomorphicAction.conjugation_act, AutomorphicAction.conjugation_act, ← hv] at hi
    change v.val⁻¹ * (v.val ≫ ψ.hom.hom.hom) =
      _ * (u.val⁻¹ * (u.val ≫ ψ.hom.hom.hom)) * _
    rw [hi, hv]
    group
  · intro y
    have hy : basePointEquiv.symm y.val ∈ (Dynamic.unipotent χ).carrier (Over.mk (𝟙 _)) :=
      (Dynamic.unipotent χ).comp_mem _ y.property
    obtain ⟨x,hx,hxy⟩ := hs _ hy
    refine ⟨⟨basePointEquiv x, (Dynamic.unipotent χ).comp_mem _ hx⟩, Subtype.ext ?_⟩
    have h := congrArg (basePointEquiv (G := G)) hxy
    rw [map_mul, map_inv, basePointEquiv_comp ψ.hom, MulEquiv.apply_symm_apply] at h
    exact h

omit [NumberField F] [Smooth G.X.hom] [IsAffineHom G.X.hom] in
include he in
private theorem equivariant_inner {m : rationalPoints G}
    (hm : m ∈ (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _))) :
    CoordinateWeights.IsEquivariant (AutomorphicAction.conjugation χ)
      (AutomorphicAction.conjugation χ) (ψ ≪≫ G.innerIso m).hom.hom.hom := by
  intro T t x
  have hc := Dynamic.commute_cocharacter_of_mem_centralizer χ
    (show G.constantPoint m T ∈ (Dynamic.centralizer χ).carrier T from
      (Dynamic.centralizer χ).comp_mem _ hm) t
  have h := he T t x
  change (_ ≫ (ψ.hom ≫ (G.innerIso m).hom).hom.hom) =
    (AutomorphicAction.conjugation χ).act t (x ≫ (ψ.hom ≫ (G.innerIso m).hom).hom.hom)
  rw [Grp.comp_hom_hom, ← Category.assoc, ← Category.assoc, h,
    AutomorphicAction.conjugation_act, AutomorphicAction.conjugation_act,
    comp_innerIso_hom, comp_innerIso_hom]
  simpa only [mul_inv_rev, mul_assoc] using
    congrArg (fun z => z * (x ≫ ψ.hom.hom.hom) * z⁻¹) hc.eq

end Dynamic

namespace Adelic

variable [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G}
  {ν : cocharacterLattice T} {θ : G ≅ G} (b : BasedAction i ν θ) (I : Index b.perm)
  (hG : IsConnectedReductive G)
  [Mono i.hom.hom.left] (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
  {m s : rationalPoints G} (hm : m ∈ standardLeviPoints i ν (roots b.perm I))
  (hs : IsSemisimplePart θ m s) (hC : radicalCentralizer b I s = ⊥)

local notation "J" => roots b.perm I
local notation "N" => standardUnipotentPoints i ν J
local notation "U" => unipotent i ν J

include hG hi hν hm hs hC in
/-- In the absence of a nontrivial rational radical centralizer the twisted orbit
of the Levi element fills the rational radical slice. -/
theorem surjective_radicalAction :
    Function.Surjective (fun x : N => radicalAction b I hG hi hν hm x 1) := by
  intro y
  obtain ⟨⟨q,z⟩,hz⟩ := (radicalEquiv b I hG hi hν hm hs).surjective y
  have hz' : z.val = 1 := Subgroup.mem_bot.mp (le_of_eq hC z.property)
  refine ⟨q.out, ?_⟩
  change radicalAction b I hG hi hν hm q.out z.val = y at hz
  rwa [hz'] at hz

include hG hi hν hm hs hC in
set_option maxHeartbeats 1200000 in
/-- In a regular radical slice, adelic twisted conjugation of the Levi element,
read in left radical coordinates, preserves every Haar measure on the radical. -/
theorem exists_measurePreserving_radicalAction :
    ∀ (dn : Measure U) [dn.IsHaarMeasure], ∃ D : U → U,
      (∀ x, (D x).val * principal F G m =
        x.val⁻¹ * principal F G m * adelicPointsIso F θ x.val) ∧ MeasurePreserving D dn dn := by
  have : Smooth G.X.hom := hG.smooth
  obtain ⟨χ,-,hM,hN,hχ⟩ := b.exists_dynamic_of_index hG hi hν I
  have hm' : m ∈ (Dynamic.centralizer χ).carrier (Over.mk (𝟙 _)) := by
    rw [← hM]
    exact hm
  let ψ := θ ≪≫ G.innerIso m
  have he := equivariant_inner χ θ (isEquivariant_conjugation θ χ hχ) hm'
  have hsurj : ∀ y ∈ (Dynamic.unipotent χ).carrier (Over.mk (𝟙 _)),
      ∃ x ∈ (Dynamic.unipotent χ).carrier (Over.mk (𝟙 _)), x⁻¹ * (x ≫ ψ.hom.hom.hom) = y := by
    rw [← hN]
    intro y hy
    obtain ⟨x,hx⟩ := surjective_radicalAction b I hG hi hν hm hs hC ⟨y,hy⟩
    refine ⟨x.val, x.property, ?_⟩
    have hx' := congrArg Subtype.val hx
    change x.val⁻¹ * ((1 : N).val * m) * (x.val ≫ θ.hom.hom.hom) * m⁻¹ = y at hx'
    change x.val⁻¹ * (x.val ≫ (θ.hom ≫ (G.innerIso m).hom).hom.hom) = y
    rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_self]
    simpa only [Subgroup.coe_one, one_mul, mul_assoc] using hx'
  unfold unipotent
  rw [radical_eq, hN]
  intro dn hdn
  refine ⟨_, ?_, @measurePreserving_radicalDefect F _ _ G _ _ χ ψ he hsurj dn hdn⟩
  intro x
  change x.val⁻¹ * (x.val ≫ (θ.hom ≫ (G.innerIso m).hom).hom.hom) *
    rational F G (basePointEquiv m) =
      x.val⁻¹ * rational F G (basePointEquiv m) * (x.val ≫ θ.hom.hom.hom)
  rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, rational_basePointEquiv]
  group

end Adelic

end Langlands.TraceFormula.GeometricKernel
