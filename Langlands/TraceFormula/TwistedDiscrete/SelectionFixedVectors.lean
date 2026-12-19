import Langlands.TraceFormula.TwistedDiscrete.CanonicalSelectedTerm
import Langlands.Representation.Unitary.IntegratedIsometricSmoothDensityProof
import Langlands.Representation.Unitary.DiscretePartHilbertSum
import Langlands.Global.AdelicGroupPolish
import Langlands.Global.AdelicGroupProduct
import Langlands.Global.AdelicL2FiniteVectorDensity

/-! # Fixed vectors and smooth fixed vectors in the selection

For a level `K` commuting with the archimedean group, a closed invariant subspace with a nonzero
`K`-fixed vector has a nonzero `K`-fixed smooth vector. The smoothness clause in the selection is
therefore automatic, and the selection is the one of the source: irreducible summands with
nonzero `K`-invariants, infinitesimal character `ν` and Hecke character `c`.
-/

noncomputable section

set_option autoImplicit false

open MeasureTheory
open Langlands.Analysis Langlands.Archimedean
open scoped Manifold ContDiff TensorProduct

namespace Langlands.TraceFormula.TwistedDiscrete

universe uG uH uA uM uL

section Invariants

variable {G : Type uG} [Group G]
  {A : Type uA} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
  {HM : Type uM} [TopologicalSpace HM] (I : ModelWithCorners ℝ A HM) [I.Boundaryless]
  {L : Type uL} [Group L] [TopologicalSpace L] [ChartedSpace HM L] [LieGroup I ∞ L]
  [LieGroup I (minSmoothness ℝ 3) L]
  {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **The selection condition of the source** (Mœglin–Waldspurger X.5.1, p. 1206): `V` is an
irreducible subrepresentation with a nonzero `K`-fixed vector, the centre of the enveloping
algebra acts on its smooth vectors by `ν`, and the Hecke algebra of `K` acts on its `K`-fixed
vectors by `c`. Unlike `IsSelectedIrreducible`, the fixed vector is not required to be smooth. -/
def IsSelectedByInvariants (ρ : Representation ℂ G H) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (ι : L →* G)
    (ν : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)) →ₐ[ℂ] ℂ)
    (K GV : Subgroup G) (c : G → ℂ) (V : Submodule ℂ H) : Prop :=
  IsIrreducibleSubrepresentation ρ V ∧ (∃ v ∈ V, v ≠ 0 ∧ ∀ k ∈ K, ρ k v = v) ∧
    HasInfinitesimalCharacter I ρ hρ ι ν V ∧ HasSphericalCharacter ρ K GV c V

/-- A selected irreducible subrepresentation satisfies the selection condition of the source. -/
theorem IsSelectedIrreducible.isSelectedByInvariants {ρ : Representation ℂ G H}
    {hρ : ∀ g x, ‖ρ g x‖ = ‖x‖} {ι : L →* G}
    {ν : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra I L)) →ₐ[ℂ] ℂ}
    {K GV : Subgroup G} {c : G → ℂ} {V : Submodule ℂ H}
    (hV : IsSelectedIrreducible I ρ hρ ι ν K GV c V) :
    IsSelectedByInvariants I ρ hρ ι ν K GV c V := by
  obtain ⟨hirr, ⟨v, hv, hv0, hvK, -⟩, hinf, hsph⟩ := hV
  exact ⟨hirr, ⟨v, hv, hv0, hvK⟩, hinf, hsph⟩

end Invariants

section General

variable {G : Type uG} [Group G]
  {A : Type uA} [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  {L : Type uL} [Group L] [TopologicalSpace L] [T2Space L] [SecondCountableTopology L]
  [ChartedSpace A L] [LieGroup 𝓘(ℝ, A) ∞ L]
  {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Smooth fixed vectors.** Let `ρ` be a norm-preserving representation of `G` whose restriction
along `ι : L → G` to the Lie group `L` has continuous orbits, and let `K ≤ G` commute with `ι(L)`.
A closed `ρ`-invariant subspace `V` with a nonzero `K`-fixed vector contains a nonzero `K`-fixed
vector that is smooth for `L`. -/
theorem exists_fixed_smoothVector (ρ : Representation ℂ G H) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (ι : L →* G) (hcont : ∀ x : H, Continuous fun y : L => ρ (ι y) x) {K : Subgroup G}
    (hKι : ∀ k ∈ K, ∀ y : L, ι y * k = k * ι y) {V : Submodule ℂ H}
    (hVc : IsClosed (V : Set H)) (hVi : ∀ g, ∀ x ∈ V, ρ g x ∈ V) {v : H} (hvV : v ∈ V)
    (hv0 : v ≠ 0) (hvK : ∀ k ∈ K, ρ k v = v) :
    ∃ w ∈ V, w ≠ 0 ∧ (∀ k ∈ K, ρ k w = w) ∧
      Archimedean.IsSmoothVector 𝓘(ℝ, A) (archimedeanAction ρ hρ ι) w := by
  let : IsTopologicalGroup L := topologicalGroup_of_lieGroup 𝓘(ℝ, A) ∞
  let : LocallyCompactSpace L := ChartedSpace.locallyCompactSpace A L
  let : MeasurableSpace L := borel L
  have : BorelSpace L := ⟨rfl⟩
  let π := archimedeanAction ρ hρ ι
  -- the closed subspace of `K`-fixed vectors of `V`
  let W : Submodule ℂ H :=
    { carrier := {x | x ∈ V ∧ ∀ k ∈ K, ρ k x = x}
      add_mem' := fun {x y} hx hy =>
        ⟨V.add_mem hx.1 hy.1, fun k hk => by rw [map_add, hx.2 k hk, hy.2 k hk]⟩
      zero_mem' := ⟨V.zero_mem, fun k _ => map_zero _⟩
      smul_mem' := fun c x hx => ⟨V.smul_mem c hx.1, fun k hk => by rw [map_smul, hx.2 k hk]⟩ }
  have hWc : IsClosed (W : Set H) := by
    have hW : (W : Set H) = (V : Set H) ∩ ⋂ k ∈ K, {x | boundedAction ρ hρ k x = x} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, boundedAction_apply]
      rfl
    rw [hW]
    exact hVc.inter (isClosed_biInter fun k _ =>
      isClosed_eq (boundedAction ρ hρ k).continuous continuous_id)
  have : CompleteSpace W := hWc.completeSpace_coe
  have hWi : ∀ y : L, ∀ x ∈ W, (ρ.comp ι) y x ∈ W := by
    intro y x hx
    refine ⟨hVi _ x hx.1, fun k hk => ?_⟩
    change ρ k (ρ (ι y) x) = ρ (ι y) x
    rw [← Module.End.mul_apply, ← map_mul, ← hKι k hk y, map_mul, Module.End.mul_apply,
      hx.2 k hk]
  have hcomm : ∀ (y : L) (x : H), W.starProjection (π y x) = π y (W.starProjection x) := by
    intro y x
    simp only [π, archimedeanAction_apply]
    exact starProjection_map_comm (ρ.comp ι) (fun y x => hρ (ι y) x) hWi y x
  have hπcont : ∀ x : H, Continuous fun y : L => π y x := by
    intro x
    simpa only [π, archimedeanAction_apply] using hcont x
  have hdense : Dense (Archimedean.smoothVectors 𝓘(ℝ, A) π : Set H) :=
    integratedIsometricSmoothDensity.{uA, uL, uH} A L H (Measure.haar : Measure L) π
      (fun y x => by simp only [π, archimedeanAction_apply]; exact hρ _ _)
      (fun x => (hπcont x).aestronglyMeasurable) hπcont
  obtain ⟨s, hs, hsv⟩ :=
    Metric.mem_closure_iff.mp (hdense v) ‖v‖ (norm_pos_iff.mpr hv0)
  have hvW : v ∈ W := ⟨hvV, hvK⟩
  have hPs : W.starProjection s ∈ W := W.starProjection_apply_mem s
  refine ⟨W.starProjection s, hPs.1, ?_, hPs.2, ?_⟩
  · intro h0
    have hle : ‖v‖ ≤ dist v s := by
      calc ‖v‖ = ‖W.starProjection (v - s)‖ := by
            rw [map_sub, h0, sub_zero, Submodule.starProjection_eq_self_iff.mpr hvW]
        _ ≤ ‖v - s‖ := W.norm_starProjection_apply_le _
        _ = dist v s := (dist_eq_norm v s).symm
    exact absurd hsv (not_lt.mpr hle)
  · have heq : Archimedean.orbitMap π (W.starProjection s) =
        fun y => (W.starProjection.restrictScalars ℝ) (Archimedean.orbitMap π s y) := by
      funext y
      exact (hcomm y s).symm
    change ContMDiff 𝓘(ℝ, A) 𝓘(ℝ, H) ∞ (Archimedean.orbitMap π (W.starProjection s))
    rw [heq]
    exact (W.starProjection.restrictScalars ℝ).contDiff.contMDiff.comp hs

variable [LieGroup 𝓘(ℝ, A) (minSmoothness ℝ 3) L]

/-- **The selection by nonzero `K`-invariants.** When `K` commutes with `ι(L)` and the orbits of
`L` are continuous, `V` is selected exactly when it is an irreducible subrepresentation with a
nonzero `K`-fixed vector, infinitesimal character `ν` and Hecke character `c`: the smoothness of
the fixed vector in `IsSelectedIrreducible` is automatic. -/
theorem isSelectedIrreducible_iff_fixed (ρ : Representation ℂ G H) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (ι : L →* G) (hcont : ∀ x : H, Continuous fun y : L => ρ (ι y) x)
    (ν : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, A) L))
      →ₐ[ℂ] ℂ)
    {K : Subgroup G} (hKι : ∀ k ∈ K, ∀ y : L, ι y * k = k * ι y) (GV : Subgroup G)
    (c : G → ℂ) (V : Submodule ℂ H) :
    IsSelectedIrreducible 𝓘(ℝ, A) ρ hρ ι ν K GV c V ↔
      IsSelectedByInvariants 𝓘(ℝ, A) ρ hρ ι ν K GV c V := by
  refine ⟨IsSelectedIrreducible.isSelectedByInvariants 𝓘(ℝ, A), ?_⟩
  rintro ⟨hirr, ⟨v, hv, hv0, hvK⟩, hinf, hsph⟩
  obtain ⟨w, hw, hw0, hwK, hws⟩ :=
    exists_fixed_smoothVector (A := A) ρ hρ ι hcont hKι hirr.1 hirr.2.2.1 hv hv0 hvK
  exact ⟨hirr, ⟨w, hw, hw0, hwK, hws⟩, hinf, hsph⟩

/-- The selected isotypic parts are the isotypic parts of the irreducible subrepresentations with
nonzero `K`-invariants, infinitesimal character `ν` and Hecke character `c`. -/
theorem mem_selectedParts_iff_fixed (ρ : Representation ℂ G H) (hρ : ∀ g x, ‖ρ g x‖ = ‖x‖)
    (ι : L →* G) (hcont : ∀ x : H, Continuous fun y : L => ρ (ι y) x)
    (ν : Subalgebra.center ℂ (UniversalEnvelopingAlgebra ℂ (ℂ ⊗[ℝ] GroupLieAlgebra 𝓘(ℝ, A) L))
      →ₐ[ℂ] ℂ)
    {K : Subgroup G} (hKι : ∀ k ∈ K, ∀ y : L, ι y * k = k * ι y) (GV : Subgroup G)
    (c : G → ℂ) (E : isotypicParts ρ hρ) :
    E ∈ selectedParts 𝓘(ℝ, A) ρ hρ ι ν K GV c ↔
      ∃ V : Submodule ℂ H, IsSelectedByInvariants 𝓘(ℝ, A) ρ hρ ι ν K GV c V ∧
        isotypicPart ρ hρ V = E :=
  exists_congr fun V =>
    and_congr_left' (isSelectedIrreducible_iff_fixed ρ hρ ι hcont ν hKι GV c V)

end General

section Canonical

open _root_.CategoryTheory _root_.AlgebraicGeometry
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open scoped _root_.CategoryTheory.MonObj

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G) {d : ℕ}
  (hsmooth : SmoothOfRelativeDimension d G.X.hom)

omit [LocallyOfFiniteType G.X.hom] in
/-- A point of `G(𝔸_F)` with trivial archimedean coordinate commutes with `G(F_∞)`. -/
theorem ofInfinite_mul_eq_of_infinite_eq_one (y : InfiniteAdelicGroupPoints F G)
    {k : AdelicGroupPoints F G} (hk : infinite F G k = 1) :
    ofInfinite F G y * k = k * ofInfinite F G y := by
  have hk' : ofFinite F G (finite F G k) = k := by
    apply (split F G).injective
    simp only [split_apply, infinite_ofFinite, finite_ofFinite, hk]
  rw [← hk']
  exact factors_commute F G y (finite F G k)

/-- **The canonical selection by nonzero `K`-invariants.** For a level `K` with trivial
archimedean coordinates, the canonical selected isotypic parts are the isotypic parts of the
irreducible subrepresentations of `L²` with nonzero `K`-invariants, infinitesimal character `ν`
and Hecke character `c`. -/
theorem mem_canonicalSelectedParts_iff_fixed (ν : CanonicalInfinitesimalCharacter F G hsmooth)
    {K : Subgroup (AdelicGroupPoints F G)} (hK : ∀ k ∈ K, infinite F G k = 1)
    (GV : Subgroup (AdelicGroupPoints F G)) (c : AdelicGroupPoints F G → ℂ)
    (E : isotypicParts (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG)
      (norm_canonicalL2RightAction hG)) :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := InfiniteAdelicGroupPoints.smoothChartedSpace F G hsmooth
    letI := InfiniteAdelicGroupPoints.smoothLieGroup F G hsmooth
    letI : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
    E ∈ canonicalSelectedParts F G hG hsmooth ν K GV c ↔
      ∃ V : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G)),
        IsSelectedByInvariants 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d)
          (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG)
          (norm_canonicalL2RightAction hG) (ofInfinite F G).toMonoidHom ν K GV c V ∧
        isotypicPart (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG)
          (norm_canonicalL2RightAction hG) V = E := by
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := InfiniteAdelicGroupPoints.smoothChartedSpace F G hsmooth
  let := InfiniteAdelicGroupPoints.smoothLieGroup F G hsmooth
  let : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) (minSmoothness ℝ 3)
    (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
  exact mem_selectedParts_iff_fixed
    (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG) (norm_canonicalL2RightAction hG)
    (ofInfinite F G).toMonoidHom
    (fun x => (continuous_canonicalL2RightAction_orbit hG x).comp (ofInfinite F G).continuous) ν
    (fun k hk y => ofInfinite_mul_eq_of_infinite_eq_one y (hK k hk)) GV c E

/-- **The selection at level `K^V`** (Mœglin–Waldspurger X.5.1): the selected isotypic parts at
level `K^V = ∏_{p ∉ V} L_p` are the isotypic parts of the irreducible subrepresentations of `L²`
with nonzero `K^V`-invariants, infinitesimal character `ν`, and on whose `K^V`-invariants the
double-coset sums over `K^V g K^V`, `g ∈ G(𝔸^V)`, act by `c(g)`. -/
theorem mem_levelSelectedParts_iff_fixed (ν : CanonicalInfinitesimalCharacter F G hsmooth)
    (L : ∀ p : Langlands.Global.FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))
    (V : Finset (Langlands.Global.FinitePlace F)) (c : AdelicGroupPoints F G → ℂ)
    (E : isotypicParts (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG)
      (norm_canonicalL2RightAction hG)) :
    letI := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
    letI := InfiniteAdelicGroupPoints.smoothChartedSpace F G hsmooth
    letI := InfiniteAdelicGroupPoints.smoothLieGroup F G hsmooth
    letI : LieGroup 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d) (minSmoothness ℝ 3)
      (InfiniteAdelicGroupPoints F G) := LieGroup.of_le (n := ∞) (by simp)
    E ∈ levelSelectedParts hG hsmooth ν L V c ↔
      ∃ W : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G)),
        IsSelectedByInvariants 𝓘(ℝ, InfiniteAdelicGroupPoints.smoothModel F d)
          (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG)
          (norm_canonicalL2RightAction hG) (ofInfinite F G).toMonoidHom ν
          (CanonicalSelectedTrace.outside (G := G) L V) (awayPoints F G V) c W ∧
        isotypicPart (canonicalL2RightAction F G centralSplitTorusCharacter.{0} hG)
          (norm_canonicalL2RightAction hG) W = E :=
  mem_canonicalSelectedParts_iff_fixed hG hsmooth ν
    (fun k (hk : k ∈ CanonicalSelectedTrace.outside (G := G) L V) => hk.1) _ c E

end Canonical

end Langlands.TraceFormula.TwistedDiscrete
