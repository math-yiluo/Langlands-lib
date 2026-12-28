import Langlands.GroupScheme.Reductive.DominantMultipleRootData
import Langlands.GroupScheme.Reductive.SplitRootKernelCenterProof
import Langlands.GroupScheme.Rational.PieceTorusCharacter
import Langlands.GroupScheme.Torus.LatticeGalois

/-! # Matching simple root values by fixed cocharacters -/

noncomputable section
open CategoryTheory AlgebraicGeometry Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.TwistedElliptic.PinnedFixedCocharacters
open GroupScheme RootDatum.DominantMultiple
universe u
set_option backward.isDefEq.respectTransparency false
variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G) (e : p.Iso p)
local notation "S" => Spec (CommRingCat.of k)

/-- The square of the Cartan determinant clears denominators for all assignments
of simple pairings. Invariance of the solution inside the coroot span follows
from uniqueness there, even for a twist of infinite order on the full torus. -/
theorem exists_fixed_cocharacter :
    ∃ d : ℤ, 0 < d ∧ ∀ f : p.rootIndex → ℤ, (∀ i, f (e.indexEquiv i) = f i) →
      ∃ ν : cocharacterLattice p.torus, cocharacterLattice.congr e.torusIso ν = ν ∧
        ∀ i ∈ p.base.support, latticePairing p.torus (p.rootDatum.root i) ν = d * f i := by
  classical
  let A := cartan p.rootDatum p.base
  refine ⟨A.det * A.det, mul_self_pos.mpr (cartan_det_ne_zero _ _), ?_⟩
  intro f hf
  let v : p.base.support → ℤ := A.adjugate.mulVec (fun i => f i)
  let ν := A.det • ∑ i : p.base.support, v i • p.rootDatum.coroot i
  have hv : A.mulVec v = A.det • (fun i : p.base.support => f i) := by
    unfold v
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate,
      Matrix.smul_mulVec, Matrix.one_mulVec]
  have hν (i : p.rootIndex) (hi : i ∈ p.base.support) :
      latticePairing p.torus (p.rootDatum.root i) ν = A.det * A.det * f i := by
    unfold ν
    rw [← p.isRootDatum.1, map_zsmul, smul_eq_mul, mul_assoc]
    congr 1
    have h := congrFun hv ⟨i, hi⟩
    simpa [Matrix.mulVec, dotProduct, A, cartan, map_sum, mul_comm] using h
  refine ⟨ν, ?_, hν⟩
  apply sub_eq_zero.mp
  apply eq_zero_of_mem_corootSpan p.rootDatum p.base
  · change (cocharacterLattice.congr e.torusIso).toAddMonoidHom ν - ν ∈ _
    unfold ν
    rw [map_zsmul, map_sum]
    apply Submodule.sub_mem
    · refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => ?_)
      rw [map_zsmul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e.indexEquiv i, (e.coroot_eq i).symm⟩)
    · exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
  · intro j hj
    obtain ⟨i, rfl⟩ := e.indexEquiv.surjective j
    rw [p.isRootDatum.1, map_sub, hν _ hj, hf, ← e.root_eq, latticePairing_congr,
      hν _ ((e.simple_iff i).mpr hj), sub_self]

private theorem center_of_simple (z : rationalPoints p.torus.toGrp)
    (hz : ∀ i ∈ p.base.support, p.charEval (p.rootDatum.root i) z = 1) :
    rationalPoints.map p.inclusion z ∈ (center G).carrier (Over.mk (𝟙 S)) := by
  refine (splitRootKernelCenter k G p.torus p.inclusion p.isConnectedReductive p.isSplitTorus
    p.isMaximalTorus _ _).2 ⟨z, rfl, ?_⟩
  intro β hβ
  rw [← p.isRootDatum.2.1] at hβ
  obtain ⟨b, rfl⟩ := hβ
  suffices ∀ χ ∈ Submodule.span ℤ (p.rootDatum.root '' p.base.support),
      characterLattice.pointCharacters p.torus (Over.mk (𝟙 S)) z (.ofAdd χ) = 1 from
    this _ (p.base.root_mem_span_int b)
  intro χ hχ
  induction hχ using Submodule.span_induction with
  | mem χ hχ =>
      obtain ⟨i, hi, rfl⟩ := hχ
      have h := hz i hi
      rw [SplitPinning.charEval, rationalCharacterEval_apply] at h
      have h' : z ≫ (CommGroupScheme.groupHom (p.rootDatum.root i)).hom.hom = 1 := by
        apply (Gm.affinePointsEquiv (𝟙 S)).injective
        rw [map_one]
        exact h
      change Gm.pointsEquiv _ _ (z ≫ (CommGroupScheme.groupHom (p.rootDatum.root i)).hom.hom) = 1
      rw [h', map_one]
  | zero => exact map_one _
  | add a b _ _ ha hb => rw [ofAdd_add, map_mul, ha, hb, one_mul]
  | smul n χ _ h => rw [ofAdd_zsmul, map_zpow, h, one_zpow]

private theorem value_invariant (x : rationalPoints p.torus.toGrp)
    (hx : rationalPoints.map (CommGroupScheme.groupHom e.torusIso.hom) x = x)
    (i : p.rootIndex) :
    p.charEval (p.rootDatum.root (e.indexEquiv i)) x = p.charEval (p.rootDatum.root i) x := by
  have h := p.charEval_map e.torusIso.hom (p.rootDatum.root (e.indexEquiv i)) x
  rw [hx, ← e.root_eq, characterLattice.congr_apply, Iso.hom_inv_id_assoc] at h
  rw [← e.root_eq, characterLattice.congr_apply]
  exact h

private theorem root_of_unit [IsAlgClosed k] {d : ℤ} (hd : 0 < d) (t : kˣ) :
    ∃ y : kˣ, y ^ d = t := by
  have hn : 0 < d.toNat := by omega
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (t : k) hn
  have hne : z ≠ 0 := by
    intro h
    rw [h, zero_pow hn.ne'] at hz
    exact t.ne_zero hz.symm
  refine ⟨Units.mk0 z hne, ?_⟩
  rw [← Int.toNat_of_nonneg hd.le, zpow_natCast]
  exact Units.ext hz

/-- Modulo any subgroup containing the images of the fixed cocharacters, a
fixed point of the pinned torus is represented by a central element. -/
theorem correct [IsAlgClosed k] (x : rationalPoints p.torus.toGrp)
    (hx : rationalPoints.map (CommGroupScheme.groupHom e.torusIso.hom) x = x)
    (H : Subgroup (rationalPoints p.torus.toGrp))
    (hH : ∀ ν : cocharacterLattice p.torus, cocharacterLattice.congr e.torusIso ν = ν →
      ∀ t : kˣ, p.torusCocharacterPoint ν t ∈ H) :
    ∃ y ∈ H, rationalPoints.map p.inclusion (x / y) ∈ (center G).carrier (Over.mk (𝟙 S)) := by
  classical
  obtain ⟨d, hd, h⟩ := exists_fixed_cocharacter p e
  let f := fun i => p.charEval (p.rootDatum.root i) x
  have lift (a : kˣ) : ∃ y ∈ H, ∀ i ∈ p.base.support,
      p.charEval (p.rootDatum.root i) y = if f i = a then a else 1 := by
    obtain ⟨ν, hν, hp⟩ := h (fun i => if f i = a then 1 else 0) (by
      intro i
      rw [show f (e.indexEquiv i) = f i from value_invariant p e x hx i])
    obtain ⟨t, ht⟩ := root_of_unit hd a
    refine ⟨_, hH ν hν t, fun i hi => ?_⟩
    rw [p.charEval_torusCocharacterPoint, hp i hi]
    split <;> simp [ht]
  choose y hy he using lift
  let A := p.base.support.image f
  refine ⟨∏ a ∈ A, y a, H.prod_mem (fun a _ => hy a), center_of_simple p _ ?_⟩
  intro i hi
  have hfi : f i ∈ A := Finset.mem_image_of_mem f hi
  rw [map_div, map_prod, Finset.prod_eq_single_of_mem (f i) hfi, he _ i hi, ite_eq_left rfl]
  · exact div_self' _
  · intro a _ ha
    rw [he _ i hi, ite_eq_right (Ne.symm ha)]

end Langlands.Stabilization.TwistedElliptic.PinnedFixedCocharacters
