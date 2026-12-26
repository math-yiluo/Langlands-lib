import Langlands.Stabilization.Vanishing.QuaternionVanishing
import Langlands.Stabilization.Vanishing.QuaternionLeviProof
import Langlands.Stabilization.Vanishing.GlobalVanishingProof
import Langlands.Stabilization.Vanishing.GlobalSplittingProof
import Langlands.Stabilization.Vanishing.RelevantTuplesProof
import Langlands.GroupScheme.Rational.CentralCocharacterReduction
import Langlands.GroupScheme.Absolute.AutomorphismStableBorelConstruction
import Langlands.GroupScheme.Absolute.RationalPointClosureSolvable
import Langlands.Algebra.CentralSimple.FiniteGaloisSplitting
import Langlands.Group.GL.OppositeRootNonsolvable
import Langlands.Automorphic.DivisionMemberGammaExistsReduction

/-! # Proof of global vanishing for the diagonal torus of `GL₂` and `GL₁(D)` -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite Langlands.Global Langlands.GroupScheme
open scoped CategoryTheory.MonObj Classical TensorProduct
open Langlands.Stabilization.Geometric Langlands.Endoscopy.Global

namespace Langlands.Stabilization.Vanishing

universe u

section Units

variable {K : Type u} [Field K]

/-- Square matrices over a subsingleton index set commute. -/
theorem matrix_mul_comm_of_subsingleton {n : Type*} [Fintype n] [Subsingleton n] {L : Type*}
    [CommRing L] (A B : Matrix n n L) : A * B = B * A := by
  ext i j
  have hj : j = i := Subsingleton.elim j i
  subst hj
  simp only [Matrix.mul_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : k = j := Subsingleton.elim k j
  subst hk
  exact mul_comm _ _

/-- For a noncommutative central division algebra `D` of finite dimension over a field of
characteristic zero, the group `(K̄ ⊗ D)ˣ` is not solvable: it contains `GL_n(L)` for a
splitting field `L` and some `n ≥ 2`. -/
theorem not_isSolvable_units_tensor [CharZero K] {D : Type u} [Ring D] [Algebra K D]
    [Algebra.IsCentral K D] {d : ℕ} (b : Module.Basis (Fin d) K D)
    (hdiv : ∀ x : D, x ≠ 0 → IsUnit x) (hnc : ∃ x y : D, x * y ≠ y * x) :
    ¬ Group.IsSolvable (AlgebraicClosure K ⊗[K] D)ˣ := by
  intro hs
  have : Nontrivial D := by
    obtain ⟨x, y, hxy⟩ := hnc
    exact ⟨⟨x * y, y * x, hxy⟩⟩
  have : FiniteDimensional K D := Module.Finite.of_basis b
  have : IsSimpleRing D := Automorphic.DivisionHeckeClass.isSimpleRing_of_forall_ne_zero_isUnit hdiv
  let L := CentralSimple.finiteGaloisSplittingField K D
  let c := CentralSimple.finiteGaloisSplittingChart K D
  have hn : ∃ i j : Fin (CentralSimple.reducedDegree K D), i ≠ j := by
    by_contra h
    push Not at h
    have : Subsingleton (Fin (CentralSimple.reducedDegree K D)) := ⟨h⟩
    obtain ⟨a₁, a₂, ha⟩ := exists_units_ne_of_noncomm (K := K) hdiv hnc L
    apply ha
    apply Units.ext
    apply c.injective
    simp only [Units.val_mul, map_mul]
    exact matrix_mul_comm_of_subsingleton _ _
  obtain ⟨i, j, hij⟩ := hn
  let ιL : L →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  let φ : L ⊗[K] D →ₐ[K] AlgebraicClosure K ⊗[K] D :=
    Algebra.TensorProduct.map ιL (AlgHom.id K D)
  have hφ : Function.Injective φ := by
    show Function.Injective (LinearMap.rTensor D ιL.toLinearMap)
    exact Module.Flat.rTensor_preserves_injective_linearMap _ ιL.injective
  let f : Matrix (Fin (CentralSimple.reducedDegree K D)) (Fin (CentralSimple.reducedDegree K D))
      L →* AlgebraicClosure K ⊗[K] D :=
    (φ.toRingHom.comp c.symm.toRingEquiv.toRingHom).toMonoidHom
  have hf : Function.Injective f := hφ.comp c.symm.injective
  have := hs
  have hsol : Group.IsSolvable (GeneralLinear (CentralSimple.reducedDegree K D) L) :=
    Group.isSolvable_of_isSolvable_injective (f := Units.map f) (Units.map_injective hf)
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have : Infinite L := Infinite.of_injective (Nat.cast : ℕ → L) Nat.cast_injective
  exact GeneralLinear.OppositeRootNonsolvable.not_isSolvable
    (H := (⊤ : Subgroup (GeneralLinear (CentralSimple.reducedDegree K D) L))) i j hij
    (fun _ => Subgroup.mem_top _) (fun _ => Subgroup.mem_top _) inferInstance

/-- The geometric point `Spec K̄ ⟶ Spec K` in the form used for Galois cocycles is the
algebraic closure point. -/
def barSpecIso : barSpec K ≅ algebraicClosurePoint K :=
  Over.isoMk (Iso.refl _) (by simp [algebraicClosurePoint, toAlgebraicClosure]; rfl)

/-- A group isomorphic to `GL₁(D)`, for a noncommutative division algebra `D` of finite
dimension over a field of characteristic zero, is not quasi-split: a quasi-split group whose
cocharacters are all central is solvable, while `(K̄ ⊗ D)ˣ` is not. -/
theorem not_isQuasiSplit_of_iso_units [CharZero K] {D : Type u} [Ring D] [Algebra K D]
    [Algebra.IsCentral K D] {d : ℕ} (b : Module.Basis (Fin d) K D)
    (hdiv : ∀ x : D, x ≠ 0 → IsUnit x) (hnc : ∃ x y : D, x * y ≠ y * x)
    {G : GroupScheme (Spec (CommRingCat.of K))} (e : G ≅ FiniteAlgebraUnits.groupScheme b) :
    ¬ IsQuasiSplit G := by
  intro hG
  have : Nontrivial D := by
    obtain ⟨x, y, hxy⟩ := hnc
    exact ⟨⟨x * y, y * x, hxy⟩⟩
  have hsol := hG.isSolvableGroupScheme_of_central_cocharacters
    parabolicDynamic (fun χ => by
      have hc : IsCentral (χ ≫ e.hom) :=
        FiniteAlgebraUnits.isCentral_of_isSplitTorus b hdiv
          (T := Gm (Spec (CommRingCat.of K))) (χ ≫ e.hom) isSplitTorus_gm
      have hc' : IsCentral χ := by
        have h := hc.comp_iso e.symm
        simpa only [Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id] using h
      exact Dynamic.centralizer_eq_top_of_isCentral χ hc')
  have hpts := AutomorphismStableBorel.isSolvable_points_of_isSolvableGroupScheme hsol
  let E : (algebraicClosurePoint K ⟶ G.X) ≃* (AlgebraicClosure K ⊗[K] D)ˣ :=
    (pointsMulEquivOfIso barSpecIso G.X).trans ((isoPointsEquiv e (barSpec K)).trans
      (FiniteAlgebraUnits.affinePointsEquiv b (CommAlgCat.of K (AlgebraicClosure K))))
  exact not_isSolvable_units_tensor b hdiv hnc
    (Group.isSolvable_of_surjective (f := E.toMonoidHom) E.surjective)

end Units

/-- Proof of `QuaternionVanishingStatement`. -/
theorem quaternionVanishing : QuaternionVanishingStatement := by
  intro F _ _ Dq _ _ _ b hdiv S hS e Z ζ _ _ V _ _ _ D _ J T C P H
  have hnc := exists_mul_ne_of_central b
  have inner : ¬ S.G.toMultipleGroup.IsQuasiSplit := by
    rintro ⟨j, hj⟩
    obtain ⟨ej⟩ := hS j
    exact not_isQuasiSplit_of_iso_units b hdiv hnc ej hj
  exact ⟨inner, (quaternionLevi F Dq b hdiv S.G hS S.twist e).2.1, globalVanishing _ inner _ H⟩

/-- If the diagonal map `E ⧸ U → ∏ᵢ E ⧸ Wᵢ` is surjective and `E ⧸ U` is a line, then at most
one of the subspaces `Wᵢ` is proper. -/
theorem eq_of_splittingDiagonal_surjective {E : Type*} [AddCommGroup E] [Module ℝ E]
    {κ : Type*} {U : Submodule ℝ E} {W : κ → Submodule ℝ E} {inc : ∀ i, U ≤ W i}
    (hs : Function.Surjective (splittingDiagonal U W inc))
    (hU : Module.finrank ℝ (E ⧸ U) = 1) {i j : κ} (hi : W i ≠ ⊤) (hj : W j ≠ ⊤) : i = j := by
  by_contra hij
  have : Nontrivial (E ⧸ W i) := Submodule.Quotient.nontrivial_iff.2 hi
  have : Nontrivial (E ⧸ W j) := Submodule.Quotient.nontrivial_iff.2 hj
  obtain ⟨a, ha⟩ := exists_ne (0 : E ⧸ W i)
  obtain ⟨c, hc⟩ := exists_ne (0 : E ⧸ W j)
  obtain ⟨u, hu⟩ := hs (Pi.single i a)
  obtain ⟨w, hw⟩ := hs (Pi.single j c)
  have hu0 : u ≠ 0 := by
    rintro rfl
    have h := congrFun hu i
    rw [map_zero, Pi.single_eq_same] at h
    exact ha h.symm
  obtain ⟨t, ht⟩ := (finrank_eq_one_iff_of_nonzero' u hu0).1 hU w
  have h := congrFun hw j
  rw [← ht, map_smul, Pi.smul_apply, hu, Pi.single_eq_of_ne' hij, smul_zero,
    Pi.single_eq_same] at h
  exact hc h.symm

/-- The set `I(Mᵢ)` does not change when the Levi is replaced by an isomorphic group. -/
theorem leviIndices_iso_comp {K : Type u} [Field K] [CharZero K] (G : MultipleGroup K)
    (i : G.Index) {L L' : GroupScheme (Spec (CommRingCat.of K))} (e : L' ≅ L)
    (m : L ⟶ (G.component i).G) : G.leviIndices i (e.hom ≫ m) = G.leviIndices i m := by
  have key : ∀ {T : Over (Spec (CommRingCat.of K))} (p : (T ⟶ (G.component i).G.X) → Prop),
      (∃ x : T ⟶ L'.X, p (x ≫ (e.hom ≫ m).hom.hom)) ↔ ∃ x : T ⟶ L.X, p (x ≫ m.hom.hom) := by
    intro T p
    constructor
    · rintro ⟨x, hx⟩
      exact ⟨x ≫ e.hom.hom.hom, by simpa only [Grp.comp_hom_hom, Category.assoc] using hx⟩
    · rintro ⟨x, hx⟩
      refine ⟨x ≫ e.inv.hom.hom, ?_⟩
      have h : e.inv.hom.hom ≫ (e.hom ≫ m).hom.hom = m.hom.hom := by
        rw [Grp.comp_hom_hom, ← Category.assoc, ← Grp.comp_hom_hom, e.inv_hom_id,
          Grp.id_hom_hom, Category.id_comp]
      rwa [Category.assoc, h]
  ext j
  constructor
  · rintro ⟨h, hh, N, n, hn, himg⟩
    exact ⟨h, hh, N, n, hn, fun a y =>
      (key (fun w => (h.ψ j i).toFun a w = y)).symm.trans (himg a y)⟩
  · rintro ⟨h, hh, N, n, hn, himg⟩
    exact ⟨h, hh, N, n, hn, fun a y =>
      (key (fun w => (h.ψ j i).toFun a w = y)).trans (himg a y)⟩

/-- Transport of a subgroup does not depend on replacing it by an isomorphic group. -/
theorem hasTransport_iso_comp_iff {K : Type u} [Field K] [CharZero K] {G : MultipleGroup K}
    (t : QuasiSplitTwist G) {R R' : GroupScheme (Spec (CommRingCat.of K))} (e : R' ≅ R)
    (r : R ⟶ t.star.G) : HasTransport t (e.hom ≫ r) ↔ HasTransport t r := by
  have h := leviIndices_iso_comp t.enlarged none e r
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨j, (Set.ext_iff.1 h (some j)).1 hj⟩
  · rintro ⟨j, hj⟩
    exact ⟨j, (Set.ext_iff.1 h (some j)).2 hj⟩

/-- Proof of `QuaternionSupportStatement`. -/
theorem quaternionSupport : QuaternionSupportStatement := by
  intro F _ _ Dq _ _ _ b hdiv S hS e Z ζ V _ hram hV D J C P α B L hL
  have hmissing := (quaternionLevi F Dq b hdiv S.G hS S.twist e).2.1
  have hlocal := (quaternionLevi F Dq b hdiv S.G hS S.twist e).2.2
  have hsplit := globalSplitting _ hmissing B L
  have hterm : ∀ (i : L.Supported) (a : α) (x : P.params.Lift), L.term i.val a x = 0 := by
    intro i a x
    obtain ⟨hdim, hiso⟩ := hL i
    obtain ⟨v₁, v₂, hne, h₁, h₂⟩ := hram
    obtain ⟨j, hjdiv, hjW⟩ :
        ∃ j : V, IsDivisionAt F Dq j.val ∧ (L.tuple i.val).W j = ⊤ := by
      by_contra hcon
      push Not at hcon
      apply hne
      exact congrArg Subtype.val (eq_of_splittingDiagonal_surjective (hsplit.1 i).2 hdim
        (hcon ⟨v₁, hV v₁ h₁⟩ h₁) (hcon ⟨v₂, hV v₂ h₂⟩ h₂))
    have := hiso j hjW
    refine PlacedTuple.Restrictions.of_missing (L.rows i.val) x (fun hcorr => ?_)
      (L.distributions i.val a)
    obtain ⟨eL, -⟩ := (L.rows i.val).localization ((L.tuple i.val).label x) j
    let φ := algebraBaseMap F (AtPlace F j.val)
    let R' := (CommGroupScheme.baseChange φ).obj
      (splitTorus.commGroupScheme (Spec (CommRingCat.of F)) (ULift.{0} (Fin 2)))
    let e' : R'.toGrp ≅ _ :=
      (GroupScheme.baseChange φ).mapIso (asIso ((L.tuple i.val).levi j).sub) ≪≫ eL
    exact hlocal j.val hjdiv R' (e'.hom ≫ _)
      ((hasTransport_iso_comp_iff _ e' _).2 (hcorr j))
  refine ⟨hterm, fun a x f => ?_⟩
  rw [hsplit.2.1 a x f]
  refine Finset.sum_eq_zero fun i _ => ?_
  by_cases hw : L.chain.weight i = 0
  · rw [hw, zero_mul]
  · rw [hterm ⟨i, hw⟩ a x, LinearMap.zero_apply, mul_zero]

end Langlands.Stabilization.Vanishing
