import Langlands.Stabilization.StandardModel.MatrixTorusScheme
import Langlands.Stabilization.StandardModel.MatrixTorusConjugacy
import Langlands.GroupScheme.Absolute.MaximalTorusPointsConjugacy
import Langlands.GroupScheme.Torus.SplitReductiveProof
import Langlands.AlgebraicGeometry.SmoothReducedProof

/-! # Conjugacy of maximal tori in Zariski-closed matrix groups -/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Parameter

set_option autoImplicit false

namespace MatrixClosure

variable {n : ℕ}

/-- Morphisms of group schemes agree when they agree after a morphism that is a monomorphism
over the base. -/
theorem hom_ext_of_comp {S : Scheme} {G H K : GroupScheme S} {a b : G ⟶ H} (m : H ⟶ K)
    [Mono m.hom.hom] (h : a ≫ m = b ≫ m) : a = b := by
  have h' : a.hom.hom = b.hom.hom := (cancel_mono m.hom.hom).1 (by
    rw [← Grp.comp_hom_hom, h, Grp.comp_hom_hom])
  ext1
  ext1
  rw [h']

/-- The `ℂ`-points of the closure group scheme of `Γ`, as matrices: the Zariski closure. -/
theorem mem_pointsSubgroup_incl_iff (Γ : Subgroup (ComplexGL n)) (g : ComplexGL n) :
    g ∈ pointsSubgroup (incl Γ) ↔ g ∈ closure Γ := by
  rw [mem_pointsSubgroup]
  constructor
  · rintro ⟨y, rfl⟩
    exact (mem_range_incl_iff Γ _).1 ⟨y, rfl⟩
  · intro hg
    obtain ⟨x, rfl⟩ := (ratMat_bijective n).2 g
    have hx := (mem_range_incl_iff Γ x).2 hg
    rw [SubgroupFunctor.mem_range] at hx
    obtain ⟨y, hy⟩ := hx
    exact ⟨y, by rw [hy]⟩

/-- The Zariski closure of a matrix torus is a matrix torus. -/
theorem isMatrixTorus_closure {S : Subgroup (ComplexGL n)} (hS : IsMatrixTorus S) :
    IsMatrixTorus (closure S) := by
  have h := isMatrixTorus_pointsSubgroup (IsSplitTorus.isTorus (isSplitTorus_scheme hS)) (incl S)
  have he : pointsSubgroup (incl S) = closure S := by
    ext g
    exact mem_pointsSubgroup_incl_iff S g
  rwa [he] at h

/-- A maximal matrix torus of a Zariski-closed subgroup is Zariski closed. -/
theorem closure_eq_of_isMaximalMatrixTorus {G S : Subgroup (ComplexGL n)} (hG : Algebraic G)
    (hS : IsMaximalMatrixTorus G S) : closure S = S :=
  hS.2.2 _ (isMatrixTorus_closure hS.1) (le_closure S)
    (by rw [← closure_eq_of_algebraic hG]; exact closure_mono hS.2.1)

theorem range_incl_mono {Γ Γ' : Subgroup (ComplexGL n)} (h : Γ ≤ Γ') :
    SubgroupFunctor.range (incl Γ) ≤ SubgroupFunctor.range (incl Γ') := by
  refine SubgroupFunctor.range_le_of_algClosed_points (isClosedSubgroup_incl Γ') ?_
  intro x hx
  rw [mem_range_incl_iff] at hx ⊢
  exact closure_mono h hx

/-- The matrices of the `ℂ`-points of the closure group scheme of `G`. -/
def pointMap (G : Subgroup (ComplexGL n)) : (base ⟶ (scheme G).X) →* ComplexGL n :=
  (ratMat n).comp ((yonedaGrp.map (incl G)).app (op base)).hom

theorem pointMap_apply (G : Subgroup (ComplexGL n)) (x : base ⟶ (scheme G).X) :
    pointMap G x = ratMat n (x ≫ (incl G).hom.hom) :=
  rfl

theorem pointMap_mem {G : Subgroup (ComplexGL n)} (hG : Algebraic G) (x : base ⟶ (scheme G).X) :
    pointMap G x ∈ G := by
  have h : pointMap G x ∈ closure G :=
    (mem_pointsSubgroup_incl_iff G _).1 ((mem_pointsSubgroup _).2 ⟨x, rfl⟩)
  rwa [closure_eq_of_algebraic hG] at h

theorem exists_pointMap_eq {G : Subgroup (ComplexGL n)} (hG : Algebraic G) {g : ComplexGL n}
    (hg : g ∈ G) : ∃ x : base ⟶ (scheme G).X, pointMap G x = g := by
  rw [← closure_eq_of_algebraic hG, ← mem_pointsSubgroup_incl_iff, mem_pointsSubgroup] at hg
  exact hg

/-- A maximal matrix torus `S` of a Zariski-closed subgroup `G` comes from a maximal torus of
the closure group scheme of `G` whose `ℂ`-points are the points of `S`. -/
theorem exists_isMaximalTorus {G S : Subgroup (ComplexGL n)} (hG : Algebraic G)
    (hS : IsMaximalMatrixTorus G S) :
    ∃ (T : CommGroupScheme (Spec (CommRingCat.of ℂ))) (t : T.toGrp ⟶ scheme G),
      IsMaximalTorus t ∧
        ∀ x : base ⟶ (scheme G).X, x ∈ (SubgroupFunctor.range t).carrier base ↔ pointMap G x ∈ S := by
  have hcl := closure_eq_of_isMaximalMatrixTorus hG hS
  obtain ⟨I, hI, ⟨e⟩⟩ := isSplitTorus_scheme hS.1
  have := (isClosedSubgroup_incl S).mono_overHom
  have := (isClosedSubgroup_incl G).mono_overHom
  obtain ⟨jS, hjS⟩ := SubgroupFunctor.exists_factor_of_range_le (range_incl_mono hS.2.1)
  have he : e.hom.hom.hom ≫ e.inv.hom.hom = 𝟙 _ := by
    rw [← Grp.comp_hom_hom, e.hom_inv_id]
    rfl
  have he' : e.inv.hom.hom ≫ e.hom.hom.hom = 𝟙 _ := by
    rw [← Grp.comp_hom_hom, e.inv_hom_id]
    rfl
  have : IsIso e.inv.hom.hom := ⟨⟨e.hom.hom.hom, he', he⟩⟩
  let T := splitTorus.commGroupScheme (Spec (CommRingCat.of ℂ)) I
  let t : T.toGrp ⟶ scheme G := e.inv ≫ jS
  have ht : t ≫ incl G = e.inv ≫ incl S := by
    simp only [t, Category.assoc, hjS]
  have : Mono (t ≫ incl G).hom.hom := by
    rw [ht, Grp.comp_hom_hom]
    infer_instance
  have : Mono (t.hom.hom ≫ (incl G).hom.hom) := by
    rw [← Grp.comp_hom_hom]
    infer_instance
  have : Mono t.hom.hom := mono_of_mono t.hom.hom (incl G).hom.hom
  have hT : IsTorus T.toGrp := IsSplitTorus.isTorus (isSplitTorus_splitTorus I)
  have : IsAffineHom T.toGrp.X.hom := isAffineHom_splitTorus _ _
  have hjS' : jS.hom.hom ≫ (incl G).hom.hom = (incl S).hom.hom := by
    rw [← Grp.comp_hom_hom, hjS]
  refine ⟨T, t, ⟨hT, hT.isClosedSubgroup_of_mono t, ?_⟩, fun x => ?_⟩
  · intro T' i' f hT' hi' hf
    have := hi'.mono_overHom
    have : Mono (i' ≫ incl G).hom.hom := by
      rw [Grp.comp_hom_hom]
      infer_instance
    have key : e.hom ≫ f ≫ i' ≫ incl G = incl S := by
      rw [← Category.assoc f, hf, ht, Iso.hom_inv_id_assoc]
    have hU : IsMatrixTorus (pointsSubgroup (i' ≫ incl G)) :=
      isMatrixTorus_pointsSubgroup hT' (i' ≫ incl G)
    have hSU : S ≤ pointsSubgroup (i' ≫ incl G) := by
      intro s hs
      have hs' := le_closure S hs
      rw [← mem_pointsSubgroup_incl_iff, mem_pointsSubgroup] at hs'
      obtain ⟨y, rfl⟩ := hs'
      rw [mem_pointsSubgroup]
      refine ⟨y ≫ e.hom.hom.hom ≫ f.hom.hom, ?_⟩
      rw [← key]
      simp only [Grp.comp_hom_hom, Category.assoc]
    have hUG : pointsSubgroup (i' ≫ incl G) ≤ G := by
      intro g hg
      rw [mem_pointsSubgroup] at hg
      obtain ⟨y, rfl⟩ := hg
      have h1 : ratMat n (y ≫ (i' ≫ incl G).hom.hom) = pointMap G (y ≫ i'.hom.hom) := by
        simp only [pointMap_apply, Grp.comp_hom_hom, Category.assoc]
      rw [h1]
      exact pointMap_mem hG _
    have hUS : pointsSubgroup (i' ≫ incl G) = S := hS.2.2 _ hU hSU hUG
    have := IsTorus.smooth hT'
    have : IsReduced T'.toGrp.X.left :=
      Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field
        ℂ T'.toGrp.X.left T'.toGrp.X.hom
    have hrange : SubgroupFunctor.range (i' ≫ incl G) ≤ SubgroupFunctor.range (incl S) := by
      refine SubgroupFunctor.range_le_of_algClosed_points (isClosedSubgroup_incl S) ?_
      intro x hx
      rw [mem_range_incl_iff, hcl, ← hUS, mem_pointsSubgroup]
      rw [SubgroupFunctor.mem_range] at hx
      obtain ⟨y, hy⟩ := hx
      exact ⟨y, by rw [hy]⟩
    obtain ⟨h', hh'⟩ := SubgroupFunctor.exists_factor_of_range_le hrange
    refine ⟨⟨h' ≫ e.hom, ?_, ?_⟩⟩
    · apply hom_ext_of_comp (t ≫ incl G)
      calc (f ≫ h' ≫ e.hom) ≫ t ≫ incl G = f ≫ h' ≫ e.hom ≫ e.inv ≫ incl S := by
            rw [ht]
            simp only [Category.assoc]
        _ = f ≫ (h' ≫ incl S) := by rw [Iso.hom_inv_id_assoc]
        _ = (f ≫ i') ≫ incl G := by rw [hh', Category.assoc]
        _ = 𝟙 _ ≫ t ≫ incl G := by rw [hf, Category.id_comp]
    · apply hom_ext_of_comp (i' ≫ incl G)
      calc ((h' ≫ e.hom) ≫ f) ≫ i' ≫ incl G = h' ≫ e.hom ≫ (f ≫ i') ≫ incl G := by
            simp only [Category.assoc]
        _ = h' ≫ incl S := by rw [hf, ht, Iso.hom_inv_id_assoc]
        _ = i' ≫ incl G := hh'
        _ = 𝟙 _ ≫ i' ≫ incl G := by rw [Category.id_comp]
  · rw [SubgroupFunctor.mem_range, pointMap_apply, ← hcl, ← mem_range_incl_iff,
      SubgroupFunctor.mem_range]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y ≫ e.inv.hom.hom, by simp only [t, Grp.comp_hom_hom, Category.assoc, hjS']⟩
    · rintro ⟨y, hy⟩
      refine ⟨y ≫ e.hom.hom.hom, (cancel_mono (incl G).hom.hom).1 ?_⟩
      simp only [t, Grp.comp_hom_hom, Category.assoc, hjS', reassoc_of% he]
      exact hy

end MatrixClosure

open MatrixClosure in
/-- **Conjugacy of maximal matrix tori.** Two maximal tori of a Zariski-closed subgroup `G` of
`GL_n(ℂ)` are conjugate by an element of `G`. -/
theorem matrixMaximalTorusConjugacy : MatrixMaximalTorusConjugacyStatement := by
  intro n G hG _ S S' hS hS'
  obtain ⟨T, t, ht, hpt⟩ := exists_isMaximalTorus hG hS
  obtain ⟨T', t', ht', hpt'⟩ := exists_isMaximalTorus hG hS'
  obtain ⟨-, g, -, hg⟩ := maximalTorusPointsConjugacy ℂ (scheme G) T' T t' t ht' ht
  have hgG := pointMap_mem hG g
  refine ⟨pointMap G g, hgG, fun s => ?_⟩
  by_cases hs : s ∈ G
  · obtain ⟨x, rfl⟩ := exists_pointMap_eq hG hs
    rw [← map_inv, ← map_mul, ← map_mul, ← hpt, ← hpt']
    exact hg x
  · refine iff_of_false (fun h => hs (hS.2.1 h)) fun h => hs ?_
    have h' := hS'.2.1 h
    have e : s = (pointMap G g)⁻¹ * (pointMap G g * s * (pointMap G g)⁻¹) * pointMap G g := by
      group
    rw [e]
    exact G.mul_mem (G.mul_mem (G.inv_mem hgG) h') hgG

end Langlands.Stabilization.StandardModel
