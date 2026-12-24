import Langlands.Stabilization.Vanishing.DivisionLevi
import Langlands.GroupScheme.FiniteAlgebraDivisionSplitTorusCentral
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof
import Langlands.GroupScheme.RelativeLevi.SplitCentralizerComparison
import Langlands.GroupScheme.Dynamic.ImproperParabolic
import Langlands.GroupScheme.Reductive.ToPseudoReductive
import Langlands.GroupScheme.CorepresentedComultiplication

/-! # Proof that the units of a division algebra have no Levi for a commutative subgroup -/

noncomputable section

open CategoryTheory CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry Opposite
open Langlands.GroupScheme Langlands.Global Langlands.Stabilization.Geometric
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.Stabilization.Vanishing

universe u

section Field

variable {K : Type u} [Field K]

/-- Every rational parabolic subgroup of a group isomorphic to `GL₁(D)`, for a division
algebra `D`, has all points: its defining cocharacter is central. -/
theorem range_eq_top_of_isParabolic_units {D : Type u} [Ring D] [Algebra K D] [Nontrivial D]
    {d : ℕ} (b : Module.Basis (Fin d) K D) (hdiv : ∀ x : D, x ≠ 0 → IsUnit x)
    {G P : GroupScheme (Spec (CommRingCat.of K))} (hG : IsConnectedReductive G)
    (e : G ≅ FiniteAlgebraUnits.groupScheme b) (p : P ⟶ G) (hp : IsParabolicSubgroup p) :
    SubgroupFunctor.range p = ⊤ := by
  obtain ⟨χ, hχ⟩ :=
    ParabolicDynamicProof.exists_dynamicPresentation_of_isParabolicSubgroup hG p hp
  have hc : IsCentral (χ ≫ e.hom) :=
    FiniteAlgebraUnits.isCentral_of_isSplitTorus b hdiv
      (T := Gm (Spec (CommRingCat.of K))) (χ ≫ e.hom) isSplitTorus_gm
  have hc' : IsCentral χ := by
    have h := hc.comp_iso e.symm
    simpa only [Iso.symm_hom, Category.assoc, Iso.hom_inv_id, Category.comp_id] using h
  rw [hχ]
  exact Dynamic.parabolic_eq_top_of_centralizer χ (Dynamic.centralizer_eq_top_of_isCentral χ hc')

/-- If a closed subgroup of a connected reductive group has all points, then every rational
Levi subgroup of it has all points: the unipotent radical has trivial points. -/
theorem levi_points_surjective {G P N : GroupScheme (Spec (CommRingCat.of K))}
    (hG : IsConnectedReductive G) (p : P ⟶ G) (hp : IsClosedSubgroup p)
    (htop : SubgroupFunctor.range p = ⊤) (l : N ⟶ P) (hl : IsRationalLeviSubgroup l)
    {T : Over (Spec (CommRingCat.of K))} (z : T ⟶ G.X) :
    ∃ w : T ⟶ N.X, w ≫ (l ≫ p).hom.hom = z := by
  obtain ⟨U, r, hr, hiso⟩ := hl.exists_unipotentRadical
  have hr' := hr.1
  have hmemtop : ∀ {T : Over (Spec (CommRingCat.of K))} (g : T ⟶ G.X),
      ∃ q : T ⟶ P.X, q ≫ p.hom.hom = g := by
    intro T g
    have hg : g ∈ (SubgroupFunctor.range p).carrier T := by
      rw [htop]
      exact Subgroup.mem_top g
    exact SubgroupFunctor.mem_range.1 hg
  have hbot : SubgroupFunctor.range (r ≫ p) = ⊥ := by
    refine hG.hasTrivialUnipotentRadical U (r ≫ p) (hr'.isClosedSubgroup.comp hp) hr'.smooth
      hr'.connectedSpace hr'.isUnipotent ?_
    intro T g x _ hx
    obtain ⟨u, rfl⟩ := SubgroupFunctor.mem_range.1 hx
    obtain ⟨q, rfl⟩ := hmemtop g
    have hn := hr'.isNormal T q (u ≫ r.hom.hom) (Subgroup.mem_top _)
      (SubgroupFunctor.mem_range.2 ⟨u, rfl⟩)
    obtain ⟨u', hu'⟩ := SubgroupFunctor.mem_range.1 hn
    refine SubgroupFunctor.mem_range.2 ⟨u', ?_⟩
    rw [Grp.comp_hom_hom, ← Category.assoc, hu', MonObj.mul_comp, MonObj.mul_comp,
      GrpObj.inv_comp, Category.assoc]
  obtain ⟨q, rfl⟩ := hmemtop z
  have := hiso
  let s := q ≫ inv (subgroupMultiplication l r)
  have hs : (s ≫ fst N.X U.X ≫ l.hom.hom) * (s ≫ snd N.X U.X ≫ r.hom.hom) = q := by
    rw [← Category.assoc, ← Category.assoc, ← comp_subgroupMultiplication, lift_comp_fst_snd]
    simp only [s, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have hu1 : (s ≫ snd N.X U.X) ≫ (r ≫ p).hom.hom = 1 := by
    have hm : (s ≫ snd N.X U.X) ≫ (r ≫ p).hom.hom ∈ (SubgroupFunctor.range (r ≫ p)).carrier T :=
      SubgroupFunctor.mem_range.2 ⟨_, rfl⟩
    rw [hbot] at hm
    exact Subgroup.mem_bot.1 hm
  have e2 : (s ≫ snd N.X U.X ≫ r.hom.hom) ≫ p.hom.hom = 1 := by
    simpa only [Grp.comp_hom_hom, Category.assoc] using hu1
  refine ⟨s ≫ fst N.X U.X, ?_⟩
  rw [← hs, MonObj.mul_comp, e2, mul_one]
  simp only [Grp.comp_hom_hom, Category.assoc]

/-- A noncommutative algebra stays noncommutative on its units after extending scalars to a
field. -/
theorem exists_units_ne_of_noncomm {D : Type u} [Ring D] [Algebra K D]
    (hdiv : ∀ x : D, x ≠ 0 → IsUnit x) (hnc : ∃ x y : D, x * y ≠ y * x)
    (L : Type u) [Field L] [Algebra K L] :
    ∃ a₁ a₂ : (L ⊗[K] D)ˣ, a₁ * a₂ ≠ a₂ * a₁ := by
  obtain ⟨x, y, hxy⟩ := hnc
  have hx : x ≠ 0 := by
    rintro rfl
    simp at hxy
  have hy : y ≠ 0 := by
    rintro rfl
    simp at hxy
  obtain ⟨ux, rfl⟩ := hdiv x hx
  obtain ⟨uy, rfl⟩ := hdiv y hy
  have hinj : Function.Injective
      (Algebra.TensorProduct.includeRight : D →ₐ[K] L ⊗[K] D) :=
    Algebra.TensorProduct.includeRight_injective (algebraMap K L).injective
  let φ : D →* L ⊗[K] D := (Algebra.TensorProduct.includeRight : D →ₐ[K] L ⊗[K] D).toMonoidHom
  refine ⟨Units.map φ ux, Units.map φ uy, fun h => hxy (hinj ?_)⟩
  have h' := congrArg Units.val h
  simpa [φ] using h'

end Field

/-- Proof of `DivisionLeviStatement`. -/
theorem divisionLevi : DivisionLeviStatement.{u} := by
  intro K _ _ D _ _ d b hdiv hnc M hM t R r htr
  obtain ⟨j, h, -, N, n, hn, himg⟩ := htr
  obtain ⟨P, p, l, hp, hl, hlp⟩ := hn
  obtain ⟨e⟩ := hM j
  have hG : IsConnectedReductive (M.component j).G := (M.component j).reductive
  have hnt : Nontrivial D := by
    obtain ⟨x, y, hxy⟩ := hnc
    exact ⟨⟨x * y, y * x, hxy⟩⟩
  have htop := range_eq_top_of_isParabolic_units b hdiv hG e p hp
  have key : ∀ z : barSpec K ⟶ (t.enlarged.component (some j)).G.X, ∃ w : barSpec K ⟶ R.X,
      (h.ψ (some j) none).toFun (𝟙 _) (w ≫ r.hom.hom) = z := by
    intro z
    obtain ⟨w, hw⟩ := levi_points_surjective hG p hp.isClosedSubgroup htop l hl z
    exact (himg (𝟙 _) z).2 ⟨w, by rw [← hlp]; exact hw⟩
  have hcomm : ∀ z₁ z₂ : barSpec K ⟶ (t.enlarged.component (some j)).G.X,
      z₁ * z₂ = z₂ * z₁ := by
    intro z₁ z₂
    obtain ⟨w₁, rfl⟩ := key z₁
    obtain ⟨w₂, rfl⟩ := key z₂
    have hw0 : w₁ * w₂ = w₂ * w₁ := by
      let _ : CommMonoid (barSpec K ⟶ R.X) := Hom.commMonoid
      exact mul_comm w₁ w₂
    have hw : (w₁ ≫ r.hom.hom) * (w₂ ≫ r.hom.hom) = (w₂ ≫ r.hom.hom) * (w₁ ≫ r.hom.hom) :=
      ((MonObj.mul_comp _ _ _).symm.trans (congrArg (· ≫ r.hom.hom) hw0)).trans
        (MonObj.mul_comp _ _ _)
    have h1 := map_mul ((h.ψ (some j) none).toFun (𝟙 (barSpec K)))
      (w₁ ≫ r.hom.hom) (w₂ ≫ r.hom.hom)
    have h2 := map_mul ((h.ψ (some j) none).toFun (𝟙 (barSpec K)))
      (w₂ ≫ r.hom.hom) (w₁ ≫ r.hom.hom)
    exact h1.symm.trans ((congrArg (⇑((h.ψ (some j) none).toFun (𝟙 (barSpec K)))) hw).trans h2)
  obtain ⟨a₁, a₂, ha⟩ := exists_units_ne_of_noncomm (K := K) hdiv hnc (AlgebraicClosure K)
  let E : (barSpec K ⟶ (M.component j).G.X) ≃*
      (AlgebraicClosure K ⊗[K] D)ˣ :=
    (isoPointsEquiv e (barSpec K)).trans
      (FiniteAlgebraUnits.affinePointsEquiv b (CommAlgCat.of K (AlgebraicClosure K)))
  apply ha
  apply E.symm.injective
  rw [map_mul, map_mul]
  exact hcomm (E.symm a₁) (E.symm a₂)

end Langlands.Stabilization.Vanishing
