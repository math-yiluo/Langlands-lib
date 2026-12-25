import Langlands.Stabilization.StandardModel.PureComponentForms

/-! # Extending the local factors and evaluating simultaneous tests -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Generic Endoscopy.Tempered
open Coefficient Global Global.HeckeData ParameterImage

universe u v x c g m f h s a w y k r d b e

variable {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {p : FinitePlace F} {J : Type x} {N : Simultaneous.Lifts.{x,c} J} {E : Type f}
    {D : Simultaneous.Family.{x,c,g,m,f,h,s,a,w,y,k,r,d,b,e} N E}
    {H : HeckeData F G} {σ : Symmetries F G}

namespace PurePlaces

variable (U : PurePlaces D G p)

private theorem evaluates (ht : U.Admissible H σ) (hsplit : H.Splits σ (.inr p)) :
    U.Evaluates ht hsplit := by
  intro z a
  let q := awayPart (.inr p) a
  have hf := ht.restricted z q
  refine ⟨window z ∪ hf.toFinset, Finset.subset_union_left, fun s hs => ?_⟩
  change _ * U.complementary z.src q = _
  unfold complementary
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := s) (fun j hj =>
    hs (Finset.mem_union_right _ (hf.mem_toFinset.mpr hj)))]
  apply congrArg (_ * ·)
  refine Finset.prod_congr rfl ?_
  intro j _
  have he : atPlace F G (U.loc j) q.val = atPlace F G (U.loc j) a := by
    change atPlace F G (U.loc j) ((ofPlace F G (.inr p) _ )⁻¹ * a) = _
    rw [map_mul, map_inv, atPlace_ofPlace_of_ne F G _ _ (U.away j), inv_one, one_mul]
  rw [he]

private theorem insert_tuple (t : Finset ((D.S ⊕ D.A) ⊕ D.W))
    (x : ∀ j, PlaceGroupPoints F G (U.loc j)) :
    ∃ a : Away (G := G) (p := p),
      (∀ j ∈ t, atPlace F G (U.loc j) a.val = x j) ∧
      ∀ j ∉ t, atPlace F G (U.loc j) a.val = 1 := by
  let T := t.image U.loc
  let l := fun j => ofPlace F G (U.loc j) (x j)
  let y := fun i : ↥T => atPlace F G i.val (Function.extend U.loc l (fun _ => 1) i.val)
  let a := finiteSetInsertion F G T y
  have ha : a ∈ awayKernel F G {Sum.inr p} := by
    intro i hi
    obtain rfl := Finset.mem_singleton.mp hi
    apply atPlace_finiteSetInsertion_of_not_mem
    rintro h
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h
    exact U.away j hj
  refine ⟨⟨a, ha⟩, ?_, ?_⟩
  · intro j hj
    change atPlace F G (U.loc j) (finiteSetInsertion F G T y) = _
    rw [atPlace_finiteSetInsertion_of_mem F G T y (Finset.mem_image_of_mem _ hj)]
    simp only [y, U.inj.extend_apply, l, atPlace_ofPlace_same]
  · intro j hj
    apply atPlace_finiteSetInsertion_of_not_mem
    intro h
    obtain ⟨k, hk, he⟩ := Finset.mem_image.mp h
    exact hj (U.inj he ▸ hk)

private theorem simultaneous (hD : D.Inputs) (t : Finset ((D.S ⊕ D.A) ⊕ D.W))
    (x : ∀ j, PlaceGroupPoints F G (U.loc j)) :
    ∃ a : Away (G := G) (p := p), ∀ z : D.Test, window z ⊆ t →
      U.complementary z.src a = ∏ j ∈ t, U.factor z.src j (x j) := by
  obtain ⟨a, ha, hb⟩ := U.insert_tuple t x
  refine ⟨a, fun z hz => ?_⟩
  have hs : Function.mulSupport (fun j => U.factor z.src j (atPlace F G (U.loc j) a.val)) ⊆
      (t : Set _) := by
    intro j h
    by_contra hj
    apply h
    change U.factor z.src j (atPlace F G (U.loc j) a.val) = 1
    rw [hb j hj]
    have hn : j ∉ window z := fun hmem => hj (hz hmem)
    rcases j with (j | j) | j
    · simp [window] at hn
    · simp [window] at hn
    · simp [window] at hn
      obtain ⟨K, _, _, _, hK⟩ := hD.basic j
      simp [factor, z.offSource j hn, hK, K.one_mem]
  unfold complementary
  rw [finprod_eq_prod_of_mulSupport_subset _ hs]
  exact Finset.prod_congr rfl fun j hj => congrArg (U.factor z.src j) (ha j hj)

private theorem complementary_extension
    (hr : RestrictedProductFormsStatement.{max s a w,0,0,max x f h s a w y k r d b e})
    (hD : D.Inputs) (ht : U.Admissible H σ)
    (l : ∀ j, (PlaceGroupPoints F G (U.loc j) → ℂ) →ₗ[ℂ] ℂ)
    (hl : ∀ j, l (.inr j) ((D.away j).space.eval (D.basic j) ∘ U.other j) = 1) :
    ∃ A : H.awayTests σ (.inr p) →ₗ[ℂ] ℂ, ∀ z : D.Test,
      A ⟨_, ht.rest_mem z⟩ = ∏ j ∈ window z, l j (U.factor z.src j) := by
  have ho : ∀ (z : D.Test) j, j ∉ window z → l j (U.factor z.src j) = 1 := by
    rintro z ((j | j) | j) hj
    · simp [window] at hj
    · simp [window] at hj
    · simp [window] at hj
      simpa only [factor, z.offSource j hj] using hl j
  obtain ⟨A, hA⟩ := hr window (fun z : D.Test => U.complementary z.src)
    (fun z => U.factor z.src) (U.simultaneous hD) l ho
  exact ⟨A.comp (H.awayTests σ (.inr p)).subtype, hA⟩

variable {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
    {ψ : ParameterImage L P} {index : J → ψ.Components} {U}
    (R : U.LocalForms ψ index)

omit [IsAffine G.X.left] in
private theorem LocalForms.units (hD : D.Inputs) (x : ψ.Components) (j : D.W) :
    let b := (D.away j).space.eval (D.basic j) ∘ U.other j
    (R.rest x (.inr j)).op b = 1 ∧ (R.rest x (.inr j)).endo b = 1 := by
  by_cases hx : x ∈ Set.range index
  · obtain ⟨i, rfl⟩ := hx
    exact ⟨((R.remaining i j).1 (D.basic j)).trans (hD.unitOp j i),
      ((R.remaining i j).2 _ _ (hD.fundamental j i)).trans (hD.unitStable j i)⟩
  · exact R.omitted x hx j

private theorem LocalForms.pure (ht : U.Admissible H σ) (hsplit : H.Splits σ (.inr p))
    (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{u,v,0})
    (X : ComponentForms ψ H σ p) (hf : X.Factorizes hs ha) (hP : R.Products ht X) :
    D.PureTerms (X.terms hs ha) index (U.test ht hsplit) := by
  intro z i
  refine ⟨z, rfl, ?_, ?_⟩
  · unfold test
    rw [(hf _ _ _).1, (hP.1 _ _).1, (hP.2 _ z).1, window,
      Finset.prod_disjSum, Finset.prod_disjSum]
    rw [(R.distinguished i).1 z.src.f]
    have ha' : ∀ j, (R.rest (index i) (.inl (.inl j))).op (U.factor z.src (.inl (.inl j))) =
        ((D.aux j).pair i).op (z.src.p j) := fun j => (R.auxiliary i j).1 _
    have hb' : ∀ j, (R.rest (index i) (.inl (.inr j))).op (U.factor z.src (.inl (.inr j))) =
        ((D.arch j).block i (z.src.t j)).matrix.trace := fun j => (R.infinite i j).1 _
    have hc' : ∀ j, (R.rest (index i) (.inr j)).op (U.factor z.src (.inr j)) =
        ((D.away j).pair i).op (z.src.away j) := fun j => (R.remaining i j).1 _
    simp only [ha', hb', hc', Simultaneous.Family.atInfinity, mul_assoc]
  · unfold test
    rw [(hf _ _ _).2, (hP.1 _ _).2, (hP.2 _ z).2, window,
      Finset.prod_disjSum, Finset.prod_disjSum]
    have hm := z.matchAt i
    rw [(R.distinguished i).2 _ _ hm.distinguished]
    have ha' : ∀ j, (R.rest (index i) (.inl (.inl j))).endo (U.factor z.src (.inl (.inl j))) =
        ((D.aux j).pair i).stable ((z.tgt i).q j) := fun j => (R.auxiliary i j).2 _ _ (hm.aux j)
    have hb' : ∀ j, (R.rest (index i) (.inl (.inr j))).endo (U.factor z.src (.inl (.inr j))) =
        ((D.arch j).pair i).stable ((z.tgt i).h j) := fun j => (R.infinite i j).2 _ _ (hm.arch j)
    have hc' : ∀ j, (R.rest (index i) (.inr j)).endo (U.factor z.src (.inr j)) =
        ((D.away j).pair i).stable ((z.tgt i).away j) := fun j => (R.remaining i j).2 _ _ (hm.away j)
    simp only [ha', hb', hc', mul_assoc]

end PurePlaces

theorem pureComponentForms : PureComponentFormsStatement.{u,v,x,c,g,m,f,h,s,a,w,y,k,r,d,b,e} := by
  intro hr hc hi hd hs ha W _ L P _ ψ hf B A F _ _ roots G _ H σ p hsplit J N E D hD U ht index R
  refine ⟨U.evaluates ht hsplit, ?_⟩
  choose O hO using fun x => U.complementary_extension hr hD ht
    (fun j => (R.rest x j).op) (fun j => (R.units hD x j).1)
  choose T hT using fun x => U.complementary_extension hr hD ht
    (fun j => (R.rest x j).endo) (fun j => (R.units hD x j).2)
  let X : ComponentForms ψ H σ p :=
    ⟨hf, B, A, roots, hsplit,
      fun x => (R.main x).op.comp (H.localTests σ (.inr p)).subtype, O,
      fun x => (R.main x).endo.comp (H.localTests σ (.inr p)).subtype, T⟩
  have hX := (hc hi hd hs ha ψ).2 X
  have hP : R.Products ht X := ⟨fun _ _ => ⟨rfl, rfl⟩, fun x z => ⟨hO x z, hT x z⟩⟩
  exact ⟨X, rfl, rfl, HEq.rfl, hX, hP, R.pure ht hsplit hs ha X hX.1 hP⟩

end Langlands.Stabilization.StandardModel
