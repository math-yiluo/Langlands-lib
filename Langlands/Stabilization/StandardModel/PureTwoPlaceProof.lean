import Langlands.Stabilization.StandardModel.PureTwoPlace

/-! # Separating a selected place in simultaneous products -/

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
    (m : (D.S ⊕ D.A) ⊕ D.W)

private abbrev JointGroup := ↥(awayKernel F G {Sum.inr p, U.loc m})

private def omitFactor (z : D.Test) (i : (D.S ⊕ D.A) ⊕ D.W) :
    PlaceGroupPoints F G (U.loc i) → ℂ :=
  if i = m then 1 else U.factor z.src i

private def jointProduct (z : D.Test) (b : U.JointGroup m) : ℂ :=
  ∏ᶠ i, U.omitFactor m z i (atPlace F G (U.loc i) b.val)

private theorem insert_away (t : Finset ((D.S ⊕ D.A) ⊕ D.W))
    (x : ∀ j, PlaceGroupPoints F G (U.loc j)) :
    ∃ a : U.JointGroup m,
      (∀ j ∈ t.erase m, atPlace F G (U.loc j) a.val = x j) ∧
      ∀ j ∉ t, atPlace F G (U.loc j) a.val = 1 := by
  let T := (t.erase m).image U.loc
  let l := fun j => ofPlace F G (U.loc j) (x j)
  let y := fun i : ↥T => atPlace F G i.val (Function.extend U.loc l (fun _ => 1) i.val)
  let a := finiteSetInsertion F G T y
  have ha : a ∈ awayKernel F G {Sum.inr p, U.loc m} := by
    intro i hi
    apply atPlace_finiteSetInsertion_of_not_mem
    rintro h
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
    rcases Finset.mem_insert.mp hi with he | he
    · exact U.away j he
    · exact (Finset.mem_erase.mp hj).1 (U.inj (Finset.mem_singleton.mp he))
  refine ⟨⟨a, ha⟩, ?_, ?_⟩
  · intro j hj
    change atPlace F G (U.loc j) (finiteSetInsertion F G T y) = _
    rw [atPlace_finiteSetInsertion_of_mem F G T y (Finset.mem_image_of_mem _ hj)]
    simp only [y, U.inj.extend_apply, l, atPlace_ofPlace_same]
  · intro j hj
    apply atPlace_finiteSetInsertion_of_not_mem
    intro h
    obtain ⟨k, hk, he⟩ := Finset.mem_image.mp h
    exact hj (U.inj he ▸ (Finset.mem_erase.mp hk).2)

private theorem simultaneous_away (hD : D.Inputs) (t : Finset ((D.S ⊕ D.A) ⊕ D.W))
    (x : ∀ j, PlaceGroupPoints F G (U.loc j)) :
    ∃ b : U.JointGroup m, ∀ z : D.Test, window z ⊆ t →
      U.jointProduct m z b = ∏ j ∈ t, U.omitFactor m z j (x j) := by
  obtain ⟨b, ha, hb⟩ := U.insert_away m t x
  refine ⟨b, fun z hz => ?_⟩
  have hs : Function.mulSupport (fun j => U.omitFactor m z j (atPlace F G (U.loc j) b.val)) ⊆
      (t : Set _) := by
    intro j h
    by_contra hj
    apply h
    change U.omitFactor m z j (atPlace F G (U.loc j) b.val) = 1
    rw [hb j hj]
    by_cases he : j = m
    · simp [omitFactor, he]
    rw [omitFactor, ite_eq_right he]
    have hn : j ∉ window z := fun hmem => hj (hz hmem)
    rcases j with (j | j) | j
    · simp [window] at hn
    · simp [window] at hn
    · simp [window] at hn
      obtain ⟨K, _, _, _, hK⟩ := hD.basic j
      simp [factor, z.offSource j hn, hK, K.one_mem]
  unfold jointProduct
  rw [finprod_eq_prod_of_mulSupport_subset _ hs]
  refine Finset.prod_congr rfl fun j hj => ?_
  by_cases he : j = m
  · simp [omitFactor, he]
  · exact congrArg (U.omitFactor m z j) (ha j (Finset.mem_erase.mpr ⟨he, hj⟩))

private theorem joint_extension
    (hr : RestrictedProductFormsStatement.{max s a w,0,0,max x f h s a w y k r d b e})
    (hD : D.Inputs) (l : ∀ j, (PlaceGroupPoints F G (U.loc j) → ℂ) →ₗ[ℂ] ℂ)
    (hl : ∀ j, l (.inr j) ((D.away j).space.eval (D.basic j) ∘ U.other j) = 1) :
    ∃ C : (U.JointGroup m → ℂ) →ₗ[ℂ] ℂ, ∀ z : D.Test,
      C (U.jointProduct m z) = ∏ j ∈ (window z).erase m, l j (U.factor z.src j) := by
  let L : ∀ i, (PlaceGroupPoints F G (U.loc i) → ℂ) →ₗ[ℂ] ℂ := fun i =>
    if i = m then LinearMap.proj (φ := fun _ : PlaceGroupPoints F G (U.loc i) => ℂ) 1 else l i
  have hm : ∀ z : D.Test, L m (U.omitFactor m z m) = 1 := by
    intro z
    simp only [L, omitFactor, ite_true]
    rfl
  have ho : ∀ (z : D.Test) j, j ∉ window z → L j (U.omitFactor m z j) = 1 := by
    intro z j hj
    by_cases he : j = m
    · subst j
      exact hm z
    simp only [L, omitFactor, ite_eq_right he]
    rcases j with (j | j) | j
    · simp [window] at hj
    · simp [window] at hj
    · simp [window] at hj
      simpa only [factor, z.offSource j hj] using hl j
  obtain ⟨C, hC⟩ := hr window (U.jointProduct m) (U.omitFactor m) (U.simultaneous_away m hD) L ho
  refine ⟨C, fun z => ?_⟩
  rw [hC, ← Finset.prod_erase (window z) (f := fun i => L i (U.omitFactor m z i)) (hm z)]
  refine Finset.prod_congr rfl fun i hi => ?_
  simp only [L, omitFactor, ite_eq_right (Finset.mem_erase.mp hi).1]

private theorem isolate (ht : U.Admissible H σ) (z : D.Test)
    (b : U.JointGroup m) (y : PlaceGroupPoints F G (U.loc m)) :
    U.complementary z.src (awayPart (.inr p) (ofPlace F G (U.loc m) y * b.val)) =
      U.factor z.src m y * U.jointProduct m z b := by
  let a := awayPart (.inr p) (ofPlace F G (U.loc m) y * b.val)
  let f := fun i => U.factor z.src i (atPlace F G (U.loc i) a.val)
  let g := fun i => U.omitFactor m z i (atPlace F G (U.loc i) b.val)
  have ha (i) : atPlace F G (U.loc i) a.val =
      atPlace F G (U.loc i) (ofPlace F G (U.loc m) y) * atPlace F G (U.loc i) b.val := by
    change atPlace F G (U.loc i) ((ofPlace F G (.inr p) _)⁻¹ * _) = _
    rw [map_mul, map_inv, atPlace_ofPlace_of_ne F G _ _ (U.away i), inv_one, one_mul, map_mul]
  have hm : f m = U.factor z.src m y := by
    have hb : atPlace F G (U.loc m) b.val = 1 := b.property (U.loc m) (by simp)
    simp only [f, ha, atPlace_ofPlace_same, hb, mul_one]
  have hg : g m = 1 := by simp [g, omitFactor]
  have he (i) (hi : i ≠ m) : f i = g i := by
    simp only [f, g, ha, atPlace_ofPlace_of_ne F G _ _ (U.inj.ne hi), one_mul,
      omitFactor, ite_eq_right hi]
  have hf : Function.HasFiniteMulSupport f := ht.restricted z a
  let t := insert m hf.toFinset
  have hmem : m ∈ t := Finset.mem_insert_self _ _
  have hs : Function.mulSupport f ⊆ (t : Set _) := by
    intro i hi
    exact Finset.mem_insert_of_mem (hf.mem_toFinset.mpr hi)
  have hs' : Function.mulSupport g ⊆ (t : Set _) := by
    intro i hi
    by_cases him : i = m
    · exact him.symm ▸ hmem
    · exact hs (show f i ≠ 1 by rw [he i him]; exact hi)
  change (∏ᶠ i, f i) = _ * ∏ᶠ i, g i
  rw [finprod_eq_prod_of_mulSupport_subset _ hs, finprod_eq_prod_of_mulSupport_subset _ hs',
    ← Finset.mul_prod_erase t f hmem, hm, ← Finset.prod_erase t hg]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun i hi => he i (Finset.mem_erase.mp hi).1)

private theorem restore (ht : U.Admissible H σ) (z : D.Test) (hm : m ∈ window z)
    (a : (PlaceGroupPoints F G (.inr p) → ℂ) →ₗ[ℂ] ℂ)
    (l : ∀ j, (PlaceGroupPoints F G (U.loc j) → ℂ) →ₗ[ℂ] ℂ)
    (C : (U.JointGroup m → ℂ) →ₗ[ℂ] ℂ)
    (hC : C (U.jointProduct m z) = ∏ j ∈ (window z).erase m, l j (U.factor z.src j)) :
    (TwoPlaceForms.mk (G := G) (p := p) (q := U.loc m) a (l m) C).awayAux H σ
      ⟨_, ht.rest_mem z⟩ = ∏ j ∈ window z, l j (U.factor z.src j) := by
  have h (b : U.JointGroup m) :
      (fun y => U.complementary z.src (awayPart (.inr p) (ofPlace F G (U.loc m) y * b.val))) =
      U.jointProduct m z b • U.factor z.src m := by
    funext y
    rw [U.isolate m ht z b y, mul_comm, Pi.smul_apply, smul_eq_mul]
  have hh : (fun b : U.JointGroup m => l m (fun y => U.complementary z.src
        (awayPart (.inr p) (ofPlace F G (U.loc m) y * b.val)))) =
      l m (U.factor z.src m) • U.jointProduct m z := by
    funext b
    rw [h b, map_smul, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  change C (fun b : U.JointGroup m => l m (fun y => U.complementary z.src
        (awayPart (.inr p) (ofPlace F G (U.loc m) y * b.val)))) = _
  rw [hh, map_smul, hC, smul_eq_mul]
  exact Finset.mul_prod_erase _ (fun j => l j (U.factor z.src j)) hm

variable {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
    {ψ : ParameterImage L P} {index : J → ψ.Components} {U}
    (R : U.LocalForms ψ index)

omit [IsAffine G.X.left] in
private theorem LocalForms.basic_values (hD : D.Inputs) (x : ψ.Components) (j : D.W) :
    let b := (D.away j).space.eval (D.basic j) ∘ U.other j
    (R.rest x (.inr j)).op b = 1 ∧ (R.rest x (.inr j)).endo b = 1 := by
  by_cases hx : x ∈ Set.range index
  · obtain ⟨i, rfl⟩ := hx
    exact ⟨((R.remaining i j).1 (D.basic j)).trans (hD.unitOp j i),
      ((R.remaining i j).2 _ _ (hD.fundamental j i)).trans (hD.unitStable j i)⟩
  · exact R.omitted x hx j

private theorem LocalForms.compare_tests (ht : U.Admissible H σ) (hsplit : H.Splits σ (.inr p))
    (hs : FinitePlaceProductStatement) (ha : AdjointSignStatement.{u,v,0})
    (X Y : ComponentForms ψ H σ p) (hf : X.Factorizes hs ha) (hg : Y.Factorizes hs ha)
    (hx : R.Products ht X) (hy : R.Products ht Y)
    (hp : D.PureTerms (Y.terms hs ha) index (U.test ht hsplit)) :
    D.PureTerms (X.terms hs ha) index (U.test ht hsplit) := by
  intro z i
  obtain ⟨z', hsrc, hop, he⟩ := hp z i
  let a : H.localTests σ (.inr p) := ⟨_, ht.here_mem z.src.f⟩
  let b : H.awayTests σ (.inr p) := ⟨_, ht.rest_mem z⟩
  have h₁ : X.opHere (index i) a = Y.opHere (index i) a :=
    (hx.1 _ _).1.trans (hy.1 _ _).1.symm
  have h₂ : X.endoHere (index i) a = Y.endoHere (index i) a :=
    (hx.1 _ _).2.trans (hy.1 _ _).2.symm
  have h₃ : X.opAway (index i) b = Y.opAway (index i) b :=
    (hx.2 _ z).1.trans (hy.2 _ z).1.symm
  have h₄ : X.endoAway (index i) b = Y.endoAway (index i) b :=
    (hx.2 _ z).2.trans (hy.2 _ z).2.symm
  refine ⟨z', hsrc, ?_, ?_⟩
  · exact (hf (index i) a b).1.trans ((congrArg₂ (· * ·) h₁ h₃).trans
      ((hg (index i) a b).1.symm.trans hop))
  · exact (hf (index i) a b).2.trans ((congrArg₂ (· * ·) h₂ h₄).trans
      ((hg (index i) a b).2.symm.trans he))

end PurePlaces

theorem pureTwoPlace : PureTwoPlaceStatement.{u,v,x,c,g,m,f,h,s,a,w,y,k,r,d,b,e} := by
  intro hp hr hc hi hd hs ha W _ L P _ ψ hf B A F _ _ roots G _ H σ p hsplit J N E D hD U ht index R j
  obtain ⟨hev, Y, _, _, _, hY, hy, hty⟩ :=
    hp hr hc hi hd hs ha ψ hf B A roots hsplit D hD U ht index R
  let m : (D.S ⊕ D.A) ⊕ D.W := .inl (.inr j)
  have hm : ∀ z : D.Test, m ∈ PurePlaces.window z := by intro z; simp [m, PurePlaces.window]
  choose O hO using fun x => U.joint_extension m hr hD
    (fun i => (R.rest x i).op) (fun i => (R.basic_values hD x i).1)
  choose T hT using fun x => U.joint_extension m hr hD
    (fun i => (R.rest x i).endo) (fun i => (R.basic_values hD x i).2)
  let C : ψ.Components → U.Joint j := fun x => ⟨O x, T x⟩
  let X : ComponentForms ψ H σ p :=
    ⟨hf, B, A, roots, hsplit,
      fun x => (R.operatorForms j C x).atAux H σ, fun x => (R.operatorForms j C x).awayAux H σ,
      fun x => (R.endoscopicForms j C x).atAux H σ, fun x => (R.endoscopicForms j C x).awayAux H σ⟩
  have hX := (hc hi hd hs ha ψ).2 X
  have hx : R.Products ht X := by
    refine ⟨fun _ _ => ⟨rfl, rfl⟩, fun x z => ⟨?_, ?_⟩⟩
    · exact U.restore m ht z (hm z) (R.main x).op (fun i => (R.rest x i).op) (O x) (hO x z)
    · exact U.restore m ht z (hm z) (R.main x).endo (fun i => (R.rest x i).endo) (T x) (hT x z)
  exact ⟨hev, X, C, rfl, rfl, HEq.rfl, hX, fun _ => ⟨rfl, rfl, rfl, rfl⟩, hx,
    R.compare_tests ht hsplit hs ha X Y hX.1 hY.1 hx hy hty⟩

end Langlands.Stabilization.StandardModel
