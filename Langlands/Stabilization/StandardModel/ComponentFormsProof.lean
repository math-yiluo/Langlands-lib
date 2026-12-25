import Langlands.Stabilization.StandardModel.ComponentForms

/-! # Product formulas and the generic component data -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global

namespace Langlands.Stabilization.StandardModel

open Endoscopy.Generic Endoscopy.Tempered Endoscopy.Tempered.WeakGlobalization
open Global Global.HeckeData ParameterImage

universe u v i

variable {W : Type u} [Group W] {L : MatrixLGroup W} {P : Type v} [Group P]
    {ψ : ParameterImage L P} {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {D : HeckeData F G} {σ : Symmetries F G} {p : FinitePlace F}

theorem ParameterImage.Determinants.finiteAbelian {I : Type i} [Fintype I] {B : Signs I}
    (d : Determinants B ψ) (hc : ComponentSignsStatement.{u,v,i}) : ψ.FiniteAbelian := by
  obtain ⟨e, _⟩ := (hc ψ d).1
  refine ⟨Finite.of_injective e e.injective, fun x y => e.injective ?_⟩
  rw [map_mul, map_mul, mul_comm]

namespace ComponentForms

variable (X : ComponentForms ψ D σ p) (hs : FinitePlaceProductStatement)
    (ha : AdjointSignStatement.{u,v,0})

theorem factorizes : X.Factorizes hs ha := by
  intro x f g
  exact ⟨((hs D σ p X.split).2 (X.opHere x) (X.opAway x)).exists.choose_spec f g,
    ((hs D σ p X.split).2 (X.endoHere x) (X.endoAway x)).exists.choose_spec f g⟩

theorem mem_ell (x : ψ.Components) : x ∈ (X.terms hs ha).ell ↔ x ∈ ψ.ellipticSet X.barred := by
  let : Finite ψ.Components := X.components.finite
  let : Fintype ψ.Components := Fintype.ofFinite _
  exact Set.mem_toFinset

theorem sign_proj (g : ψ.centralizer) :
    (((X.terms hs ha).sign (ψ.proj g) : ℤ) : ℂ) = X.roots.value g :=
  (ha X.roots).1.exists.choose_spec g

theorem generic (hi : ParameterImageStatement.{u,v,i}) (h : ψ.Generic) :
    (X.terms hs ha).Generic := by
  refine ⟨(hi ψ).2.2.2.1 h, ?_⟩
  apply (ha X.roots).1.unique (ha X.roots).1.exists.choose_spec
  intro g
  rw [((ha X.roots).2.2 h).2 g]
  exact Int.cast_one

theorem intertwining (x : ψ.Components) (hv : X.opHere x = X.endoHere (ψ.s * x))
    (hw : X.opAway x = X.endoAway (ψ.s * x)) : X.op hs x = X.endo hs (ψ.s * x) := by
  apply ((hs D σ p X.split).2 (X.opHere x) (X.opAway x)).unique
  · exact ((hs D σ p X.split).2 (X.opHere x) (X.opAway x)).exists.choose_spec
  · rw [hv, hw]
    exact ((hs D σ p X.split).2 (X.endoHere _) (X.endoAway _)).exists.choose_spec

end ComponentForms

theorem componentForms : ComponentFormsStatement.{u,v,i} := by
  intro hi hc hs ha W _ L P _ ψ
  refine ⟨fun d => d.finiteAbelian hc, ?_⟩
  intro F _ _ G _ D σ p X
  exact ⟨X.factorizes hs ha, X.mem_ell hs ha, X.sign_proj hs ha, X.generic hs ha hi,
    X.intertwining hs⟩

end Langlands.Stabilization.StandardModel
