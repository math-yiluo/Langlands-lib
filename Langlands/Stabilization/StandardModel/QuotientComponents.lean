import Langlands.Stabilization.StandardModel.ConnectedTransversal
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Algebra.OpenSubgroup

/-! Components and restriction to algebraic preimages under central quotients. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.QuotientComponents

open Endoscopy.Parameter Coefficient MvPolynomial

variable {n m : ℕ} {G : Subgroup (ComplexGL n)} {H U : Subgroup (ComplexGL m)}
  {q : G →* H}

theorem image (ha : Algebraic G) (hb : Algebraic H) (hq : CentralQuotient q) :
    (Subgroup.connectedComponentOfOne G).map q = Subgroup.connectedComponentOfOne H := by
  let K := Subgroup.connectedComponentOfOne G
  have : K.FiniteIndex := Subgroup.finiteIndex_iff_finite_quotient.mpr (FiniteComponents.finite ha)
  have ho := K.isOpen_of_isClosed_of_finiteIndex isClosed_connectedComponent
  have hi : IsOpen ((K.map q) : Set H) := FiniteComponentLift.open_map ha hb hq _ ho
  have hc : IsClopen ((K.map q) : Set H) := ⟨(K.map q).isClosed_of_isOpen hi,hi⟩
  refine le_antisymm ?_ (hc.connectedComponent_subset (K.map q).one_mem)
  rintro _ ⟨x,hx,rfl⟩
  have h := (FiniteComponentLift.continuous hq).mapsTo_connectedComponent 1 hx
  rwa [map_one] at h

def preimage (q : G →* H) (U : Subgroup (ComplexGL m)) : Subgroup (ComplexGL n) :=
  (U.comap (H.subtype.comp q)).map G.subtype

theorem le : preimage q U ≤ G := by
  rintro _ ⟨x,_,rfl⟩
  exact x.property

theorem mem (x : G) : x.val ∈ preimage q U ↔ (q x).val ∈ U := by
  constructor
  · rintro ⟨y,hy,he⟩
    have e : y = x := Subtype.ext he
    exact e ▸ (show (q y).val ∈ U from hy)
  exact fun h => ⟨x,h,rfl⟩

theorem algebraic (ha : Algebraic G) (hq : CentralQuotient q) (hu : Algebraic U) :
    Algebraic (preimage q U) := by
  apply LaurentImage.algebraic_of_equations
  intro x hx
  have hg : x ∈ G := by
    apply ha
    intro p hp
    have he := hx (rename (Prod.mk true) p) (fun y hy => by
      rw [eval_rename]
      exact hp _ (le hy))
    rw [eval_rename] at he
    exact he
  apply (mem (q := q) (U := U) ⟨x,hg⟩).mpr
  apply hu
  intro p hp
  choose r hr using hq.2.2
  let f (ij : Fin m × Fin m) := r ij.1 ij.2
  have he (y : G) : eval (matrixCoords y.val) (bind₁ f p) =
      eval (TangentExp.vec (q y).val.val) p := by
    change aeval (matrixCoords y.val) _ = aeval _ _
    rw [aeval_bind₁]
    have h : (fun i => aeval (matrixCoords y.val) (f i)) = TangentExp.vec (q y).val.val :=
      funext fun i => hr i.1 i.2 y
    rw [h]
  refine (he ⟨x,hg⟩).symm.trans ?_
  apply hx
  rintro _ ⟨y,hy,rfl⟩
  exact (he y).trans (hp (q y).val hy)

def restrict (q : G →* H) (U : Subgroup (ComplexGL m)) : preimage q U →* U :=
  let f := q.comp (Subgroup.inclusion le)
  (H.subtype.comp f).codRestrict U fun x => (mem (Subgroup.inclusion le x)).mp x.property

theorem quotient (hq : CentralQuotient q) (hu : U ≤ H) : CentralQuotient (restrict q U) := by
  refine ⟨?_,?_,?_⟩
  · intro u
    obtain ⟨x,hx⟩ := hq.1 ⟨u.val,hu u.property⟩
    have h : x.val ∈ preimage q U := (mem x).mpr (by rw [hx]; exact u.property)
    have e := congrArg (fun y : H => y.val) hx
    exact ⟨⟨_,h⟩,Subtype.ext e⟩
  · intro x hx
    let i : preimage q U →* G := Subgroup.inclusion le
    have e := congrArg (fun u : U => u.val) (MonoidHom.mem_ker.mp hx)
    have h : i x ∈ q.ker := MonoidHom.mem_ker.mpr (Subtype.ext e)
    apply Subgroup.mem_center_iff.mpr
    intro y
    apply Subgroup.inclusion_injective (le : preimage q U ≤ G)
    rw [map_mul,map_mul]
    exact Subgroup.mem_center_iff.mp (hq.2.1 h) (i y)
  · intro i j
    obtain ⟨p,hp⟩ := hq.2.2 i j
    exact ⟨p,fun x => hp (Subgroup.inclusion le x)⟩

end Langlands.Stabilization.StandardModel.QuotientComponents
