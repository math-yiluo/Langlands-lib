import Langlands.Stabilization.StandardModel.EllipticTorus

/-! The elliptic transversal and the recursive constants for connected groups. -/
noncomputable section
open scoped Classical
namespace Langlands.Stabilization.StandardModel.ConnectedTransversal

open Endoscopy.Parameter Coefficient SigmaUnionReduction SigmaRecursion
  SigmaMatrixReduction EllipticIndependence

variable {n : ℕ} {G : Subgroup (ComplexGL n)}

def orbit (G : Subgroup (ComplexGL n)) (x : ComplexGL n) : Set (ComplexGL n) :=
  {y | ∃ a ∈ neutral G, a*x*a⁻¹ = y}

theorem self (G : Subgroup (ComplexGL n)) (x : ComplexGL n) : x ∈ orbit G x :=
  ⟨1,(neutral G).one_mem,by simp⟩

theorem same {x y : ComplexGL n} (h : y ∈ orbit G x) : orbit G y = orbit G x := by
  obtain ⟨a,ha,rfl⟩ := h
  ext z
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact ⟨b*a,(neutral G).mul_mem hb ha,by group⟩
  · rintro ⟨b,hb,rfl⟩
    exact ⟨b*a⁻¹,(neutral G).mul_mem hb ((neutral G).inv_mem ha),by group⟩

theorem transversal {S E : Set (ComplexGL n)} (hf : E.Finite)
    (he : ∀ x ∈ E, x ∈ S ∧ Elliptic G x)
    (h : ∀ x ∈ S, Elliptic G x → ∃ y ∈ E, y ∈ orbit G x) :
    ∃ R, EllReps G S R := by
  let J := orbit G '' E
  have : Finite J := (hf.image (orbit G)).to_subtype
  choose r hr using fun j : J => j.property
  have hR := Set.finite_range r
  refine ⟨hR.toFinset,?_,?_⟩
  · intro x hx
    obtain ⟨j,rfl⟩ := hR.mem_toFinset.mp hx
    exact he _ (hr j).1
  intro x hx hE
  obtain ⟨y,hy,hxy⟩ := h x hx hE
  let j : J := ⟨orbit G x,y,hy,same hxy⟩
  have hj : orbit G (r j) = orbit G x := (hr j).2
  refine ⟨r j,⟨hR.mem_toFinset.mpr ⟨j,rfl⟩,?_⟩,?_⟩
  · exact (show r j ∈ orbit G x from hj ▸ self G (r j))
  rintro z ⟨hz,hz'⟩
  obtain ⟨i,rfl⟩ := hR.mem_toFinset.mp hz
  exact congrArg r (Subtype.ext ((hr i).2.symm.trans (same hz')))

theorem connected : ConnectedReps := by
  intro n G hG
  obtain ⟨P⟩ := MaximalTorus.exists_based G
  apply transversal (EllipticTorus.finite hG.1.1 hG.2.1 P)
  · exact fun _ h => ⟨neutral_le_self _ (P.le h.1),h.2⟩
  intro x hx he
  obtain ⟨k,hk,hp⟩ := EllipticLift.finite_order_of_weyl EllipticTorus.weyl
    hG.1.1 hG.2.1 ⟨x,hx⟩ he.2
  have hk' : k ≠ 0 := by exact_mod_cast hk
  obtain ⟨a,ha,ht⟩ := TorsionContainment.into hG.1 hG.2.1 P hx (Nat.pos_of_ne_zero hk') hp
  have h : Carries G G a := by
    intro y
    refine ⟨fun hy => G.mul_mem (G.mul_mem ha hy) (G.inv_mem ha),fun hy => ?_⟩
    simpa [mul_assoc] using G.mul_mem (G.mul_mem (G.inv_mem ha) hy) ha
  have hel : Elliptic G (a*x*a⁻¹) :=
    (EllipticLift.elliptic EllipticTorus.weyl hG hG (quotient h) ⟨x,hx⟩).mp he
  exact ⟨_,⟨ht,hel⟩,a,by rwa [hG.2.1],rfl⟩

def constants : Sigma := value (system connected)

theorem support : SigmaSupport constants := supported _

theorem reduce (t : TorusComparisonStatement) (r : CentralQuotientRealizations)
    (hd : SigmaConnected.Disconnected constants) : SigmaStatement :=
  TorusTransport.reduce connected t r hd

end Langlands.Stabilization.StandardModel.ConnectedTransversal
