import Langlands.Stabilization.StandardModel.OrbitCount

/-! # The two subgroup indices and the central kernel for an endoscopic orbit -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.StandardModel
open Endoscopy.Parameter Coefficient

namespace OrbitComponents
variable {n : ℕ} {J K Z : Subgroup (ComplexGL n)} (h : J ≤ K)

/-- The subgroup of the component group of the full centralizer contributed by `J`. -/
def project : J →* OrbitCount.Components K :=
  (OrbitCount.projection K).comp (Subgroup.inclusion h)

/-- The image of the fixed centre in these components, with its kernel retained. -/
def centre (Q : Barred J Z) : Q.proj.ker →* (project h).range :=
  (project h).rangeRestrict.comp Q.proj.ker.subtype

end OrbitComponents
open OrbitComponents

/-- Pass from subgroups containing the identity component to the finite indices
and connected quotient occurring in the endoscopic change of coefficients. -/
def OrbitComponentsStatement : Prop :=
  ∀ {n : ℕ} {J K : Subgroup (ComplexGL n)} (h : J ≤ K), neutral K ≤ J →
    neutral J = neutral K ∧
    Nat.card (project h).range = componentOrder J ∧
    (project h).range.index = (J.subgroupOf K).index ∧
    ∀ {Z : Subgroup (ComplexGL n)} (Q : Barred J Z),
      componentOrder Q.group = (centre h Q).range.index ∧
      ∃ q : neutral K →* neutral Q.group, CentralQuotient q ∧
        Nat.card q.ker = Nat.card (centre h Q).ker

end Langlands.Stabilization.StandardModel
