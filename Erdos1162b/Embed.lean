import Erdos1162b.Statement

/-! A product `G_1 × ⋯ × G_t` with `G_i ≤ S_{d_i}` embeds in `S_{d_1 + ⋯ + d_t}`, so it has at
most `f (d_1 + ⋯ + d_t)` subgroups. -/

namespace Erdos1162b

/-- Coordinatewise inclusion of a product of subgroups into the product of the ambient groups. -/
def piSubtypeHom {t : ℕ} (d : Fin t → ℕ) (G : (i : Fin t) → Subgroup (Equiv.Perm (Fin (d i)))) :
    ((i : Fin t) → G i) →* ((i : Fin t) → Equiv.Perm (Fin (d i))) where
  toFun x i := (x i : Equiv.Perm (Fin (d i)))
  map_one' := rfl
  map_mul' _ _ := rfl

theorem piSubtypeHom_injective {t : ℕ} (d : Fin t → ℕ)
    (G : (i : Fin t) → Subgroup (Equiv.Perm (Fin (d i)))) :
    Function.Injective (piSubtypeHom d G) := by
  intro x y hxy
  funext i
  exact Subtype.ext (congrFun hxy i)

/-- The embedding of a product of subgroups `G_i ≤ S_{d_i}` into `S_{d_1 + ⋯ + d_t}`. -/
def piEmbedPerm {t : ℕ} (d : Fin t → ℕ) (G : (i : Fin t) → Subgroup (Equiv.Perm (Fin (d i)))) :
    ((i : Fin t) → G i) →* Equiv.Perm (Fin (∑ i, d i)) :=
  (finSigmaFinEquiv.permCongrHom.toMonoidHom.comp
    (Equiv.Perm.sigmaCongrRightHom fun i => Fin (d i))).comp (piSubtypeHom d G)

theorem piEmbedPerm_injective {t : ℕ} (d : Fin t → ℕ)
    (G : (i : Fin t) → Subgroup (Equiv.Perm (Fin (d i)))) :
    Function.Injective (piEmbedPerm d G) :=
  (finSigmaFinEquiv.permCongrHom.injective.comp
    Equiv.Perm.sigmaCongrRightHom_injective).comp (piSubtypeHom_injective d G)

theorem card_subgroup_pi_le_f {t : ℕ} (d : Fin t → ℕ)
    (G : (i : Fin t) → Subgroup (Equiv.Perm (Fin (d i)))) :
    Nat.card (Subgroup ((i : Fin t) → G i)) ≤ f (∑ i, d i) := by
  unfold f
  exact Nat.card_le_card_of_injective _ (Subgroup.map_injective (piEmbedPerm_injective d G))

end Erdos1162b
