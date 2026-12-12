import Mathlib

def ProjectiveCubeFree {G : Type} [AddCommMonoid G] (A : Finset G) : Prop :=
  ¬ ∃ x y z : G, x ∈ A ∧ y ∈ A ∧ z ∈ A ∧ x + y ∈ A ∧ x + z ∈ A ∧
    y + z ∈ A ∧ x + y + z ∈ A

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (A : Finset (ZMod (2 ^ n))), ProjectiveCubeFree A →
    8 * A.card ≤ 5 * 2 ^ n
