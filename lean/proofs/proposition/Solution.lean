import Target
import KneserBridge

theorem wishpool_solution : wishpool_target_prop := by
  intro n A hA
  letI : NeZero ((2 : ℕ) ^ n) := ⟨pow_ne_zero _ (by decide)⟩
  have hcop : Nat.Coprime 3 (2 ^ n) := (by decide : Nat.Coprime 3 2).pow_right n
  apply LongWagner.cyclic_five_eighths (2 ^ n) hcop A
  intro x y z hxyz
  exact hA ⟨x, y, z, hxyz⟩
