import Mathlib

def wishpool_target_prop : Prop :=
  ∀ n : ℕ, Nat.minFac ((2 : ℕ) ^ (2 ^ (10 * n + 2) + 2) + 3) = 67
