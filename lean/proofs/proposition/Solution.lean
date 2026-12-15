import Target

private def Wu.orbit (p : ℕ) : List ℕ :=
  (List.range p).map fun k => (4 * 1024 ^ k) % (p - 1)

-- Multiplying by 1024 advances the exponent index by ten.
private theorem Wu.orbitClosed :
    ∀ (p : Fin 68) (r : Fin 67), 2 ≤ p.val → r.val ∈ Wu.orbit p.val →
      (1024 * r.val) % (p.val - 1) ∈ Wu.orbit p.val := by
  decide +kernel

private theorem Wu.residueCheck :
    ∀ (p : Fin 68) (r : Fin 67), p.val.Prime → r.val ∈ Wu.orbit p.val →
      ((2 ^ (r.val + 2) + 3) % p.val = 0 ↔ p.val = 67) := by
  decide +kernel

private theorem Wu.innerResidue {p : ℕ} (hp : 2 ≤ p) (hp' : p ≤ 67) (n : ℕ) :
    2 ^ (10 * n + 2) % (p - 1) ∈ Wu.orbit p := by
  induction n with
  | zero =>
      exact List.mem_map.mpr ⟨0, List.mem_range.mpr (by omega), by simp⟩
  | succ n ih =>
      have hr : 2 ^ (10 * n + 2) % (p - 1) < 67 :=
        (Nat.mod_lt _ (by omega)).trans_le (by omega)
      have h := Wu.orbitClosed ⟨p, by omega⟩ ⟨_, hr⟩ hp ih
      rw [show 10 * (n + 1) + 2 = 10 + (10 * n + 2) by omega, pow_add]
      change (1024 * 2 ^ (10 * n + 2)) % (p - 1) ∈ Wu.orbit p
      simpa only [Nat.mul_mod_mod] using h

private theorem Wu.reduceExponent {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (e : ℕ) :
    (2 ^ (e + 2) + 3) ≡ (2 ^ (e % (p - 1) + 2) + 3) [MOD p] := by
  have hc : Nat.Coprime 2 p := by
    apply Nat.Coprime.symm
    rw [hp.coprime_iff_not_dvd]
    intro hd
    exact hp2 (Nat.le_antisymm (Nat.le_of_dvd (by decide) hd) hp.two_le)
  have hf := Nat.ModEq.pow_card_sub_one_eq_one hp hc
  have hsplit : e + 2 = (p - 1) * (e / (p - 1)) + (e % (p - 1) + 2) := by
    have h := Nat.mod_add_div e (p - 1)
    omega
  calc
    (2 ^ (e + 2) + 3) = (2 ^ (p - 1)) ^ (e / (p - 1)) * 2 ^ (e % (p - 1) + 2) + 3 := by
      conv_lhs => rw [hsplit, pow_add, pow_mul]
    _ ≡ (1 ^ (e / (p - 1))) * 2 ^ (e % (p - 1) + 2) + 3 [MOD p] :=
      ((hf.pow (e / (p - 1))).mul (Nat.ModEq.refl _)).add (Nat.ModEq.refl _)
    _ = (2 ^ (e % (p - 1) + 2) + 3) := by simp

private theorem Wu.smallPrime {p : ℕ} (hp : p.Prime) (hp' : p ≤ 67) (n : ℕ) :
    p ∣ (2 ^ (2 ^ (10 * n + 2) + 2) + 3) ↔ p = 67 := by
  by_cases htwo : p = 2
  · subst p
    have hd : 2 ∣ (2 : ℕ) ^ (2 ^ (10 * n + 2) + 2) := dvd_pow_self 2 (Nat.succ_ne_zero _)
    omega
  · have hr : 2 ^ (10 * n + 2) % (p - 1) < 67 :=
      (Nat.mod_lt _ (by have := hp.two_le; omega)).trans_le (by omega)
    have h := Wu.residueCheck ⟨p, by omega⟩ ⟨_, hr⟩ hp (Wu.innerResidue hp.two_le hp' n)
    rw [Nat.dvd_iff_mod_eq_zero, Wu.reduceExponent hp htwo]
    exact h

theorem wishpool_solution : wishpool_target_prop := by
  intro n
  let N := (2 : ℕ) ^ (2 ^ (10 * n + 2) + 2) + 3
  change N.minFac = 67
  have hN : N ≠ 1 := Nat.ne_of_gt (calc
    1 < 3 := by decide
    _ ≤ N := Nat.le_add_left 3 _)
  have hp : N.minFac.Prime := Nat.minFac_prime hN
  have h67 : 67 ∣ N := (Wu.smallPrime (by decide : Nat.Prime 67) (by decide) n).2 rfl
  have hn67 : N.minFac ≤ 67 := Nat.minFac_le_of_dvd (by decide) h67
  exact (Wu.smallPrime hp hn67 n).1 (Nat.minFac_dvd N)
