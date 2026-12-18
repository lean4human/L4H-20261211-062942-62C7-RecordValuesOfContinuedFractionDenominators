import Target
import Mathlib

/-!
McEachen's conjecture on the record values of OEIS A372763

Proof overview:
1. Reuse the Möbius-fold and Wronskian identities from Bouras's theorem: for n = i + 3,
   1 / tail = N i / (6 * n - 5) and 2 * (n - 1) * N i = 2 * (6 * n - 5) * R (n - 1) + n!.
2. From this, a n ∣ 6 * n - 5 (hence a n ≤ 6 * n - 5), a n = 1 or a n is prime, and
   whenever 6 * n - 5 is prime we have a n = 6 * n - 5.
3. Reverse direction: any prime r > 7 with r % 6 = 1 has r = 6 * n - 5 with n ≥ 3, so
   a n = r and every earlier a j ≤ 6 * j - 5 < r.
4. Forward direction: any strict record r = a n satisfies r ≥ a 3 = 13 > 7 and is prime.
   If r % 6 ≠ 1, then r % 6 = 5, so 6 * n - 5 = r * c with c % 6 = 5, hence 5 * r ≤ 6 * n - 5.
   It therefore suffices to find a prime p with p % 6 = 1 and r < p < 5 * r, since then
   j = (p + 5) / 6 satisfies 3 ≤ j < n and a j = p > r.
5. For 13 ≤ r < 5865199, an explicit 9-prime chain covers (r, 5 * r). For r ≥ 3000000,
   an elementary Chebyshev E30 bound on psi combined with the mod-3 character sum psiChi
   proves theta1 (2 * r) - theta1 r > 0, giving a prime p ≡ 1 (mod 6) in (r, 2 * r].
-/

-- Part 1: Continued-fraction sequence and Bouras identities

def aSeq (n : ℕ) : ℕ :=
  ((1 : ℚ) /
    (List.range (n - 2)).foldr
      (fun (i : ℕ) (t : ℚ) => ((i : ℚ) + 2) - ((i : ℚ) + 3) / t)
      ((n : ℚ) + 5)).den

def Rp : ℕ → ℤ × ℤ
  | 0 => (0, 1)
  | j + 1 => ((Rp j).2, ((j : ℤ) + 3) * ((Rp j).2 - (Rp j).1))

def R : ℕ → ℤ
  | 0 => 0
  | j + 1 => (Rp j).1

theorem R_one : R 1 = 0 := rfl
theorem R_two : R 2 = 1 := rfl
theorem R_rec (j : ℕ) : R (j + 3) = ((j : ℤ) + 3) * (R (j + 2) - R (j + 1)) := rfl

theorem wronskian (i : ℕ) :
    2 * (((i : ℤ) + 1) * R (i + 2) - ((i : ℤ) + 2) * R (i + 1)) = ((i + 2).factorial : ℤ) := by
  induction i with
  | zero => simp [R_one, R_two, Nat.factorial]
  | succ i ih =>
    have hf : (i + 3).factorial = (i + 3) * (i + 2).factorial := Nat.factorial_succ (i + 2)
    rw [show i + 1 + 2 = i + 3 by ring, show i + 1 + 1 = i + 2 by ring, R_rec, hf]
    push_cast
    linear_combination ((i : ℤ) + 3) * ih

def cfStep : ℕ → ℚ → ℚ := fun (k : ℕ) (t : ℚ) => ((k : ℚ) + 2) - ((k : ℚ) + 3) / t

theorem fold_formula (i : ℕ) : ∀ s : ℚ, (i : ℚ) + 1 ≤ s →
    (List.range (i + 1)).foldr cfStep s =
      (((i : ℚ) + 2) * s - ((i : ℚ) + 3) * ((i : ℚ) + 1)) /
        ((R (i + 2) : ℚ) * s - ((i : ℚ) + 3) * (R (i + 1) : ℚ)) := by
  induction i with
  | zero =>
    intro s hs
    have hs0 : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
    simp [List.range, List.range.loop, cfStep, R_one, R_two]
    field_simp
  | succ i ih =>
    intro s hs
    push_cast at hs
    have hpos : (0 : ℚ) < s := by
      have : (0 : ℚ) ≤ (i : ℚ) := Nat.cast_nonneg i
      linarith
    have hs0 : s ≠ 0 := hpos.ne'
    rw [List.range_succ, List.foldr_append]
    simp only [List.foldr_cons, List.foldr_nil]
    have hs'v : cfStep (i + 1) s = ((i : ℚ) + 3) - ((i : ℚ) + 4) / s := by
      simp only [cfStep]; push_cast; ring
    have hge : (i : ℚ) + 1 ≤ cfStep (i + 1) s := by
      rw [hs'v]
      have : ((i : ℚ) + 4) / s ≤ 2 := by
        rw [div_le_iff₀ hpos]; linarith
      linarith
    rw [ih _ hge, hs'v]
    have hn : ((i : ℚ) + 2) * (((i : ℚ) + 3) - ((i : ℚ) + 4) / s) - ((i : ℚ) + 3) * ((i : ℚ) + 1)
        = (((i : ℚ) + 3) * s - ((i : ℚ) + 4) * ((i : ℚ) + 2)) / s := by
      field_simp; ring
    have hd : (R (i + 2) : ℚ) * (((i : ℚ) + 3) - ((i : ℚ) + 4) / s) - ((i : ℚ) + 3) * (R (i + 1) : ℚ)
        = ((((i : ℚ) + 3) * ((R (i + 2) : ℚ) - R (i + 1))) * s - ((i : ℚ) + 4) * R (i + 2)) / s := by
      field_simp; ring
    rw [hn, hd, div_div_div_cancel_right₀ hs0]
    rw [show i + 1 + 2 = i + 3 by ring, show i + 1 + 1 = i + 2 by ring, R_rec]
    push_cast
    ring_nf

def N (i : ℕ) : ℤ := R (i + 2) * ((i : ℤ) + 8) - ((i : ℤ) + 3) * R (i + 1)

theorem inv_tail (i : ℕ) :
    (1 : ℚ) / (List.range (i + 3 - 2)).foldr
        (fun (k : ℕ) (t : ℚ) => ((k : ℚ) + 2) - ((k : ℚ) + 3) / t) (((i + 3 : ℕ) : ℚ) + 5)
      = (N i : ℚ) / ((6 * i + 13 : ℕ) : ℚ) := by
  have h := fold_formula i (((i + 3 : ℕ) : ℚ) + 5) (by push_cast; linarith)
  rw [show i + 3 - 2 = i + 1 by omega]
  change (1 : ℚ) / (List.range (i + 1)).foldr cfStep (((i + 3 : ℕ) : ℚ) + 5) = _
  rw [h, one_div_div]
  unfold N
  push_cast
  congr 1 <;> ring

theorem key (i : ℕ) :
    2 * ((i : ℤ) + 2) * N i = 2 * ((6 * i + 13 : ℕ) : ℤ) * R (i + 2) + ((i + 3).factorial : ℤ) := by
  have hw := wronskian i
  have hf : (i + 3).factorial = (i + 3) * (i + 2).factorial := Nat.factorial_succ (i + 2)
  rw [hf]
  unfold N
  push_cast
  linear_combination ((i : ℤ) + 3) * hw

theorem den_facts (M : ℤ) (m : ℕ) (hm : 0 < m) :
    ∃ c : ℕ, m = ((M : ℚ) / (m : ℚ)).den * c ∧
      M.natAbs = ((M : ℚ) / (m : ℚ)).num.natAbs * c := by
  set q : ℚ := (M : ℚ) / (m : ℚ) with hqdef
  have hq : (q.num : ℚ) / q.den = q := Rat.num_div_den q
  have hden : (q.den : ℚ) ≠ 0 := by positivity
  have hm' : (m : ℚ) ≠ 0 := by positivity
  have h1 : q.num * (m : ℤ) = M * (q.den : ℤ) := by
    have h0 : (q.num : ℚ) / q.den = (M : ℚ) / m := hq
    rw [div_eq_div_iff hden hm'] at h0
    exact_mod_cast h0
  have hcop : Nat.Coprime q.num.natAbs q.den := q.reduced
  have h2 : q.den ∣ q.num.natAbs * m := by
    have := congrArg Int.natAbs h1
    rw [Int.natAbs_mul, Int.natAbs_mul] at this
    simp only [Int.natAbs_natCast] at this
    exact ⟨M.natAbs, by rw [this]; ring⟩
  have h3 : q.den ∣ m := (Nat.Coprime.symm hcop).dvd_of_dvd_mul_left h2
  obtain ⟨c, hc⟩ := h3
  refine ⟨c, hc, ?_⟩
  have hdpos : (q.den : ℤ) ≠ 0 := by positivity
  rw [hc] at h1
  push_cast at h1
  have h4 : q.num * (c : ℤ) = M := by
    apply mul_right_cancel₀ hdpos
    linear_combination h1
  rw [← h4, Int.natAbs_mul]
  simp

theorem aSeq_dvd (n : ℕ) (hn : 3 ≤ n) : aSeq n ∣ 6 * n - 5 := by
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 3 := ⟨n - 3, by omega⟩
  unfold aSeq
  rw [inv_tail i, show 6 * (i + 3) - 5 = 6 * i + 13 by omega]
  obtain ⟨c, hc, _⟩ := den_facts (N i) (6 * i + 13) (by omega)
  exact ⟨c, hc⟩

theorem aSeq_le (n : ℕ) (hn : 3 ≤ n) : aSeq n ≤ 6 * n - 5 :=
  Nat.le_of_dvd (by omega) (aSeq_dvd n hn)

theorem aSeq_eq_of_prime (n : ℕ) (hn : 3 ≤ n) (hp : Nat.Prime (6 * n - 5)) :
    aSeq n = 6 * n - 5 := by
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 3 := ⟨n - 3, by omega⟩
  have hm_eq : 6 * (i + 3) - 5 = 6 * i + 13 := by omega
  rw [hm_eq] at hp ⊢
  unfold aSeq
  rw [inv_tail i]
  obtain ⟨c, hc, hN⟩ := den_facts (N i) (6 * i + 13) (by omega)
  have hcdvd : c ∣ 6 * i + 13 := ⟨_, by rw [hc, mul_comm]⟩
  rcases hp.eq_one_or_self_of_dvd c hcdvd with h1 | hself
  · rw [h1, mul_one] at hc; exact hc.symm
  · exfalso
    rw [hself] at hN
    have hmN : (6 * i + 13) ∣ (N i).natAbs := ⟨_, by rw [hN, mul_comm]⟩
    have hmNZ : ((6 * i + 13 : ℕ) : ℤ) ∣ N i := Int.natCast_dvd.mpr hmN
    have hfactZ : ((6 * i + 13 : ℕ) : ℤ) ∣ ((i + 3).factorial : ℤ) := by
      have hk := key i
      have hsub : ((i + 3).factorial : ℤ) =
          2 * ((i : ℤ) + 2) * N i - 2 * ((6 * i + 13 : ℕ) : ℤ) * R (i + 2) := by linarith
      rw [hsub]
      exact dvd_sub (dvd_mul_of_dvd_right hmNZ _)
        (Dvd.dvd.mul_right (dvd_mul_left _ _) _)
    have hfact : (6 * i + 13) ∣ (i + 3).factorial := Int.natCast_dvd_natCast.mp hfactZ
    have hle : 6 * i + 13 ≤ i + 3 := (hp.dvd_factorial).mp hfact
    omega

theorem pow_dvd_fact (p : ℕ) (hp : 0 < p) : ∀ k, p ^ k ∣ (k * p).factorial
  | 0 => by simp
  | k + 1 => by
    have ih := pow_dvd_fact p hp k
    rw [pow_succ, show (k + 1) * p = k * p + p by ring]
    exact (mul_dvd_mul ih (Nat.dvd_factorial hp le_rfl)).trans
      (Nat.factorial_mul_factorial_dvd_factorial_add _ _)

theorem six_le_five_pow (j : ℕ) : 6 * (j + 3) ≤ 5 ^ (j + 2) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    rw [show j + 1 + 2 = (j + 2) + 1 by ring, pow_succ]
    omega

theorem kp_le (i p k : ℕ) (hi : 21 ≤ i) (hp5 : 5 ≤ p) (hk : 1 ≤ k)
    (hpk : p ^ k ≤ 6 * i + 13) (hpn : p ≤ i + 3) : k * p ≤ i + 3 := by
  rcases (by omega : k = 1 ∨ k = 2 ∨ 3 ≤ k) with h | h | h
  · subst h; omega
  · subst h
    by_contra hc
    have hc' : i + 3 < 2 * p := Nat.lt_of_not_le hc
    nlinarith
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 3 := ⟨k - 3, by omega⟩
    have h1 : 5 ^ (j + 2) * p ≤ p ^ (j + 3) := by
      rw [pow_succ p (j + 2)]
      exact Nat.mul_le_mul_right p (Nat.pow_le_pow_left hp5 _)
    have h2 := six_le_five_pow j
    have h3 : 6 * (j + 3) * p ≤ 5 ^ (j + 2) * p := Nat.mul_le_mul_right p h2
    nlinarith

theorem large_one_or_prime (i : ℕ) (hi : 21 ≤ i) :
    (((N i : ℚ) / ((6 * i + 13 : ℕ) : ℚ)).den = 1 ∨
      Nat.Prime ((N i : ℚ) / ((6 * i + 13 : ℕ) : ℚ)).den) := by
  set m := 6 * i + 13 with hm
  set q : ℚ := (N i : ℚ) / (m : ℚ) with hq
  obtain ⟨c, hc, hN⟩ := den_facts (N i) m (by omega)
  rw [← hq] at hc hN
  have big : ∀ p, p.Prime → p ∣ q.den → i + 3 < p := by
    intro p hp hpd
    by_contra hle'
    have hle : p ≤ i + 3 := Nat.le_of_not_lt hle'
    have hpm : p ∣ m := hc ▸ Dvd.dvd.mul_right hpd c
    have hp5 : 5 ≤ p := by
      have h2 := hp.two_le
      rcases (by omega : p = 2 ∨ p = 3 ∨ p = 4 ∨ 5 ≤ p) with h | h | h | h
      · subst h; omega
      · subst h; omega
      · subst h; omega
      · exact h
    set k := m.factorization p with hkdef
    have hk1 : 1 ≤ k := hp.factorization_pos_of_dvd (by omega) hpm
    have hpkm : p ^ k ∣ m := Nat.ordProj_dvd m p
    have hpkle : p ^ k ≤ m := Nat.le_of_dvd (by omega) hpkm
    have hkp : k * p ≤ i + 3 := kp_le i p k hi hp5 hk1 hpkle hle
    have hfact : p ^ k ∣ (i + 3).factorial :=
      (pow_dvd_fact p hp.pos k).trans (Nat.factorial_dvd_factorial hkp)
    have hZ : ((p ^ k : ℕ) : ℤ) ∣ 2 * ((i : ℤ) + 2) * N i := by
      rw [key i]
      exact dvd_add (Dvd.dvd.mul_right (dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hpkm) 2) _)
        (Int.natCast_dvd_natCast.mpr hfact)
    have hcop : Nat.Coprime (p ^ k) (2 * (i + 2)) := by
      apply Nat.Coprime.pow_left
      rw [Nat.Prime.coprime_iff_not_dvd hp]
      intro h
      have h' : p ∣ m - 3 * (2 * (i + 2)) := Nat.dvd_sub hpm (dvd_mul_of_dvd_right h 3)
      rw [show m - 3 * (2 * (i + 2)) = 1 by omega] at h'
      exact hp.one_lt.ne' (Nat.dvd_one.mp h')
    have hNat : p ^ k ∣ (N i).natAbs := by
      have h0 := Int.natAbs_dvd_natAbs.mpr hZ
      rw [Int.natAbs_mul, Int.natAbs_mul] at h0
      have e1 : ((2 : ℤ)).natAbs = 2 := rfl
      have e2 : ((i : ℤ) + 2).natAbs = i + 2 := by omega
      rw [e1, e2, Int.natAbs_natCast] at h0
      exact hcop.dvd_of_dvd_mul_left h0
    rw [hN] at hNat
    have hcop2 : Nat.Coprime (p ^ k) q.num.natAbs := by
      apply Nat.Coprime.pow_left
      exact Nat.Coprime.coprime_dvd_left hpd q.reduced.symm
    have hpc : p ^ k ∣ c := hcop2.dvd_of_dvd_mul_left hNat
    have hsucc : p ^ (k + 1) ∣ m := by
      rw [hc, pow_succ, mul_comm (p ^ k) p]
      exact mul_dvd_mul hpd hpc
    exact Nat.pow_succ_factorization_not_dvd (by omega) hp hsucc
  by_cases h1 : q.den = 1
  · left; exact h1
  right
  by_contra hnp
  have hdpos : 0 < q.den := q.den_pos
  have hmin := Nat.minFac_prime h1
  have hsq := Nat.minFac_sq_le_self hdpos hnp
  have hbig := big _ hmin (Nat.minFac_dvd q.den)
  have hdm : q.den ≤ m := Nat.le_of_dvd (by omega) ⟨c, hc⟩
  nlinarith

theorem aux_one_or_prime (q : ℚ) (v : ℕ) (h : q.den = v) (hv : v = 1 ∨ Nat.Prime v) :
    q.den = 1 ∨ Nat.Prime q.den := h ▸ hv

theorem aSeq_one_or_prime (n : ℕ) (hn : 3 ≤ n) : aSeq n = 1 ∨ Nat.Prime (aSeq n) := by
  unfold aSeq
  by_cases hsmall : n ≤ 23
  · interval_cases n
    · exact aux_one_or_prime _ 13 (by decide +kernel) (by norm_num)
    · exact aux_one_or_prime _ 19 (by decide +kernel) (by norm_num)
    · exact aux_one_or_prime _ 5 (by decide +kernel) (by norm_num)
    · exact aux_one_or_prime _ 31 (by decide +kernel) (by norm_num)
    · exact aux_one_or_prime _ 37 (by decide +kernel) (by norm_num)
    · exact aux_one_or_prime _ 43 (by decide +kernel) (by norm_num)
    · exact aux_one_or_prime _ 7 (by decide +kernel) (by norm_num)
    · exact aux_one_or_prime _ 11 (by decide +kernel) (by norm_num)
    · exact aux_one_or_prime _ 61 (by decide +kernel) (by norm_num)
    · exact aux_one_or_prime _ 67 (by decide +kernel) (by norm_num)
    · exact aux_one_or_prime _ 73 (by decide +kernel) (by norm_num)
    · exact aux_one_or_prime _ 79 (by decide +kernel) (by norm_num)
    · exact aux_one_or_prime _ 17 (by decide +kernel) (by norm_num)
    · exact aux_one_or_prime _ 1 (by decide +kernel) (by norm_num)
    · exact aux_one_or_prime _ 97 (by decide +kernel) (by norm_num)
    · exact aux_one_or_prime _ 103 (by decide +kernel) (by norm_num)
    · exact aux_one_or_prime _ 109 (by decide +kernel) (by norm_num)
    · exact aux_one_or_prime _ 23 (by decide +kernel) (by norm_num)
    · exact aux_one_or_prime _ 11 (by decide +kernel) (by norm_num)
    · exact aux_one_or_prime _ 127 (by decide +kernel) (by norm_num)
    · exact aux_one_or_prime _ 1 (by decide +kernel) (by norm_num)
  · obtain ⟨i, rfl⟩ : ∃ i, n = i + 3 := ⟨n - 3, by omega⟩
    rw [inv_tail i]
    exact large_one_or_prime i (by omega)

-- Part 2: Elementary Chebyshev proof of a prime p ≡ 1 (mod 6) in (r, 5 * r)

def chi3 (n : ℕ) : ℝ :=
  if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

theorem chi3_mul (a b : ℕ) : chi3 (a * b) = chi3 a * chi3 b := by
  unfold chi3
  rw [Nat.mul_mod]
  have ha : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  have hb : b % 3 = 0 ∨ b % 3 = 1 ∨ b % 3 = 2 := by omega
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
    simp [ha, hb]

theorem abs_chi3_le_one (n : ℕ) : |chi3 n| ≤ 1 := by
  unfold chi3
  split_ifs <;> norm_num

theorem sum_chi3 (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, chi3 k = if m % 3 = 1 then 1 else 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), ih]
    unfold chi3
    have hm : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
    rcases hm with hm | hm | hm
    · have h1 : (m + 1) % 3 = 1 := by omega
      simp [hm, h1]
    · have h1 : (m + 1) % 3 = 2 := by omega
      simp [hm, h1]
    · have h1 : (m + 1) % 3 = 0 := by omega
      simp [hm, h1]

noncomputable def Tsum (x : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 x, Real.log (n : ℝ)
noncomputable def psi (x : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 x, ArithmeticFunction.vonMangoldt n
noncomputable def psiChi (x : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 x, chi3 n * ArithmeticFunction.vonMangoldt n
noncomputable def Achi (x : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 x, chi3 n * Real.log (n : ℝ)
noncomputable def theta1 (x : ℕ) : ℝ :=
  ∑ p ∈ (Finset.Icc 1 x).filter (fun p => Nat.Prime p ∧ p % 6 = 1), Real.log (p : ℝ)

theorem psi_zero : psi 0 = 0 := by simp [psi]

theorem psi_nonneg (x : ℕ) : 0 ≤ psi x :=
  Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)

theorem psi_mono {a b : ℕ} (h : a ≤ b) : psi a ≤ psi b := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  · intro _ _ _; exact ArithmeticFunction.vonMangoldt_nonneg

theorem abs_psiChi_sub_le (a b : ℕ) (hab : a ≤ b) :
    |psiChi b - psiChi a| ≤ psi b - psi a := by
  unfold psiChi psi
  have hsub : Finset.Icc 1 a ⊆ Finset.Icc 1 b := by
    intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
  calc |∑ x ∈ Finset.Icc 1 b \ Finset.Icc 1 a, chi3 x * ArithmeticFunction.vonMangoldt x|
      ≤ ∑ x ∈ Finset.Icc 1 b \ Finset.Icc 1 a, |chi3 x * ArithmeticFunction.vonMangoldt x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ Finset.Icc 1 b \ Finset.Icc 1 a, ArithmeticFunction.vonMangoldt x := by
        apply Finset.sum_le_sum
        intro k _
        rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        calc |chi3 k| * ArithmeticFunction.vonMangoldt k
            ≤ 1 * ArithmeticFunction.vonMangoldt k :=
              mul_le_mul_of_nonneg_right (abs_chi3_le_one k) ArithmeticFunction.vonMangoldt_nonneg
          _ = ArithmeticFunction.vonMangoldt k := one_mul _

theorem Tsum_ge (x : ℕ) (hx : 1 ≤ x) :
    (x : ℝ) * Real.log (x : ℝ) - (x : ℝ) + 1 ≤ Tsum x := by
  induction x with
  | zero => omega
  | succ n ih =>
    rcases n with _ | n
    · simp [Tsum]
    · have h1 : 1 ≤ n + 1 := by omega
      have ih' := ih h1
      have hIcc : Finset.Icc 1 (n + 2) = insert (n + 2) (Finset.Icc 1 (n + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      unfold Tsum at ih' ⊢
      rw [hIcc, Finset.sum_insert (by simp)]
      set u : ℝ := ((n + 1 : ℕ) : ℝ)
      have hu : 0 < u := by positivity
      have hu1 : 0 < u + 1 := by positivity
      have hlog : Real.log ((u + 1) / u) ≤ (u + 1) / u - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hu1 hu)
      rw [Real.log_div hu1.ne' hu.ne'] at hlog
      have hmul : u * (Real.log (u + 1) - Real.log u) ≤ 1 := by
        have := mul_le_mul_of_nonneg_left hlog hu.le
        have hr : u * ((u + 1) / u - 1) = 1 := by field_simp; ring
        linarith
      have hcast : ((n + 2 : ℕ) : ℝ) = u + 1 := by
        simp only [u]; push_cast; ring
      rw [hcast]
      linarith

theorem Tsum_le (x : ℕ) (hx : 1 ≤ x) :
    Tsum x ≤ ((x : ℝ) + 1) * Real.log ((x : ℝ) + 1) - (x : ℝ) := by
  induction x with
  | zero => omega
  | succ n ih =>
    rcases n with _ | n
    · simp only [Tsum, Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Real.log_one]
      have h2 := Real.log_two_gt_d9
      norm_num at h2 ⊢
      linarith
    · have h1 : 1 ≤ n + 1 := by omega
      have ih' := ih h1
      have hIcc : Finset.Icc 1 (n + 2) = insert (n + 2) (Finset.Icc 1 (n + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      unfold Tsum at ih' ⊢
      rw [hIcc, Finset.sum_insert (by simp)]
      set u : ℝ := ((n + 2 : ℕ) : ℝ)
      have hu : 0 < u := by positivity
      have hu1 : 0 < u + 1 := by positivity
      have hlog : Real.log (u / (u + 1)) ≤ u / (u + 1) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hu hu1)
      rw [Real.log_div hu.ne' hu1.ne'] at hlog
      have hmul : (u + 1) * (Real.log (u + 1) - Real.log u) ≥ 1 := by
        have := mul_le_mul_of_nonneg_left hlog hu1.le
        have hr : (u + 1) * (u / (u + 1) - 1) = -1 := by field_simp; ring
        linarith
      have hcast1 : ((n + 1 : ℕ) : ℝ) + 1 = u := by
        simp only [u]; push_cast; ring
      rw [hcast1] at ih'
      have hcast3 : ((n + 1 : ℕ) : ℝ) = u - 1 := by linarith
      rw [hcast3] at ih'
      linarith

theorem hfun_shift_ge (u d : ℝ) (hu : 1 ≤ u) (hdu : d < u) :
    u * Real.log u - u - d * Real.log u ≤ (u - d) * Real.log (u - d) - (u - d) := by
  have hud : 0 < u - d := by linarith
  have hu0 : 0 < u := by linarith
  have hlog : Real.log (u / (u - d)) ≤ u / (u - d) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hu0 hud)
  rw [Real.log_div hu0.ne' hud.ne'] at hlog
  have hmul : (u - d) * (Real.log u - Real.log (u - d)) ≤ d := by
    have := mul_le_mul_of_nonneg_left hlog hud.le
    have hr : (u - d) * (u / (u - d) - 1) = d := by field_simp; ring
    linarith
  linarith

theorem Tsum_div_ge (x m : ℕ) (hm : 1 ≤ m) (hxm : m ≤ x) :
    ((x : ℝ) / m) * Real.log ((x : ℝ) / m) - (x : ℝ) / m - Real.log ((x : ℝ) / m) + 1 ≤
      Tsum (x / m) := by
  set u : ℝ := (x : ℝ) / m
  have hu : 1 ≤ u := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < m)]
    exact_mod_cast (by omega : 1 * m ≤ x)
  have hxm_pos : 1 ≤ x / m := Nat.div_pos hxm (by omega)
  have hT := Tsum_ge (x / m) hxm_pos
  set d : ℝ := u - ((x / m : ℕ) : ℝ)
  have hd1 : d ≤ 1 := by
    simp only [d, u]
    have hlt : x < (x / m + 1) * m := by
      have := Nat.div_add_mod x m
      have := Nat.mod_lt x (by omega : 0 < m)
      nlinarith
    have hlt' : (x : ℝ) < (((x / m : ℕ) : ℝ) + 1) * (m : ℝ) := by exact_mod_cast hlt
    have hmpos : (0 : ℝ) < m := by positivity
    have : (x : ℝ) / m < ((x / m : ℕ) : ℝ) + 1 := (div_lt_iff₀ hmpos).mpr hlt'
    linarith
  have hdu : d < u := by
    simp only [d]
    have : (0 : ℝ) < ((x / m : ℕ) : ℝ) := by positivity
    linarith
  have hsh := hfun_shift_ge u d hu hdu
  have hud : u - d = ((x / m : ℕ) : ℝ) := by simp [d]
  rw [hud] at hsh
  have hlogu : 0 ≤ Real.log u := Real.log_nonneg hu
  have hdlog : d * Real.log u ≤ 1 * Real.log u := mul_le_mul_of_nonneg_right hd1 hlogu
  linarith

theorem Tsum_div_le (x m : ℕ) (hm : 1 ≤ m) (hxm : m ≤ x) :
    Tsum (x / m) ≤
      ((x : ℝ) / m) * Real.log ((x : ℝ) / m) - (x : ℝ) / m + Real.log ((x : ℝ) / m + 1) + 2 := by
  set u : ℝ := (x : ℝ) / m
  have hu : 1 ≤ u := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < m)]
    exact_mod_cast (by omega : 1 * m ≤ x)
  have hxm_pos : 1 ≤ x / m := Nat.div_pos hxm (by omega)
  have hT := Tsum_le (x / m) hxm_pos
  have hn_le : ((x / m : ℕ) : ℝ) ≤ u := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < m)]
    exact_mod_cast Nat.div_mul_le_self x m
  have hn_ge : u - 1 ≤ ((x / m : ℕ) : ℝ) := by
    have hlt : x < (x / m + 1) * m := by
      have := Nat.div_add_mod x m
      have := Nat.mod_lt x (by omega : 0 < m)
      nlinarith
    have hlt' : (x : ℝ) < (((x / m : ℕ) : ℝ) + 1) * (m : ℝ) := by exact_mod_cast hlt
    have hmpos : (0 : ℝ) < m := by positivity
    have : (x : ℝ) / m < ((x / m : ℕ) : ℝ) + 1 := (div_lt_iff₀ hmpos).mpr hlt'
    linarith
  have hlog_mono : Real.log (((x / m : ℕ) : ℝ) + 1) ≤ Real.log (u + 1) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlog_nn : 0 ≤ Real.log (u + 1) := Real.log_nonneg (by linarith)
  have hmul_le : (((x / m : ℕ) : ℝ) + 1) * Real.log (((x / m : ℕ) : ℝ) + 1) ≤
      (u + 1) * Real.log (u + 1) := by
    calc (((x / m : ℕ) : ℝ) + 1) * Real.log (((x / m : ℕ) : ℝ) + 1)
        ≤ (((x / m : ℕ) : ℝ) + 1) * Real.log (u + 1) :=
          mul_le_mul_of_nonneg_left hlog_mono (by positivity)
      _ ≤ (u + 1) * Real.log (u + 1) :=
          mul_le_mul_of_nonneg_right (by linarith) hlog_nn
  have hlog_step : u * (Real.log (u + 1) - Real.log u) ≤ 1 := by
    have h1 : Real.log ((u + 1) / u) ≤ (u + 1) / u - 1 :=
      Real.log_le_sub_one_of_pos (div_pos (by linarith) (by linarith))
    rw [Real.log_div (by linarith) (by linarith)] at h1
    have := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ u)
    have hr : u * ((u + 1) / u - 1) = 1 := by field_simp; ring
    linarith
  linarith

-- Double-sum identities for Tsum and Achi

theorem Tsum_eq_sum_psi (x : ℕ) :
    Tsum x = ∑ m ∈ Finset.Icc 1 x, psi (x / m) := by
  unfold Tsum psi
  have h1 : ∑ n ∈ Finset.Icc 1 x, Real.log (n : ℝ) =
      ∑ n ∈ Finset.Icc 1 x, ∑ d ∈ n.divisors, ArithmeticFunction.vonMangoldt d := by
    apply Finset.sum_congr rfl
    intro n _
    exact ArithmeticFunction.vonMangoldt_sum.symm
  rw [h1, Finset.sum_sigma', Finset.sum_sigma']
  apply Finset.sum_bij (fun p _ => (⟨p.1 / p.2, p.2⟩ : Σ _ : ℕ, ℕ))
  · intro ⟨n, d⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
    rcases hp with ⟨⟨hn1, hnx⟩, ⟨⟨k, hk⟩, hn0⟩⟩
    have hdpos : 0 < d := by
      by_contra h0; push Not at h0
      have : d = 0 := by omega
      subst this; simp at hk; omega
    have hkpos : 0 < k := by
      by_contra h0; push Not at h0
      have : k = 0 := by omega
      subst this; simp at hk; omega
    have hdiv : n / d = k := by rw [hk, Nat.mul_div_cancel_left k hdpos]
    rw [hdiv]
    refine ⟨⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩
    · have : k ≤ d * k := Nat.le_mul_of_pos_left k hdpos
      omega
    · rw [Nat.le_div_iff_mul_le hkpos]
      nlinarith
  · intro ⟨n1, d1⟩ hp1 ⟨n2, d2⟩ hp2 heq
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨hdiv, hd⟩
    subst hd
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp1 hp2
    have h1' := Nat.div_mul_cancel hp1.2.1
    have h2' := Nat.div_mul_cancel hp2.2.1
    have hn : n1 = n2 := by rw [← h1', ← h2', hdiv]
    subst hn; rfl
  · intro ⟨m, d⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
    rcases hp with ⟨⟨hm1, hmx⟩, ⟨hd1, hdxm⟩⟩
    have hdm : d * m ≤ x := (Nat.le_div_iff_mul_le (by omega)).mp hdxm
    refine ⟨⟨d * m, d⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
      refine ⟨⟨by nlinarith, hdm⟩, ⟨⟨m, rfl⟩, by nlinarith⟩⟩
    · simp only [Sigma.mk.inj_iff, heq_eq_eq]
      exact ⟨Nat.mul_div_cancel_left m (by omega), trivial⟩
  · intro _ _; rfl

theorem Tsum_div_eq_sum_filter (x m : ℕ) (hm : 1 ≤ m) :
    Tsum (x / m) = ∑ d ∈ Finset.Icc 1 x, if m ∣ d then psi (x / d) else 0 := by
  rw [Tsum_eq_sum_psi (x / m), ← Finset.sum_filter]
  apply Finset.sum_bij (fun k _ => m * k)
  · intro k hk
    simp only [Finset.mem_Icc, Finset.mem_filter] at hk ⊢
    have hmk : m * k ≤ x := by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).mp hk.2
    exact ⟨⟨by nlinarith, hmk⟩, ⟨k, rfl⟩⟩
  · intro k1 _ k2 _ h
    exact Nat.eq_of_mul_eq_mul_left (by omega) h
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_Icc] at hd
    rcases hd with ⟨⟨hd1, hdx⟩, ⟨k, rfl⟩⟩
    refine ⟨k, ?_, rfl⟩
    simp only [Finset.mem_Icc]
    have hk1 : 1 ≤ k := by
      by_contra h0; push Not at h0
      have : k = 0 := by omega
      subst this; simp at hd1
    refine ⟨hk1, ?_⟩
    rw [Nat.le_div_iff_mul_le (by omega), mul_comm]
    exact hdx
  · intro k _
    rw [Nat.div_div_eq_div_mul]

-- Chebyshev E30 and partial sums

def c30 (d : ℕ) : ℝ :=
  1 - (if 2 ∣ d then 1 else 0) - (if 3 ∣ d then 1 else 0) -
    (if 5 ∣ d then 1 else 0) + (if 30 ∣ d then 1 else 0)

def s30 (k : ℕ) : ℝ := ∑ d ∈ Finset.Icc 1 k, c30 d

noncomputable def E30 (x : ℕ) : ℝ := Tsum x - Tsum (x / 2) - Tsum (x / 3) - Tsum (x / 5) + Tsum (x / 30)

theorem E30_eq_sum_c30 (x : ℕ) :
    E30 x = ∑ d ∈ Finset.Icc 1 x, c30 d * psi (x / d) := by
  unfold E30
  rw [Tsum_eq_sum_psi x,
      Tsum_div_eq_sum_filter x 2 (by omega),
      Tsum_div_eq_sum_filter x 3 (by omega),
      Tsum_div_eq_sum_filter x 5 (by omega),
      Tsum_div_eq_sum_filter x 30 (by omega)]
  simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  unfold c30
  split_ifs <;> ring

def c30Z (d : ℕ) : ℤ :=
  1 - (if 2 ∣ d then 1 else 0) - (if 3 ∣ d then 1 else 0) -
    (if 5 ∣ d then 1 else 0) + (if 30 ∣ d then 1 else 0)

def s30Z (k : ℕ) : ℤ := ∑ d ∈ Finset.Icc 1 k, c30Z d

theorem c30_eq_cast (d : ℕ) : c30 d = (c30Z d : ℝ) := by
  unfold c30 c30Z; split_ifs <;> norm_num

theorem s30_eq_cast (k : ℕ) : s30 k = (s30Z k : ℝ) := by
  unfold s30 s30Z
  rw [Int.cast_sum]
  apply Finset.sum_congr rfl
  intro d _; exact c30_eq_cast d

theorem c30Z_add_30 (d : ℕ) : c30Z (d + 30) = c30Z d := by
  unfold c30Z
  have h2 : 2 ∣ d + 30 ↔ 2 ∣ d := by omega
  have h3 : 3 ∣ d + 30 ↔ 3 ∣ d := by omega
  have h5 : 5 ∣ d + 30 ↔ 5 ∣ d := by omega
  have h30 : 30 ∣ d + 30 ↔ 30 ∣ d := by omega
  simp [h2, h3, h5, h30]

theorem s30Z_30 : s30Z 30 = 0 := by decide

theorem s30Z_add_30 (k : ℕ) : s30Z (k + 30) = s30Z k := by
  induction k with
  | zero => exact s30Z_30
  | succ k ih =>
    have h1 : Finset.Icc 1 (k + 1 + 30) = insert (k + 1 + 30) (Finset.Icc 1 (k + 30)) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h2 : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext d; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    unfold s30Z at ih ⊢
    rw [h1, h2, Finset.sum_insert (by simp), Finset.sum_insert (by simp), c30Z_add_30, ih]

theorem s30Z_mod (k : ℕ) : s30Z k = s30Z (k % 30) := by
  have hk : k = k % 30 + 30 * (k / 30) := by omega
  conv_lhs => rw [hk]
  generalize k / 30 = q
  induction q with
  | zero => simp
  | succ q ih =>
    rw [show k % 30 + 30 * (q + 1) = (k % 30 + 30 * q) + 30 by ring, s30Z_add_30, ih]

theorem s30Z_bounds (k : ℕ) : 0 ≤ s30Z k ∧ s30Z k ≤ 1 := by
  rw [s30Z_mod k]
  have hlt : k % 30 < 30 := Nat.mod_lt k (by omega)
  generalize k % 30 = r at hlt
  interval_cases r <;> decide

theorem s30_bounds (k : ℕ) : 0 ≤ s30 k ∧ s30 k ≤ 1 := by
  rw [s30_eq_cast]
  have ⟨h0, h1⟩ := s30Z_bounds k
  exact ⟨by exact_mod_cast h0, by exact_mod_cast h1⟩

theorem s30_small (k : ℕ) (hk1 : 1 ≤ k) (hk5 : k ≤ 5) : s30 k = 1 := by
  rw [s30_eq_cast]
  have h : s30Z k = 1 := by interval_cases k <;> decide
  exact_mod_cast h

theorem sum_by_parts (c f : ℕ → ℝ) (x : ℕ) (hfx : f (x + 1) = 0) :
    ∑ d ∈ Finset.Icc 1 x, c d * f d =
      ∑ k ∈ Finset.Icc 1 x, (∑ d ∈ Finset.Icc 1 k, c d) * (f k - f (k + 1)) := by
  induction x generalizing f with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    set f' : ℕ → ℝ := fun k => if k ≤ n then f k - f (n + 1) else 0
    have hf' : f' (n + 1) = 0 := by simp [f']
    have ih' := ih f' hf'
    have hL : ∑ d ∈ Finset.Icc 1 (n + 1), c d * f d =
        (∑ d ∈ Finset.Icc 1 n, c d * f' d) + (∑ d ∈ Finset.Icc 1 (n + 1), c d) * f (n + 1) := by
      rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp), add_mul]
      have hsub : ∑ d ∈ Finset.Icc 1 n, c d * f' d =
          (∑ d ∈ Finset.Icc 1 n, c d * f d) - (∑ d ∈ Finset.Icc 1 n, c d) * f (n + 1) := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro d hd
        simp only [Finset.mem_Icc] at hd
        simp [f', hd.2]
        ring
      linarith
    rw [hL, ih']
    conv_rhs => rw [hIcc, Finset.sum_insert (by simp), hfx, sub_zero]
    rw [add_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro k hk
    simp only [Finset.mem_Icc] at hk
    by_cases hkn : k = n
    · subst hkn; simp [f']
    · have hk1 : k + 1 ≤ n := by omega
      simp [f', hk.2, hk1]

theorem E30_le_psi (x : ℕ) : E30 x ≤ psi x := by
  rw [E30_eq_sum_c30]
  have hf0 : psi (x / (x + 1)) = 0 := by
    rw [Nat.div_eq_of_lt (by omega)]; exact psi_zero
  rw [sum_by_parts c30 (fun d => psi (x / d)) x hf0]
  calc ∑ k ∈ Finset.Icc 1 x, s30 k * (psi (x / k) - psi (x / (k + 1)))
      ≤ ∑ k ∈ Finset.Icc 1 x, 1 * (psi (x / k) - psi (x / (k + 1))) := by
        apply Finset.sum_le_sum
        intro k hk
        simp only [Finset.mem_Icc] at hk
        apply mul_le_mul_of_nonneg_right (s30_bounds k).2
        have hle : x / (k + 1) ≤ x / k := Nat.div_le_div_left (by omega) (by omega)
        linarith [psi_mono hle]
    _ = psi x := by
        rcases x with _ | x
        · simp [psi_zero]
        · have htel : ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 m, (psi ((x + 1) / k) - psi ((x + 1) / (k + 1))) =
              psi (x + 1) - psi ((x + 1) / (m + 1)) := by
            intro m
            induction m with
            | zero => simp
            | succ m ihm =>
              have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
                ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              rw [hIcc, Finset.sum_insert (by simp), ihm]; ring
          simp only [one_mul, htel (x + 1), hf0, sub_zero]

theorem psi_sub_le_E30 (x : ℕ) : psi x - psi (x / 6) ≤ E30 x := by
  rw [E30_eq_sum_c30]
  have hf0 : psi (x / (x + 1)) = 0 := by
    rw [Nat.div_eq_of_lt (by omega)]; exact psi_zero
  rw [sum_by_parts c30 (fun d => psi (x / d)) x hf0]
  have htel : ∀ m : ℕ, ∑ k ∈ Finset.Icc 1 m, (psi (x / k) - psi (x / (k + 1))) =
      psi x - psi (x / (m + 1)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ihm]; ring
  by_cases hx5 : x ≤ 5
  · have hx6 : x / 6 = 0 := Nat.div_eq_of_lt (by omega)
    rw [hx6, psi_zero, sub_zero]
    have hEq : ∑ k ∈ Finset.Icc 1 x, s30 k * (psi (x / k) - psi (x / (k + 1))) =
        ∑ k ∈ Finset.Icc 1 x, (psi (x / k) - psi (x / (k + 1))) := by
      apply Finset.sum_congr rfl
      intro k hk
      simp only [Finset.mem_Icc] at hk
      rw [s30_small k hk.1 (by omega), one_mul]
    have hEq2 : ∑ k ∈ Finset.Icc 1 x, (psi (x / k) - psi (x / (k + 1))) = psi x := by
      rw [htel x, hf0, sub_zero]
    rw [← hEq2]
    exact le_of_eq hEq.symm
  · have hsub : Finset.Icc 1 5 ⊆ Finset.Icc 1 x := by
      intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
    calc psi x - psi (x / 6)
        = ∑ k ∈ Finset.Icc 1 5, (psi (x / k) - psi (x / (k + 1))) := (htel 5).symm
      _ = ∑ k ∈ Finset.Icc 1 5, s30 k * (psi (x / k) - psi (x / (k + 1))) := by
          apply Finset.sum_congr rfl
          intro k hk
          simp only [Finset.mem_Icc] at hk
          rw [s30_small k hk.1 hk.2, one_mul]
      _ ≤ ∑ k ∈ Finset.Icc 1 x, s30 k * (psi (x / k) - psi (x / (k + 1))) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro k hk _
          simp only [Finset.mem_Icc] at hk
          apply mul_nonneg (s30_bounds k).1
          have hle : x / (k + 1) ≤ x / k := Nat.div_le_div_left (by omega) (by omega)
          linarith [psi_mono hle]

-- Rational bounds on a30 = (7/15) log 2 + (3/10) log 3 + (1/6) log 5

noncomputable def a30 : ℝ :=
  Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 - Real.log 30 / 30

theorem log3_bounds : (19 : ℝ) / 12 * Real.log 2 < Real.log 3 ∧ Real.log 3 < (8 : ℝ) / 5 * Real.log 2 := by
  constructor
  · have h : (2 : ℝ) ^ (19 : ℕ) < (3 : ℝ) ^ (12 : ℕ) := by norm_num
    have hl := Real.log_lt_log (by positivity) h
    rw [Real.log_pow, Real.log_pow] at hl
    push_cast at hl
    linarith
  · have h : (3 : ℝ) ^ (5 : ℕ) < (2 : ℝ) ^ (8 : ℕ) := by norm_num
    have hl := Real.log_lt_log (by positivity) h
    rw [Real.log_pow, Real.log_pow] at hl
    push_cast at hl
    linarith

theorem log5_bounds : (23 : ℝ) / 10 * Real.log 2 < Real.log 5 ∧ Real.log 5 < (7 : ℝ) / 3 * Real.log 2 := by
  constructor
  · have h : (2 : ℝ) ^ (23 : ℕ) < (5 : ℝ) ^ (10 : ℕ) := by norm_num
    have hl := Real.log_lt_log (by positivity) h
    rw [Real.log_pow, Real.log_pow] at hl
    push_cast at hl
    linarith
  · have h : (5 : ℝ) ^ (3 : ℕ) < (2 : ℝ) ^ (7 : ℕ) := by norm_num
    have hl := Real.log_lt_log (by positivity) h
    rw [Real.log_pow, Real.log_pow] at hl
    push_cast at hl
    linarith

theorem a30_bounds : (0.918 : ℝ) < a30 ∧ a30 < (0.926 : ℝ) := by
  have h30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [show (30 : ℝ) = 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num)]
  have ha : a30 = (7 / 15 : ℝ) * Real.log 2 + (3 / 10 : ℝ) * Real.log 3 + (1 / 6 : ℝ) * Real.log 5 := by
    unfold a30; rw [h30]; ring
  rw [ha]
  have h2l := Real.log_two_gt_d9
  have h2u := Real.log_two_lt_d9
  have ⟨h3l, h3u⟩ := log3_bounds
  have ⟨h5l, h5u⟩ := log5_bounds
  constructor <;> linarith

theorem hfun_E30_identity (x : ℝ) (hx : 0 < x) :
    (x * Real.log x - x)
      - ((x / 2) * Real.log (x / 2) - x / 2)
      - ((x / 3) * Real.log (x / 3) - x / 3)
      - ((x / 5) * Real.log (x / 5) - x / 5)
      + ((x / 30) * Real.log (x / 30) - x / 30) = a30 * x := by
  rw [Real.log_div hx.ne' (by norm_num),
      Real.log_div hx.ne' (by norm_num),
      Real.log_div hx.ne' (by norm_num),
      Real.log_div hx.ne' (by norm_num)]
  unfold a30
  ring

theorem E30_upper (x : ℕ) (hx : 30 ≤ x) :
    E30 x ≤ 0.926 * (x : ℝ) + 5 * Real.log ((x : ℝ) + 1) + 4 := by
  have hx0 : (0 : ℝ) < x := by positivity
  have h1 := Tsum_div_le x 1 (by omega) (by omega)
  have h2 := Tsum_div_ge x 2 (by omega) (by omega)
  have h3 := Tsum_div_ge x 3 (by omega) (by omega)
  have h5 := Tsum_div_ge x 5 (by omega) (by omega)
  have h30 := Tsum_div_le x 30 (by omega) (by omega)
  simp only [Nat.div_one, Nat.cast_one, div_one] at h1
  have hid := hfun_E30_identity (x : ℝ) hx0
  have ha := a30_bounds.2
  have hl2 : Real.log ((x : ℝ) / 2) ≤ Real.log ((x : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by linarith)
  have hl3 : Real.log ((x : ℝ) / 3) ≤ Real.log ((x : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by linarith)
  have hl5 : Real.log ((x : ℝ) / 5) ≤ Real.log ((x : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by linarith)
  have hl30 : Real.log ((x : ℝ) / 30 + 1) ≤ Real.log ((x : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by linarith)
  unfold E30
  have hax : a30 * (x : ℝ) ≤ 0.926 * (x : ℝ) := mul_le_mul_of_nonneg_right ha.le hx0.le
  linarith

theorem E30_lower (x : ℕ) (hx : 30 ≤ x) :
    0.918 * (x : ℝ) - 5 * Real.log ((x : ℝ) + 1) - 6 ≤ E30 x := by
  have hx0 : (0 : ℝ) < x := by positivity
  have h1 := Tsum_div_ge x 1 (by omega) (by omega)
  have h2 := Tsum_div_le x 2 (by omega) (by omega)
  have h3 := Tsum_div_le x 3 (by omega) (by omega)
  have h5 := Tsum_div_le x 5 (by omega) (by omega)
  have h30 := Tsum_div_ge x 30 (by omega) (by omega)
  simp only [Nat.div_one, Nat.cast_one, div_one] at h1
  have hid := hfun_E30_identity (x : ℝ) hx0
  have ha := a30_bounds.1
  have hl1 : Real.log (x : ℝ) ≤ Real.log ((x : ℝ) + 1) :=
    Real.log_le_log hx0 (by linarith)
  have hl2 : Real.log ((x : ℝ) / 2 + 1) ≤ Real.log ((x : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by linarith)
  have hl3 : Real.log ((x : ℝ) / 3 + 1) ≤ Real.log ((x : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by linarith)
  have hl5 : Real.log ((x : ℝ) / 5 + 1) ≤ Real.log ((x : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by linarith)
  have hl30 : Real.log ((x : ℝ) / 30) ≤ Real.log ((x : ℝ) + 1) :=
    Real.log_le_log (by positivity) (by linarith)
  unfold E30
  have hax : 0.918 * (x : ℝ) ≤ a30 * (x : ℝ) := mul_le_mul_of_nonneg_right ha.le hx0.le
  linarith

theorem log_linear_bound (u c : ℝ) (hu : 0 < u) (hc : 0 < c) :
    Real.log u ≤ u / c + Real.log c - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hu hc)
  rw [Real.log_div hu.ne' hc.ne'] at h
  linarith

theorem psi_upper (x : ℕ) : psi x ≤ 1.12 * (x : ℝ) + 80 * Real.sqrt (x : ℝ) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x < 30
    · rcases x with _ | x
      · simp [psi_zero]
      · have hpsi_le : psi (x + 1) ≤ Tsum (x + 1) := by
          unfold psi Tsum
          apply Finset.sum_le_sum
          intro n hn
          have hn0 : n ≠ 0 := by simp only [Finset.mem_Icc] at hn; omega
          rw [← ArithmeticFunction.vonMangoldt_sum]
          exact Finset.single_le_sum (f := fun i => ArithmeticFunction.vonMangoldt i) (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
            (Nat.mem_divisors.mpr ⟨dvd_rfl, hn0⟩)
        have hT := Tsum_le (x + 1) (by omega)
        have hlog : Real.log (((x + 1 : ℕ) : ℝ) + 1) ≤ 5 * Real.log 2 := by
          have h1 : (((x + 1 : ℕ) : ℝ) + 1) ≤ (2 : ℝ) ^ (5 : ℕ) := by
            have : x + 2 ≤ 32 := by omega
            exact_mod_cast this
          calc Real.log (((x + 1 : ℕ) : ℝ) + 1)
              ≤ Real.log ((2 : ℝ) ^ (5 : ℕ)) := Real.log_le_log (by positivity) h1
            _ = 5 * Real.log 2 := by rw [Real.log_pow]; norm_num
        have h2u := Real.log_two_lt_d9
        have hsqrt1 : (1 : ℝ) ≤ Real.sqrt ((x + 1 : ℕ) : ℝ) := by
          rw [Real.le_sqrt (by norm_num) (by positivity)]
          exact_mod_cast (by omega : 1 ≤ x + 1)
        have hxle : ((x + 1 : ℕ) : ℝ) ≤ 29 := by exact_mod_cast (by omega : x + 1 ≤ 29)
        have hprod : (((x + 1 : ℕ) : ℝ) + 1) * Real.log (((x + 1 : ℕ) : ℝ) + 1) ≤
            (((x + 1 : ℕ) : ℝ) + 1) * (5 * Real.log 2) :=
          mul_le_mul_of_nonneg_left hlog (by positivity)
        nlinarith
    · push Not at hx
      have hE := E30_upper x hx
      have hstep := psi_sub_le_E30 x
      have hlt : x / 6 < x := Nat.div_lt_self (by omega) (by omega)
      have ih6 := ih (x / 6) hlt
      have hx6_le : ((x / 6 : ℕ) : ℝ) ≤ (x : ℝ) / 6 := by
        rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 6)]
        exact_mod_cast Nat.div_mul_le_self x 6
      have hsqrt6 : Real.sqrt ((x / 6 : ℕ) : ℝ) ≤ Real.sqrt (x : ℝ) / 2 := by
        have hle4 : ((x / 6 : ℕ) : ℝ) ≤ (x : ℝ) / 4 := by linarith
        calc Real.sqrt ((x / 6 : ℕ) : ℝ)
            ≤ Real.sqrt ((x : ℝ) / 4) := Real.sqrt_le_sqrt hle4
          _ = Real.sqrt (x : ℝ) / Real.sqrt 4 := Real.sqrt_div (by positivity) 4
          _ = Real.sqrt (x : ℝ) / 2 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hlog1024 : Real.log ((x : ℝ) + 1) ≤ ((x : ℝ) + 1) / 1024 + Real.log 1024 - 1 :=
        log_linear_bound ((x : ℝ) + 1) 1024 (by positivity) (by norm_num)
      have h1024 : Real.log (1024 : ℝ) = 10 * Real.log 2 := by
        rw [show (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) by norm_num, Real.log_pow]; norm_num
      have h2u := Real.log_two_lt_d9
      have hsqrt30 : (5 : ℝ) ≤ Real.sqrt (x : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        exact_mod_cast (by omega : 25 ≤ x)
      nlinarith

-- Bounds on Achi and psiChi

theorem Achi_mul3_bounds (q : ℕ) :
    -Real.log ((3 * q + 1 : ℕ) : ℝ) ≤ Achi (3 * q) ∧ Achi (3 * q) ≤ 0 := by
  induction q with
  | zero => simp [Achi]
  | succ q ih =>
    have hstep : Achi (3 * (q + 1)) =
        Achi (3 * q) + Real.log ((3 * q + 1 : ℕ) : ℝ) - Real.log ((3 * q + 2 : ℕ) : ℝ) := by
      unfold Achi
      have h1 : Finset.Icc 1 (3 * (q + 1)) =
          insert (3 * q + 3) (insert (3 * q + 2) (insert (3 * q + 1) (Finset.Icc 1 (3 * q)))) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp),
          Finset.sum_insert (by simp),
          Finset.sum_insert (by simp)]
      have hc1 : chi3 (3 * q + 1) = 1 := by unfold chi3; split_ifs <;> first | rfl | omega
      have hc2 : chi3 (3 * q + 2) = -1 := by unfold chi3; split_ifs <;> first | rfl | omega
      have hc3 : chi3 (3 * q + 3) = 0 := by unfold chi3; split_ifs <;> first | rfl | omega
      rw [hc1, hc2, hc3]
      ring
    rw [hstep]
    have h12 : Real.log ((3 * q + 1 : ℕ) : ℝ) ≤ Real.log ((3 * q + 2 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : 3 * q + 1 ≤ 3 * q + 2))
    have h24 : Real.log ((3 * q + 2 : ℕ) : ℝ) ≤ Real.log ((3 * (q + 1) + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (by omega : 3 * q + 2 ≤ 3 * (q + 1) + 1))
    constructor <;> linarith

theorem abs_Achi_le (x : ℕ) : |Achi x| ≤ Real.log ((x : ℝ) + 2) := by
  set q := x / 3
  have hr : x = 3 * q ∨ x = 3 * q + 1 ∨ x = 3 * q + 2 := by omega
  rcases hr with hx | hx | hx
  · rw [hx]
    have ⟨hl, hu⟩ := Achi_mul3_bounds q
    have hlog : Real.log ((3 * q + 1 : ℕ) : ℝ) ≤ Real.log (((3 * q : ℕ) : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by push_cast; linarith)
    rw [abs_le]; constructor <;> linarith
  · rw [hx]
    have hstep : Achi (3 * q + 1) = Achi (3 * q) + Real.log ((3 * q + 1 : ℕ) : ℝ) := by
      unfold Achi
      have h1 : Finset.Icc 1 (3 * q + 1) = insert (3 * q + 1) (Finset.Icc 1 (3 * q)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp)]
      have hc1 : chi3 (3 * q + 1) = 1 := by unfold chi3; split_ifs <;> first | rfl | omega
      rw [hc1]; ring
    rw [hstep]
    have ⟨hl, hu⟩ := Achi_mul3_bounds q
    have hlog : Real.log ((3 * q + 1 : ℕ) : ℝ) ≤ Real.log (((3 * q + 1 : ℕ) : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by linarith)
    have hnn : 0 ≤ Real.log (((3 * q + 1 : ℕ) : ℝ) + 2) :=
      Real.log_nonneg (by push_cast; linarith)
    rw [abs_le]; constructor <;> linarith
  · rw [hx]
    have hstep : Achi (3 * q + 2) = Achi (3 * (q + 1)) := by
      unfold Achi
      have h1 : Finset.Icc 1 (3 * (q + 1)) = insert (3 * q + 3) (Finset.Icc 1 (3 * q + 2)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [h1, Finset.sum_insert (by simp)]
      have hc3 : chi3 (3 * q + 3) = 0 := by unfold chi3; split_ifs <;> first | rfl | omega
      rw [hc3]; ring
    rw [hstep]
    have ⟨hl, hu⟩ := Achi_mul3_bounds (q + 1)
    have hlog : Real.log ((3 * (q + 1) + 1 : ℕ) : ℝ) ≤ Real.log (((3 * q + 2 : ℕ) : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by push_cast; linarith)
    have hnn : 0 ≤ Real.log (((3 * q + 2 : ℕ) : ℝ) + 2) :=
      Real.log_nonneg (by push_cast; linarith)
    rw [abs_le]; constructor <;> linarith

theorem Achi_eq_sum_psiChi (x : ℕ) :
    Achi x = ∑ k ∈ Finset.range (x / 3 + 1), (psiChi (x / (3 * k + 1)) - psiChi (x / (3 * k + 2))) := by
  have h1 : Achi x =
      ∑ d ∈ Finset.Icc 1 x,
        chi3 d * ArithmeticFunction.vonMangoldt d * (∑ m ∈ Finset.Icc 1 (x / d), chi3 m) := by
    unfold Achi
    have hA : ∑ n ∈ Finset.Icc 1 x, chi3 n * Real.log (n : ℝ) =
        ∑ n ∈ Finset.Icc 1 x, ∑ d ∈ n.divisors, chi3 n * ArithmeticFunction.vonMangoldt d := by
      apply Finset.sum_congr rfl
      intro n _
      rw [← ArithmeticFunction.vonMangoldt_sum, Finset.mul_sum]
    rw [hA, Finset.sum_sigma']
    have hR : ∑ d ∈ Finset.Icc 1 x,
        chi3 d * ArithmeticFunction.vonMangoldt d * (∑ m ∈ Finset.Icc 1 (x / d), chi3 m) =
        ∑ p ∈ (Finset.Icc 1 x).sigma (fun d => Finset.Icc 1 (x / d)),
          chi3 p.1 * ArithmeticFunction.vonMangoldt p.1 * chi3 p.2 := by
      rw [← Finset.sum_sigma' (Finset.Icc 1 x) (fun d => Finset.Icc 1 (x / d)) (fun d m => chi3 d * ArithmeticFunction.vonMangoldt d * chi3 m)]
      apply Finset.sum_congr rfl
      intro d _
      rw [Finset.mul_sum]
    rw [hR]
    apply Finset.sum_bij (fun p _ => (⟨p.2, p.1 / p.2⟩ : Σ _ : ℕ, ℕ))
    · intro ⟨n, d⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
      rcases hp with ⟨⟨hn1, hnx⟩, ⟨⟨k, hk⟩, hn0⟩⟩
      have hdpos : 0 < d := by
        by_contra h0; push Not at h0
        have : d = 0 := by omega
        subst this; simp at hk; omega
      have hkpos : 0 < k := by
        by_contra h0; push Not at h0
        have : k = 0 := by omega
        subst this; simp at hk; omega
      have hdiv : n / d = k := by rw [hk, Nat.mul_div_cancel_left k hdpos]
      rw [hdiv]
      refine ⟨⟨by omega, ?_⟩, ⟨by omega, ?_⟩⟩
      · have : d ≤ d * k := Nat.le_mul_of_pos_right d hkpos
        omega
      · rw [Nat.le_div_iff_mul_le hdpos, mul_comm]; omega
    · intro ⟨n1, d1⟩ hp1 ⟨n2, d2⟩ hp2 heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨hd, hdiv⟩
      subst hd
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp1 hp2
      have h1' := Nat.div_mul_cancel hp1.2.1
      have h2' := Nat.div_mul_cancel hp2.2.1
      have hn : n1 = n2 := by rw [← h1', ← h2', hdiv]
      subst hn; rfl
    · intro ⟨d, m⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
      rcases hp with ⟨⟨hd1, hdx⟩, ⟨hm1, hmx⟩⟩
      have hdm : m * d ≤ x := (Nat.le_div_iff_mul_le (by omega)).mp hmx
      refine ⟨⟨d * m, d⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
        refine ⟨⟨by nlinarith, by nlinarith⟩, ⟨⟨m, rfl⟩, by nlinarith⟩⟩
      · simp only [Sigma.mk.inj_iff, heq_eq_eq]
        exact ⟨trivial, Nat.mul_div_cancel_left m (by omega)⟩
    · intro ⟨n, d⟩ hp
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
      have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hp.2.1).symm
      conv_lhs => rw [hnd, chi3_mul]
      ring
  rw [h1]
  have h2 : ∑ d ∈ Finset.Icc 1 x,
      chi3 d * ArithmeticFunction.vonMangoldt d * (∑ m ∈ Finset.Icc 1 (x / d), chi3 m) =
      ∑ d ∈ Finset.Icc 1 x,
        if (x / d) % 3 = 1 then chi3 d * ArithmeticFunction.vonMangoldt d else 0 := by
    apply Finset.sum_congr rfl
    intro d _
    rw [sum_chi3]
    split_ifs <;> ring
  rw [h2]
  have h3 : ∀ k, psiChi (x / (3 * k + 1)) - psiChi (x / (3 * k + 2)) =
      ∑ d ∈ Finset.Icc 1 x,
        if x / d = 3 * k + 1 then chi3 d * ArithmeticFunction.vonMangoldt d else 0 := by
    intro k
    unfold psiChi
    have hsub : Finset.Icc 1 (x / (3 * k + 2)) ⊆ Finset.Icc 1 (x / (3 * k + 1)) := by
      intro d hd; simp only [Finset.mem_Icc] at hd ⊢
      exact ⟨hd.1, hd.2.trans (Nat.div_le_div_left (by omega) (by omega))⟩
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right, ← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext d
    simp only [Finset.mem_sdiff, Finset.mem_Icc, Finset.mem_filter, not_and, not_le]
    constructor
    · rintro ⟨⟨hd1, hle⟩, hgt⟩
      have hdlt : x / (3 * k + 2) < d := hgt hd1
      have h1' : (3 * k + 1) * d ≤ x := by
        rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).mp hle
      have h2' : x < (3 * k + 2) * d := by
        by_contra hc; push Not at hc
        have : d ≤ x / (3 * k + 2) := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
        omega
      refine ⟨⟨hd1, by nlinarith⟩, ?_⟩
      have hge' : 3 * k + 1 ≤ x / d := (Nat.le_div_iff_mul_le (by omega)).mpr h1'
      have hlt' : x / d < 3 * k + 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith)
      omega
    · rintro ⟨⟨hd1, hdx⟩, hdiv⟩
      have h1' : (3 * k + 1) * d ≤ x := by
        have := Nat.div_mul_le_self x d; rw [hdiv] at this; exact this
      have h2' : x < (3 * k + 2) * d := by
        have := Nat.div_add_mod x d
        have := Nat.mod_lt x (by omega : 0 < d)
        rw [hdiv] at *; nlinarith
      refine ⟨⟨hd1, (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)⟩, ?_⟩
      intro _
      by_contra hc; push Not at hc
      have : d * (3 * k + 2) ≤ x := (Nat.le_div_iff_mul_le (by omega)).mp hc
      linarith
  simp_rw [h3]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d hd
  simp only [Finset.mem_Icc] at hd
  by_cases hm : (x / d) % 3 = 1
  · simp only [hm, ↓reduceIte]
    have hmem : (x / d) / 3 ∈ Finset.range (x / 3 + 1) := by
      simp only [Finset.mem_range]
      have : x / d ≤ x := Nat.div_le_self x d
      omega
    rw [Finset.sum_eq_single ((x / d) / 3)]
    · have : 3 * ((x / d) / 3) + 1 = x / d := by omega
      simp [this]
    · intro k _ hne
      have : x / d ≠ 3 * k + 1 := by omega
      simp [this]
    · intro h; exact absurd hmem h
  · simp only [hm, ↓reduceIte]
    symm
    apply Finset.sum_eq_zero
    intro k _
    have : x / d ≠ 3 * k + 1 := by omega
    simp [this]

theorem sum_psi_gaps_le (x K : ℕ) :
    ∑ k ∈ Finset.Icc 1 K, (psi (x / (3 * k + 1)) - psi (x / (3 * k + 2))) ≤ psi (x / 4) := by
  induction K with
  | zero => simp [psi_nonneg]
  | succ K ih =>
    rcases K with _ | K
    · simp only [Finset.Icc_self, Finset.sum_singleton]
      have : 0 ≤ psi (x / 5) := psi_nonneg _
      linarith
    · have htel : ∀ M : ℕ, 1 ≤ M →
          ∑ k ∈ Finset.Icc 1 M, (psi (x / (3 * k + 1)) - psi (x / (3 * k + 2))) ≤
            psi (x / 4) - psi (x / (3 * M + 2)) := by
        intro M hM
        induction M with
        | zero => omega
        | succ M ihM =>
          rcases M with _ | M
          · simp
          · have hIcc : Finset.Icc 1 (M + 2) = insert (M + 2) (Finset.Icc 1 (M + 1)) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp)]
            have hprev := ihM (by omega)
            have hmono : psi (x / (3 * (M + 2) + 1)) ≤ psi (x / (3 * (M + 1) + 2)) :=
              psi_mono (Nat.div_le_div_left (by omega) (by omega))
            linarith
      have h1 := htel (K + 2) (by omega)
      have h2 := psi_nonneg (x / (3 * (K + 2) + 2))
      linarith

theorem abs_psiChi_diff_le (x : ℕ) :
    |psiChi x - psiChi (x / 2)| ≤ Real.log ((x : ℝ) + 2) + psi (x / 4) := by
  have hA := Achi_eq_sum_psiChi x
  have hrange : Finset.range (x / 3 + 1) = insert 0 (Finset.Icc 1 (x / 3)) := by
    ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrange, Finset.sum_insert (by simp)] at hA
  simp only [Nat.mul_zero, zero_add, Nat.div_one] at hA
  have hdiff : psiChi x - psiChi (x / 2) =
      Achi x - ∑ k ∈ Finset.Icc 1 (x / 3), (psiChi (x / (3 * k + 1)) - psiChi (x / (3 * k + 2))) := by
    linarith
  rw [hdiff]
  calc |Achi x - ∑ k ∈ Finset.Icc 1 (x / 3), (psiChi (x / (3 * k + 1)) - psiChi (x / (3 * k + 2)))|
      ≤ |Achi x| + |∑ k ∈ Finset.Icc 1 (x / 3), (psiChi (x / (3 * k + 1)) - psiChi (x / (3 * k + 2)))| :=
        abs_sub _ _
    _ ≤ Real.log ((x : ℝ) + 2) +
        ∑ k ∈ Finset.Icc 1 (x / 3), |psiChi (x / (3 * k + 1)) - psiChi (x / (3 * k + 2))| := by
        gcongr
        · exact abs_Achi_le x
        · exact Finset.abs_sum_le_sum_abs _ _
    _ ≤ Real.log ((x : ℝ) + 2) +
        ∑ k ∈ Finset.Icc 1 (x / 3), (psi (x / (3 * k + 1)) - psi (x / (3 * k + 2))) := by
        gcongr with k _
        exact abs_psiChi_sub_le _ _ (Nat.div_le_div_left (by omega) (by omega))
    _ ≤ Real.log ((x : ℝ) + 2) + psi (x / 4) := by
        gcongr
        exact sum_psi_gaps_le x (x / 3)

-- Prime-power error in (psi + psiChi) - 2 * theta1 on (x/2, x]

theorem prime_pow_diff_le (x : ℕ) (hx : 9 ≤ x) :
    (psi x - psi (x / 2)) + (psiChi x - psiChi (x / 2)) - 2 * (theta1 x - theta1 (x / 2)) ≤
      2 * Real.sqrt (x : ℝ) * Real.log (x : ℝ) := by
  have hsub : Finset.Icc 1 (x / 2) ⊆ Finset.Icc 1 x := by
    intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  have hIcc_diff : Finset.Icc 1 x \ Finset.Icc 1 (x / 2) = Finset.Icc (x / 2 + 1) x := by
    ext k; simp only [Finset.mem_sdiff, Finset.mem_Icc]; omega
  have hpsi_d : psi x - psi (x / 2) =
      ∑ n ∈ Finset.Icc (x / 2 + 1) x, ArithmeticFunction.vonMangoldt n := by
    unfold psi; rw [← Finset.sum_sdiff hsub, add_sub_cancel_right, hIcc_diff]
  have hpsiChi_d : psiChi x - psiChi (x / 2) =
      ∑ n ∈ Finset.Icc (x / 2 + 1) x, chi3 n * ArithmeticFunction.vonMangoldt n := by
    unfold psiChi; rw [← Finset.sum_sdiff hsub, add_sub_cancel_right, hIcc_diff]
  have hth_d : theta1 x - theta1 (x / 2) =
      ∑ n ∈ Finset.Icc (x / 2 + 1) x,
        if Nat.Prime n ∧ n % 6 = 1 then Real.log (n : ℝ) else 0 := by
    unfold theta1
    have hsubf : (Finset.Icc 1 (x / 2)).filter (fun p => Nat.Prime p ∧ p % 6 = 1) ⊆
        (Finset.Icc 1 x).filter (fun p => Nat.Prime p ∧ p % 6 = 1) :=
      Finset.filter_subset_filter _ hsub
    rw [← Finset.sum_sdiff hsubf, add_sub_cancel_right]
    have hfd : (Finset.Icc 1 x).filter (fun p => Nat.Prime p ∧ p % 6 = 1) \
        (Finset.Icc 1 (x / 2)).filter (fun p => Nat.Prime p ∧ p % 6 = 1) =
        (Finset.Icc (x / 2 + 1) x).filter (fun p => Nat.Prime p ∧ p % 6 = 1) := by
      ext k
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨⟨hk1, hkx⟩, hpk⟩, hnot⟩
        refine ⟨⟨?_, hkx⟩, hpk⟩
        by_contra hle; push Not at hle
        exact hnot ⟨⟨hk1, by omega⟩, hpk⟩
      · rintro ⟨⟨hk1, hkx⟩, hpk⟩
        refine ⟨⟨⟨by omega, hkx⟩, hpk⟩, ?_⟩
        rintro ⟨⟨_, hle⟩, _⟩
        omega
    rw [hfd, Finset.sum_filter]
  rw [hpsi_d, hpsiChi_d, hth_d, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  set S := (Finset.Icc (x / 2 + 1) x).filter (fun n => ¬ Nat.Prime n ∧ IsPrimePow n)
  have hleS : ∑ n ∈ Finset.Icc (x / 2 + 1) x,
      (ArithmeticFunction.vonMangoldt n + chi3 n * ArithmeticFunction.vonMangoldt n -
        2 * if Nat.Prime n ∧ n % 6 = 1 then Real.log (n : ℝ) else 0) ≤
      ∑ n ∈ S, 2 * Real.log (x : ℝ) := by
    rw [Finset.sum_filter]
    apply Finset.sum_le_sum
    intro n hn
    simp only [Finset.mem_Icc] at hn
    have hn_pos : 0 < n := by omega
    by_cases hpp : IsPrimePow n
    · by_cases hp : Nat.Prime n
      · simp only [hp, not_true_eq_false, false_and, ↓reduceIte]
        rw [ArithmeticFunction.vonMangoldt_apply_prime hp]
        have hgt3 : 3 < n := by omega
        have hmod : n % 6 = 1 ∨ n % 6 = 5 := by
          have h2 : ¬ (2 ∣ n) := by
            intro hd; rcases hp.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
          have h3 : ¬ (3 ∣ n) := by
            intro hd; rcases hp.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
          omega
        rcases hmod with h1 | h5
        · have hc : chi3 n = 1 := by unfold chi3; split_ifs <;> first | rfl | omega
          simp [h1, hc]
          linarith
        · have hc : chi3 n = -1 := by unfold chi3; split_ifs <;> first | rfl | omega
          simp [h5, hc]
      · simp only [hp, not_false_eq_true, hpp, and_self, ↓reduceIte, false_and, mul_zero, sub_zero]
        have hchi : 1 + chi3 n ≤ 2 := by
          have := (abs_le.mp (abs_chi3_le_one n)).2; linarith
        have hvm : ArithmeticFunction.vonMangoldt n ≤ Real.log (x : ℝ) := by
          have h1 : ArithmeticFunction.vonMangoldt n ≤ Real.log (n : ℝ) := by
            rw [← ArithmeticFunction.vonMangoldt_sum]
            exact Finset.single_le_sum (f := fun i => ArithmeticFunction.vonMangoldt i) (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
              (Nat.mem_divisors.mpr ⟨dvd_rfl, hn_pos.ne'⟩)
          exact h1.trans (Real.log_le_log (by exact_mod_cast hn_pos) (by exact_mod_cast hn.2))
        have hnn := ArithmeticFunction.vonMangoldt_nonneg (n := n)
        calc ArithmeticFunction.vonMangoldt n + chi3 n * ArithmeticFunction.vonMangoldt n
            = (1 + chi3 n) * ArithmeticFunction.vonMangoldt n := by ring
          _ ≤ 2 * ArithmeticFunction.vonMangoldt n := mul_le_mul_of_nonneg_right hchi hnn
          _ ≤ 2 * Real.log (x : ℝ) := by linarith
    · have hvm0 : ArithmeticFunction.vonMangoldt n = 0 := by
        rw [ArithmeticFunction.vonMangoldt_apply]
        simp [hpp]
      have hnp : ¬ Nat.Prime n := fun hp => hpp hp.isPrimePow
      simp [hvm0, hnp, hpp]
  have hcard : S.card ≤ Nat.sqrt x := by
    have hinj : Set.InjOn Nat.minFac (S : Set ℕ) := by
      intro a ha b hb hab
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha hb
      obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff a).mp ha.2.2
      obtain ⟨q, l, hq, hl, rfl⟩ := (isPrimePow_nat_iff b).mp hb.2.2
      have hpa : Nat.minFac (p ^ k) = p := by
        have hdvd : Nat.minFac (p ^ k) ∣ p :=
          (Nat.minFac_prime (by omega)).dvd_of_dvd_pow (Nat.minFac_dvd (p ^ k))
        exact (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left (Nat.minFac_prime (by omega)).ne_one
      have hqb : Nat.minFac (q ^ l) = q := by
        have hdvd : Nat.minFac (q ^ l) ∣ q :=
          (Nat.minFac_prime (by omega)).dvd_of_dvd_pow (Nat.minFac_dvd (q ^ l))
        exact (hq.eq_one_or_self_of_dvd _ hdvd).resolve_left (Nat.minFac_prime (by omega)).ne_one
      rw [hpa, hqb] at hab
      subst hab
      by_contra hne
      have hkl : k < l ∨ l < k := by
        rcases lt_trichotomy k l with h | h | h
        · left; exact h
        · subst h; exact absurd rfl hne
        · right; exact h
      have hp2 : 2 ≤ p := hp.two_le
      rcases hkl with h | h
      · have hmul : 2 * p ^ k ≤ p ^ l := by
          calc 2 * p ^ k ≤ p * p ^ k := Nat.mul_le_mul_right _ hp2
            _ = p ^ (k + 1) := by rw [pow_succ']
            _ ≤ p ^ l := Nat.pow_le_pow_right hp.pos h
        omega
      · have hmul : 2 * p ^ l ≤ p ^ k := by
          calc 2 * p ^ l ≤ p * p ^ l := Nat.mul_le_mul_right _ hp2
            _ = p ^ (l + 1) := by rw [pow_succ']
            _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos h
        omega
    have hmaps : Set.MapsTo Nat.minFac (S : Set ℕ) (Finset.Icc 1 (Nat.sqrt x) : Set ℕ) := by
      intro a ha
      simp only [S, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc] at ha ⊢
      refine ⟨(Nat.minFac_prime (by omega)).pos, ?_⟩
      rw [Nat.le_sqrt]
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < a) ha.2.1
      nlinarith
    have := Finset.card_le_card_of_injOn Nat.minFac hmaps hinj
    simpa using this
  have hlognn : 0 ≤ Real.log (x : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ x))
  have hsqle : ((Nat.sqrt x : ℕ) : ℝ) ≤ Real.sqrt (x : ℝ) := by
    rw [Real.le_sqrt (by positivity) (by positivity), sq]
    exact_mod_cast Nat.sqrt_le x
  calc _ ≤ ∑ _n ∈ S, 2 * Real.log (x : ℝ) := hleS
    _ = (S.card : ℝ) * (2 * Real.log (x : ℝ)) := by simp
    _ ≤ ((Nat.sqrt x : ℕ) : ℝ) * (2 * Real.log (x : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by linarith)
    _ ≤ Real.sqrt (x : ℝ) * (2 * Real.log (x : ℝ)) :=
        mul_le_mul_of_nonneg_right hsqle (by linarith)
    _ = 2 * Real.sqrt (x : ℝ) * Real.log (x : ℝ) := by ring

theorem exists_prime_mod_six_one_large (r : ℕ) (hr : 3000000 ≤ r) :
    ∃ p, Nat.Prime p ∧ p % 6 = 1 ∧ r < p ∧ p < 5 * r := by
  set x := 2 * r
  have hx : 6000000 ≤ x := by omega
  have hpos : 0 < theta1 x - theta1 (x / 2) := by
    have hE := E30_lower x (by omega)
    have hpsi_ge : E30 x ≤ psi x := E30_le_psi x
    have hpsi2 := psi_upper (x / 2)
    have hpsi4 := psi_upper (x / 4)
    have hchi := (abs_le.mp (abs_psiChi_diff_le x)).1
    have herr := prime_pow_diff_le x (by omega)
    have hx2_le : ((x / 2 : ℕ) : ℝ) ≤ (x : ℝ) / 2 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
      exact_mod_cast Nat.div_mul_le_self x 2
    have hx4_le : ((x / 4 : ℕ) : ℝ) ≤ (x : ℝ) / 4 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 4)]
      exact_mod_cast Nat.div_mul_le_self x 4
    have hsq2 : Real.sqrt ((x / 2 : ℕ) : ℝ) ≤ Real.sqrt (x : ℝ) :=
      Real.sqrt_le_sqrt (by linarith)
    have hsq4 : Real.sqrt ((x / 4 : ℕ) : ℝ) ≤ Real.sqrt (x : ℝ) / 2 := by
      calc Real.sqrt ((x / 4 : ℕ) : ℝ)
          ≤ Real.sqrt ((x : ℝ) / 4) := Real.sqrt_le_sqrt hx4_le
        _ = Real.sqrt (x : ℝ) / Real.sqrt 4 := Real.sqrt_div (by positivity) 4
        _ = Real.sqrt (x : ℝ) / 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsq_pos : 0 < Real.sqrt (x : ℝ) := Real.sqrt_pos.mpr (by positivity)
    have hlog_sq : Real.log (Real.sqrt (x : ℝ)) ≤ Real.sqrt (x : ℝ) / 512 + 9 * Real.log 2 - 1 := by
      have h := log_linear_bound (Real.sqrt (x : ℝ)) 512 hsq_pos (by norm_num)
      have h512 : Real.log (512 : ℝ) = 9 * Real.log 2 := by
        rw [show (512 : ℝ) = (2 : ℝ) ^ (9 : ℕ) by norm_num, Real.log_pow]; norm_num
      linarith
    have hlogx_eq : Real.log (x : ℝ) = 2 * Real.log (Real.sqrt (x : ℝ)) := by
      rw [Real.log_sqrt (by positivity)]; ring
    have h2u := Real.log_two_lt_d9
    have hsq_mul : 2 * Real.sqrt (x : ℝ) * Real.log (x : ℝ) ≤
        (4 / 512 : ℝ) * (x : ℝ) + 22 * Real.sqrt (x : ℝ) := by
      rw [hlogx_eq]
      have h1 : 4 * Real.sqrt (x : ℝ) * Real.log (Real.sqrt (x : ℝ)) ≤
          4 * Real.sqrt (x : ℝ) * (Real.sqrt (x : ℝ) / 512 + 9 * Real.log 2 - 1) :=
        mul_le_mul_of_nonneg_left hlog_sq (by positivity)
      have hsq2' : Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ) = (x : ℝ) :=
        Real.mul_self_sqrt (by positivity)
      nlinarith
    have hlogx2 : Real.log ((x : ℝ) + 2) ≤ ((x : ℝ) + 2) / 1024 + 10 * Real.log 2 - 1 := by
      have h := log_linear_bound ((x : ℝ) + 2) 1024 (by positivity) (by norm_num)
      have h1024 : Real.log (1024 : ℝ) = 10 * Real.log 2 := by
        rw [show (1024 : ℝ) = (2 : ℝ) ^ (10 : ℕ) by norm_num, Real.log_pow]; norm_num
      linarith
    have hlogx1 : Real.log ((x : ℝ) + 1) ≤ Real.log ((x : ℝ) + 2) :=
      Real.log_le_log (by positivity) (by linarith)
    have hsq_big : (2449 : ℝ) ≤ Real.sqrt (x : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]
      have : (2449 : ℕ) ^ 2 ≤ x := by omega
      exact_mod_cast this
    have hsq_sq : Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ) = (x : ℝ) :=
      Real.mul_self_sqrt (by positivity)
    have hmul_sq : 2449 * Real.sqrt (x : ℝ) ≤ (x : ℝ) := by nlinarith
    have hx_real : (6000000 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
    linarith
  have hsub : (Finset.Icc 1 (x / 2)).filter (fun p => Nat.Prime p ∧ p % 6 = 1) ⊆
      (Finset.Icc 1 x).filter (fun p => Nat.Prime p ∧ p % 6 = 1) := by
    apply Finset.filter_subset_filter
    intro k hk; simp only [Finset.mem_Icc] at hk ⊢; omega
  unfold theta1 at hpos
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right] at hpos
  have hne : ((Finset.Icc 1 x).filter (fun p => Nat.Prime p ∧ p % 6 = 1) \
      (Finset.Icc 1 (x / 2)).filter (fun p => Nat.Prime p ∧ p % 6 = 1)).Nonempty := by
    by_contra hem
    rw [Finset.not_nonempty_iff_eq_empty] at hem
    rw [hem, Finset.sum_empty] at hpos
    linarith
  obtain ⟨p, hp⟩ := hne
  simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc] at hp
  have hx2 : x / 2 = r := by omega
  refine ⟨p, hp.1.2.1, hp.1.2.2, ?_, ?_⟩
  · by_contra hle; push Not at hle
    exact hp.2 ⟨⟨hp.1.1.1, by omega⟩, hp.1.2⟩
  · omega

theorem exists_prime_mod_six_one (r : ℕ) (hr : 13 ≤ r) :
    ∃ p, Nat.Prime p ∧ p % 6 = 1 ∧ r < p ∧ p < 5 * r := by
  by_cases h1 : r < 19
  · exact ⟨19, by norm_num, by norm_num, by omega, by omega⟩
  by_cases h2 : r < 79
  · exact ⟨79, by norm_num, by norm_num, by omega, by omega⟩
  by_cases h3 : r < 379
  · exact ⟨379, by norm_num, by norm_num, by omega, by omega⟩
  by_cases h4 : r < 1879
  · exact ⟨1879, by norm_num, by norm_num, by omega, by omega⟩
  by_cases h5 : r < 9391
  · exact ⟨9391, by norm_num, by norm_num, by omega, by omega⟩
  by_cases h6 : r < 46933
  · exact ⟨46933, by norm_num, by norm_num, by omega, by omega⟩
  by_cases h7 : r < 234613
  · exact ⟨234613, by norm_num, by norm_num, by omega, by omega⟩
  by_cases h8 : r < 1173043
  · exact ⟨1173043, by norm_num, by norm_num, by omega, by omega⟩
  by_cases h9 : r < 5865199
  · exact ⟨5865199, by norm_num, by norm_num, by omega, by omega⟩
  exact exists_prime_mod_six_one_large r (by omega)

-- Part 3: Main theorem

theorem wishpool_solution : wishpool_target_prop := by
  intro r
  change (∃ n : ℕ, 3 ≤ n ∧ aSeq n = r ∧ ∀ j : ℕ, 3 ≤ j → j < n → aSeq j < r) ↔
    7 < r ∧ Nat.Prime r ∧ r % 6 = 1
  constructor
  · rintro ⟨n, hn, han, hrec⟩
    have ha3 : aSeq 3 = 13 := aSeq_eq_of_prime 3 (by omega) (by norm_num)
    have hr13 : 13 ≤ r := by
      by_cases hn3 : n = 3
      · subst hn3; omega
      · have hlt := hrec 3 (by omega) (by omega)
        omega
    have hrprime : Nat.Prime r := by
      rcases aSeq_one_or_prime n hn with h1 | hp
      · omega
      · rwa [han] at hp
    refine ⟨by omega, hrprime, ?_⟩
    by_contra hmod1
    have hmod5 : r % 6 = 5 := by
      have h2 : ¬ (2 ∣ r) := by
        intro hd; rcases hrprime.eq_one_or_self_of_dvd 2 hd with h | h <;> omega
      have h3 : ¬ (3 ∣ r) := by
        intro hd; rcases hrprime.eq_one_or_self_of_dvd 3 hd with h | h <;> omega
      omega
    obtain ⟨c, hc⟩ := aSeq_dvd n hn
    rw [han] at hc
    have hc5 : 5 ≤ c := by
      have hm1 : (r * c) % 6 = 1 := by omega
      rw [Nat.mul_mod, hmod5] at hm1
      have : c % 6 = 5 := by omega
      omega
    have h5r : 5 * r ≤ 6 * n - 5 := by nlinarith
    obtain ⟨p, hp, hp6, hrp, hp5r⟩ := exists_prime_mod_six_one r hr13
    set j := (p + 5) / 6
    have hp_eq : 6 * j - 5 = p := by omega
    have hj3 : 3 ≤ j := by omega
    have hjn : j < n := by omega
    have haj : aSeq j = p := by
      rw [← hp_eq]
      exact aSeq_eq_of_prime j hj3 (hp_eq.symm ▸ hp)
    have hlt := hrec j hj3 hjn
    omega
  · rintro ⟨hr7, hrprime, hr6⟩
    set n := (r + 5) / 6
    have hr_eq : 6 * n - 5 = r := by omega
    have hn3 : 3 ≤ n := by omega
    refine ⟨n, hn3, ?_, ?_⟩
    · rw [← hr_eq]
      exact aSeq_eq_of_prime n hn3 (hr_eq.symm ▸ hrprime)
    · intro j hj3 hjn
      have hle := aSeq_le j hj3
      omega
