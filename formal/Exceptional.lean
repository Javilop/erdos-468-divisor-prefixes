import Init

/-!
Two finite arithmetic steps in the random deletion argument.
All counting is deterministic. The hypotheses allow composite moduli
and frequencies sharing a common factor with the modulus.
-/

namespace Exceptional

private theorem coprime_prod {s : Nat} {S : List Nat}
    (h : ∀ t ∈ S, Nat.Coprime s t) : Nat.Coprime s S.prod := by
  induction S with
  | nil => exact Nat.coprime_one_right s
  | cons t S ih =>
    rw [List.prod_cons]
    exact (h t (by simp)).mul_right (ih fun q hq => h q (List.mem_cons_of_mem _ hq))

private theorem prod_divides {n : Nat} {S : List Nat} (pair : S.Pairwise Nat.Coprime)
    (div : ∀ s ∈ S, s ∣ n) : S.prod ∣ n := by
  induction S with
  | nil => exact Nat.one_dvd n
  | cons s S ih =>
    obtain ⟨hs, hS⟩ := List.pairwise_cons.mp pair
    rw [List.prod_cons]
    exact (coprime_prod hs).mul_dvd_of_dvd_of_dvd (div s (by simp))
      (ih hS fun q hq => div q (List.mem_cons_of_mem _ hq))

private theorem prod_lower {D : Nat} {S : List Nat} (lower : ∀ s ∈ S, D ≤ s) :
    D ^ S.length ≤ S.prod := by
  induction S with
  | nil => simp
  | cons s S ih =>
    rw [List.length_cons, Nat.pow_succ, Nat.mul_comm, List.prod_cons]
    exact Nat.mul_le_mul (lower s (by simp)) (ih fun q hq => lower q (List.mem_cons_of_mem _ hq))

private theorem split_length (f : Nat → Bool) (S : List Nat) :
    (S.filter f).length + (S.filter (fun s => !f s)).length = S.length := by
  induction S with
  | nil => rfl
  | cons s S ih =>
    cases h : f s <;> simp [h] <;> omega

/-- Each positive integer below D^(C+1) has at most C pairwise coprime
divisors at least D. The list of covering integers may have repeats. -/
theorem divisor_cover {S N : List Nat} {C D : Nat}
    (pair : S.Pairwise Nat.Coprime) (lower : ∀ s ∈ S, D ≤ s) (hD : 0 < D)
    (size : ∀ n ∈ N, 0 < n ∧ n < D ^ (C + 1))
    (cover : ∀ s ∈ S, ∃ n ∈ N, s ∣ n) : S.length ≤ C * N.length := by
  induction N generalizing S with
  | nil =>
    cases S with
    | nil => simp
    | cons s _ => obtain ⟨_, hm, _⟩ := cover s (by simp); simp at hm
  | cons n N ih =>
    let f := fun s : Nat => decide (s ∣ n)
    let g := fun s : Nat => !f s
    have first : (S.filter f).length ≤ C := by
      obtain ⟨pos, lt⟩ := size n (by simp)
      have hd : (S.filter f).prod ∣ n := prod_divides (pair.filter f) fun s hs =>
        of_decide_eq_true (List.mem_filter.mp hs).2
      have hl := prod_lower (D := D) (S := S.filter f) fun s hs =>
        lower s (List.mem_filter.mp hs).1
      by_cases good : (S.filter f).length ≤ C
      · exact good
      have ge := Nat.pow_le_pow_right hD (by omega : C + 1 ≤ (S.filter f).length)
      exact False.elim ((Nat.not_le_of_lt lt) (Nat.le_trans ge (Nat.le_trans hl (Nat.le_of_dvd pos hd))))
    have rest : (S.filter g).length ≤ C * N.length := by
      apply ih (pair.filter g) (fun s hs => lower s (List.mem_filter.mp hs).1)
        (fun m hm => size m (List.mem_cons_of_mem _ hm))
      intro s hs
      obtain ⟨mem, no⟩ := List.mem_filter.mp hs
      obtain ⟨m, hm, dv⟩ := cover s mem
      refine ⟨m, (List.mem_cons.mp hm).resolve_left ?_, dv⟩
      intro eq
      subst m
      simp [g, f, dv] at no
    rw [List.length_cons, Nat.mul_succ, ← split_length f S]
    exact Nat.le_trans (Nat.add_le_add first rest) (Nat.le_of_eq (Nat.add_comm _ _))

private def rows (M h T : Nat) : List Nat :=
  (List.range T).map (fun t => h + M * t)

private theorem row_bounds {M h T n : Nat} (h₀ : 0 < h) (h₁ : h < M)
    (hn : n ∈ rows M h T) : 0 < n ∧ n < M * T := by
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hn
  have le := Nat.mul_le_mul_left M (show t + 1 ≤ T from List.mem_range.mp ht)
  rw [Nat.mul_succ, Nat.add_comm] at le
  exact ⟨Nat.add_pos_left h₀ _, Nat.lt_of_lt_of_le (Nat.add_lt_add_right h₁ _) le⟩

private theorem in_rows {M h T n : Nat} (hM : 0 < M) (small : n < M * T)
    (res : n % M = h) : n ∈ rows M h T := by
  apply List.mem_map.mpr
  refine ⟨n / M, List.mem_range.mpr ?_, ?_⟩
  · rw [Nat.div_lt_iff_lt_mul hM, Nat.mul_comm T]; exact small
  · rw [← res]; exact Nat.mod_add_div n M

private theorem absolute_residue {M h s : Nat} {a : Int} (h₀ : 0 < h) (h₁ : h < M)
    (res : (a * (s : Int)) % (M : Int) = (h : Int)) :
    a.natAbs * s % M = h ∨ a.natAbs * s % M = M - h := by
  by_cases pos : 0 ≤ a
  · left
    apply Int.natCast_inj.mp
    rwa [Int.natCast_emod, Int.natCast_mul, Int.natAbs_of_nonneg pos]
  · right
    have ne : (a.natAbs : Int) = -a := by
      rw [← Int.natAbs_neg a]
      exact Int.natAbs_of_nonneg (by omega)
    have e : (a.natAbs * s % M + h) % M = 0 := by
      apply Int.natCast_inj.mp
      rw [Int.natCast_emod, Int.natCast_add, Int.natCast_emod, Int.natCast_mul, ne,
        Int.neg_mul, ← res, ← Int.add_emod, Int.add_left_neg, Int.zero_emod]
      rfl
    have lt := Nat.mod_lt (a.natAbs * s) (Nat.lt_trans h₀ h₁)
    by_cases small : a.natAbs * s % M + h < M
    · rw [Nat.mod_eq_of_lt small] at e; omega
    rw [Nat.mod_eq_sub_mod (Nat.le_of_not_gt small),
      Nat.mod_eq_of_lt (by omega : a.natAbs * s % M + h - M < M)] at e
    omega

/-- Let S be any list of exceptional pairwise coprime integers in [D,K].
Each has a signed representative a of the frequency times the inverse of s,
with |a| K < M T. No inverse hypothesis is needed beyond the congruence.
Then S has at most 2 C T entries, provided M T ≤ D^(C+1). -/
theorem exceptional_count {S : List Nat} {M h K T C D : Nat}
    (h₀ : 0 < h) (h₁ : h < M) (hD : 0 < D) (size : M * T ≤ D ^ (C + 1))
    (pair : S.Pairwise Nat.Coprime) (bounds : ∀ s ∈ S, D ≤ s ∧ s ≤ K)
    (small : ∀ s ∈ S, ∃ a : Int, a.natAbs * K < M * T ∧
        (a * (s : Int)) % (M : Int) = (h : Int)) :
    S.length ≤ 2 * C * T := by
  let N := rows M h T ++ rows M (M - h) T
  have weight : C * N.length = 2 * C * T := by
    simp only [N, rows, List.length_append, List.length_map, List.length_range]
    rw [Nat.mul_add, Nat.mul_assoc 2, Nat.two_mul]
  rw [← weight]
  apply divisor_cover pair (fun s hs => (bounds s hs).1) hD
  · intro n hn
    have hn' : 0 < n ∧ n < M * T := by
      rcases List.mem_append.mp hn with hi | hi
      · exact row_bounds h₀ h₁ hi
      · exact row_bounds (by omega) (by omega) hi
    exact ⟨hn'.1, Nat.lt_of_lt_of_le hn'.2 size⟩
  · intro s hs
    obtain ⟨a, ha, res⟩ := small s hs
    have lt := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left a.natAbs (bounds s hs).2) ha
    refine ⟨a.natAbs * s, List.mem_append.mpr ?_, Nat.dvd_mul_left s a.natAbs⟩
    exact (absolute_residue h₀ h₁ res).imp (in_rows (by omega) lt) (in_rows (by omega) lt)

/-- A new prime q absent from B would enter B' at least to the second
power. In the collision identity B' v = B J this would force q² ∣ J.
The intended J here is the integer E U, independent of the factor B. -/
theorem exclude_new_factor {B B' v J q : Nat} (eq : B' * v = B * J)
    (unit : Nat.Coprime q B) (even : q ∣ B' → q ^ 2 ∣ B') (good : ¬ q ^ 2 ∣ J) :
    ¬ q ∣ B' := by
  intro h
  apply good
  apply (unit.pow_left 2).dvd_of_dvd_mul_left
  rw [← eq]
  exact Nat.dvd_mul_right_of_dvd (even h) v

/-- Allow f copies of q in the denominator-clearing factor E. If q
entered B' at exponent at least f+k, the equation would force q^k ∣ J. -/
theorem exclude_new_power {B' v E J q f k R : Nat} (hq : 0 < q)
    (eq : B' * v = E * J) (fac : E = q ^ f * R) (unit : Nat.Coprime q R)
    (gain : q ∣ B' → q ^ (f + k) ∣ B') (good : ¬ q ^ k ∣ J) : ¬ q ∣ B' := by
  intro h
  apply good
  apply (unit.pow_left k).dvd_of_dvd_mul_left
  apply Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos hq (n := f))
  rw [← Nat.pow_add, ← Nat.mul_assoc, ← fac, ← eq]
  exact Nat.dvd_mul_right_of_dvd (gain h) v

private theorem sum_powers {q d : Nat} (hq : q % d = 1) (I : List Nat) :
    (I.map fun i => q ^ i).sum % d = I.length % d := by
  induction I with
  | nil => rfl
  | cons i I ih =>
    rw [List.map_cons, List.sum_cons, Nat.add_mod, Nat.pow_mod, hq, Nat.one_pow, ih,
      Nat.mod_add_mod, Nat.add_mod_mod, List.length_cons, Nat.add_comm]

/-- If q is 1 modulo d and the geometric sum 1 + q + ... + q^a
is a product of factors congruent to 0 or 1 modulo d, a positive
exponent a must be at least d−1. -/
theorem exponent_floor {q d a : Nat} (hd : 1 < d) (hq : q % d = 1) (ha : 0 < a)
    (F : List Nat) (support : ∀ s ∈ F, s % d = 0 ∨ s % d = 1)
    (fact : ((List.range (a + 1)).map fun i => q ^ i).sum = F.prod) :
    d ≤ a + 1 := by
  have residues : ∀ G : List Nat, (∀ s ∈ G, s % d = 0 ∨ s % d = 1) →
      G.prod % d = 0 ∨ G.prod % d = 1 := by
    intro G
    induction G with
    | nil => exact fun _ => Or.inr (Nat.mod_eq_of_lt hd)
    | cons s G ih =>
      intro supp
      have tail := ih (fun t ht => supp t (List.mem_cons_of_mem _ ht))
      rw [List.prod_cons, ← Nat.mod_mul_mod s]
      rcases supp s (by simp) with hs | hs
      · simp [hs]
      · simpa only [hs, Nat.one_mul] using tail
  have h := residues F support
  rw [← fact, sum_powers hq, List.length_range] at h
  by_cases lt : a + 1 < d
  · rw [Nat.mod_eq_of_lt lt] at h
    omega
  · omega

end Exceptional
