import Mathlib

open Set Filter
open scoped Topology

namespace MixedCF

/-- A binary interval construction with positive gaps and uniform bridge bounds. -/
structure GapTree (S : Type) where
  lo : S → ℝ
  hi : S → ℝ
  next : S → Bool → S
  gap : S → ℝ
  ratio : ℝ
  positiveRatio : 0 < ratio
  ordered : ∀ s, lo s ≤ hi s
  leftBoundary : ∀ s, lo (next s false) = lo s
  rightBoundary : ∀ s, hi (next s true) = hi s
  gap_eq : ∀ s, lo (next s true) - hi (next s false) = gap s
  positiveGap : ∀ s, 0 < gap s
  nextGap : ∀ s b, gap (next s b) ≤ gap s
  bridge : ∀ s b, ratio * gap s ≤ hi (next s b) - lo (next s b)

private def GapTree.hull {S : Type} (T : GapTree S) (s : S) : Set ℝ :=
  Icc (T.lo s) (T.hi s)

private theorem GapTree.hull_next {S : Type} (T : GapTree S) (s : S) (b : Bool) :
    T.hull (T.next s b) ⊆ T.hull s := by
  have h₁ := T.ordered (T.next s false)
  have h₂ := T.ordered (T.next s true)
  rw [T.leftBoundary] at h₁
  rw [T.rightBoundary] at h₂
  have hg := T.gap_eq s
  have hp := T.positiveGap s
  rcases b with _ | _
  · intro x hx
    change T.lo (T.next s false) ≤ x ∧ x ≤ T.hi (T.next s false) at hx
    rw [T.leftBoundary] at hx
    exact ⟨hx.1, by linarith [hx.2]⟩
  · intro x hx
    change T.lo (T.next s true) ≤ x ∧ x ≤ T.hi (T.next s true) at hx
    rw [T.rightBoundary] at hx
    exact ⟨by linarith [hx.1], hx.2⟩

def GapTree.level {S : Type} (T : GapTree S) (s : S) : ℕ → Set ℝ
  | 0 => T.hull s
  | n + 1 => T.level (T.next s false) n ∪ T.level (T.next s true) n

private theorem GapTree.level_closed {S : Type} (T : GapTree S) (s : S) (n : ℕ) :
    IsClosed (T.level s n) := by
  induction n generalizing s with
  | zero => exact isClosed_Icc
  | succ n ih => exact (ih _).union (ih _)

private theorem GapTree.level_succ {S : Type} (T : GapTree S) (s : S) (n : ℕ) :
    T.level s (n + 1) ⊆ T.level s n := by
  induction n generalizing s with
  | zero => exact union_subset (T.hull_next s false) (T.hull_next s true)
  | succ n ih => exact union_subset_union (ih _) (ih _)

def GapTree.limitSet {S : Type} (T : GapTree S) (s : S) : Set ℝ :=
  ⋂ n, T.level s n

theorem GapTree.limit_next {S : Type} (T : GapTree S) (s : S) {x : ℝ}
    (hx : x ∈ T.limitSet s) : ∃ b, x ∈ T.limitSet (T.next s b) := by
  rw [GapTree.limitSet, mem_iInter] at hx
  classical
  by_cases hl : x ∈ T.limitSet (T.next s false)
  · exact ⟨false, hl⟩
  · simp only [GapTree.limitSet, mem_iInter, not_forall] at hl
    obtain ⟨i, hi⟩ := hl
    refine ⟨true, mem_iInter.mpr fun j => ?_⟩
    have hs (t : S) : Antitone (T.level t) :=
      antitone_nat_of_succ_le (T.level_succ t)
    rcases hx (max i j + 1) with hleft | hright
    · exact (hi (hs _ (le_max_left _ _) hleft)).elim
    · exact hs _ (le_max_right _ _) hright

private theorem GapTree.split_sum {S : Type} (T : GapTree S) (s : S)
    {l u z : ℝ} (hz : z ∈ Icc (T.lo s + l) (T.hi s + u))
    (hg : T.gap s ≤ u - l) :
    ∃ b, z ∈ Icc (T.lo (T.next s b) + l) (T.hi (T.next s b) + u) := by
  by_cases h : z ≤ T.hi (T.next s false) + u
  · exact ⟨false, by rw [T.leftBoundary]; exact ⟨hz.1, h⟩⟩
  · refine ⟨true, ?_⟩
    rw [T.rightBoundary]
    exact ⟨by linarith [T.gap_eq s], hz.2⟩

private def SumState {S U : Type} (A : GapTree S) (B : GapTree U) (z : ℝ) :=
  {p : S × U // z ∈ Icc (A.lo p.1 + B.lo p.2) (A.hi p.1 + B.hi p.2) ∧
    A.gap p.1 ≤ B.hi p.2 - B.lo p.2 ∧ B.gap p.2 ≤ A.hi p.1 - A.lo p.1}

private theorem sumState_step {S U : Type} (A : GapTree S) (B : GapTree U)
    {z : ℝ} (hr : 1 ≤ A.ratio * B.ratio) (p : SumState A B z) :
    ∃ q : SumState A B z,
      (∃ b, q.val.1 = A.next p.val.1 b ∧ q.val.2 = p.val.2) ∨
      (∃ b, q.val.1 = p.val.1 ∧ q.val.2 = B.next p.val.2 b) := by
  by_cases h : B.gap p.val.2 ≤ A.ratio * A.gap p.val.1
  · obtain ⟨b, hb⟩ := A.split_sum p.val.1 p.property.1 p.property.2.1
    exact ⟨⟨(A.next p.val.1 b, p.val.2), hb,
      (A.nextGap _ _).trans p.property.2.1, h.trans (A.bridge _ _)⟩, Or.inl ⟨b,rfl,rfl⟩⟩
  · have h' : A.gap p.val.1 ≤ B.ratio * B.gap p.val.2 := by
      calc
        A.gap p.val.1 = 1 * A.gap p.val.1 := by ring
        _ ≤ (A.ratio * B.ratio) * A.gap p.val.1 :=
          mul_le_mul_of_nonneg_right hr (A.positiveGap _).le
        _ = B.ratio * (A.ratio * A.gap p.val.1) := by ring
        _ ≤ B.ratio * B.gap p.val.2 :=
          mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge h)) B.positiveRatio.le
    have hz : z ∈ Icc (B.lo p.val.2 + A.lo p.val.1) (B.hi p.val.2 + A.hi p.val.1) := by
      simpa only [add_comm] using p.property.1
    obtain ⟨b, hb⟩ := B.split_sum p.val.2 hz p.property.2.2
    have hb' : z ∈ Icc (A.lo p.val.1 + B.lo (B.next p.val.2 b))
        (A.hi p.val.1 + B.hi (B.next p.val.2 b)) := by simpa only [add_comm] using hb
    exact ⟨⟨(p.val.1, B.next p.val.2 b), hb', h'.trans (B.bridge _ _),
      (B.nextGap _ _).trans p.property.2.2⟩, Or.inr ⟨b,rfl,rfl⟩⟩

private theorem GapTree.trace_level {S : Type} (T : GapTree S) (s : ℕ → S)
    (d : ℕ → ℕ) (h0 : d 0 = 0)
    (hs : ∀ n, (s (n+1) = s n ∧ d (n+1) = d n) ∨
      ∃ b, s (n+1) = T.next (s n) b ∧ d (n+1) = d n + 1)
    (n m : ℕ) : T.level (s n) m ⊆ T.level (s 0) (d n + m) := by
  induction n generalizing m with
  | zero => simp [h0]
  | succ n ih =>
    rcases hs n with ⟨h, hd⟩ | ⟨b, h, hd⟩
    · rw [h, hd]
      exact ih m
    · rw [h, hd, Nat.add_right_comm]
      apply Subset.trans _ (ih (m+1))
      cases b
      · exact subset_union_left
      · exact subset_union_right

private theorem trace_unbounded {S U : Type} (A : GapTree S) (B : GapTree U)
    (a : ℕ → S) (b : ℕ → U) (d e : ℕ → ℕ)
    (hstep : ∀ n, (∃ w, a (n+1) = A.next (a n) w ∧ b (n+1) = b n ∧
        d (n+1) = d n + 1 ∧ e (n+1) = e n) ∨
      (∃ w, a (n+1) = a n ∧ b (n+1) = B.next (b n) w ∧
        d (n+1) = d n ∧ e (n+1) = e n + 1))
    (hfit : ∀ n, A.gap (a n) ≤ B.hi (b n) - B.lo (b n))
    (C : ℝ) (hwidth : ∀ n, (B.hi (b n) - B.lo (b n)) * ((Nat.cast (e n) : ℝ) + 1) ≤ C) :
    ∀ N, ∃ n, N ≤ d n := by
  by_contra! h
  obtain ⟨N, hN⟩ := h
  have hn : (Set.range d).Nonempty := Set.range_nonempty d
  have hb : BddAbove (Set.range d) := ⟨N, by rintro _ ⟨i, rfl⟩; exact (hN i).le⟩
  obtain ⟨i, hi⟩ := Nat.sSup_mem hn hb
  have hstable (n : ℕ) : a (i+n) = a i ∧ d (i+n) = d i ∧ e (i+n) = e i + n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rcases hstep (i+n) with ⟨_, _, _, hd, _⟩ | ⟨_, ha, _, hd, he⟩
      · have hh := le_csSup hb (Set.mem_range_self (i+n+1))
        rw [hd, ih.2.1, hi] at hh
        omega
      · rw [← Nat.add_assoc, ha, hd, he, ih.1, ih.2.1, ih.2.2]
        simp [Nat.add_assoc]
  obtain ⟨n, hn⟩ := exists_nat_gt (C / A.gap (a i))
  have hp := A.positiveGap (a i)
  have hmul := (div_lt_iff₀ hp).mp hn
  have hfit' := hfit (i+n)
  have hwidth' := hwidth (i+n)
  rw [(hstable n).1] at hfit'
  have hlen : (n : ℝ) ≤ (e (i+n) : ℝ) + 1 := by
    rw [(hstable n).2.2, Nat.cast_add]
    linarith [Nat.cast_nonneg (α := ℝ) (e i)]
  have hle := mul_le_mul hfit' hlen (Nat.cast_nonneg _) (sub_nonneg.mpr (B.ordered _))
  linarith only [hwidth', hle, hmul, mul_comm (A.gap (a i)) (n : ℝ)]

/-- Two nested interval constructions cover the sum of their root intervals when
the gaps fit initially and the product of the two bridge bounds is at least one. -/
theorem GapTree.cover {S U : Type} (A : GapTree S) (B : GapTree U)
    {s : S} {t : U} {z : ℝ} (hr : 1 ≤ A.ratio * B.ratio)
    (hz : z ∈ Icc (A.lo s + B.lo t) (A.hi s + B.hi t))
    (ha : A.gap s ≤ B.hi t - B.lo t) (hb : B.gap t ≤ A.hi s - A.lo s)
    (rankA : S → ℕ) (rankB : U → ℕ)
    (hRA : ∀ v w, rankA v < rankA (A.next v w))
    (hRB : ∀ v w, rankB v < rankB (B.next v w))
    (C D : ℝ)
    (hWA : ∀ v, (A.hi v - A.lo v) * ((rankA v : ℝ) + 1) ≤ C)
    (hWB : ∀ v, (B.hi v - B.lo v) * ((rankB v : ℝ) + 1) ≤ D) :
    ∃ x ∈ A.limitSet s, ∃ y ∈ B.limitSet t, x + y = z := by
  classical
  let p : ℕ → SumState A B z := Nat.rec ⟨(s,t),hz,ha,hb⟩
    (fun _ v => Classical.choose (sumState_step A B hr v))
  let a (n : ℕ) := (p n).val.1
  let b (n : ℕ) := (p n).val.2
  have hs (n : ℕ) :
      (∃ w, a (n+1) = A.next (a n) w ∧ b (n+1) = b n) ∨
      (∃ w, a (n+1) = a n ∧ b (n+1) = B.next (b n) w) :=
    Classical.choose_spec (sumState_step A B hr (p n))
  let d : ℕ → ℕ := Nat.rec 0 (fun n m => if a (n+1) = a n then m else m+1)
  let e : ℕ → ℕ := Nat.rec 0 (fun n m => if b (n+1) = b n then m else m+1)
  have hs' (n : ℕ) :
      (∃ w, a (n+1) = A.next (a n) w ∧ b (n+1) = b n ∧
        d (n+1) = d n + 1 ∧ e (n+1) = e n) ∨
      (∃ w, a (n+1) = a n ∧ b (n+1) = B.next (b n) w ∧
        d (n+1) = d n ∧ e (n+1) = e n + 1) := by
    rcases hs n with ⟨w, ha, hb⟩ | ⟨w, ha, hb⟩
    · have hne : a (n+1) ≠ a n := by
        rw [ha]
        exact fun h => (ne_of_gt (hRA (a n) w)) (congrArg rankA h)
      exact .inl ⟨w, ha, hb, ite_eq_right hne, ite_eq_left hb⟩
    · have hne : b (n+1) ≠ b n := by
        rw [hb]
        exact fun h => (ne_of_gt (hRB (b n) w)) (congrArg rankB h)
      exact .inr ⟨w, ha, hb, ite_eq_left ha, ite_eq_right hne⟩
  have hsideA n : (a (n+1) = a n ∧ d (n+1) = d n) ∨
      ∃ w, a (n+1) = A.next (a n) w ∧ d (n+1) = d n + 1 := by
    rcases hs' n with ⟨w, h, _, hd, _⟩ | ⟨_, h, _, hd, _⟩
    · exact .inr ⟨w, h, hd⟩
    · exact .inl ⟨h, hd⟩
  have hsideB n : (b (n+1) = b n ∧ e (n+1) = e n) ∨
      ∃ w, b (n+1) = B.next (b n) w ∧ e (n+1) = e n + 1 := by
    rcases hs' n with ⟨_, _, h, _, hd⟩ | ⟨w, _, h, _, hd⟩
    · exact .inl ⟨h, hd⟩
    · exact .inr ⟨w, h, hd⟩
  have rank_le {V : Type} (T : GapTree V) (f : ℕ → V) (c : ℕ → ℕ) (R : V → ℕ)
      (h0 : c 0 = 0) (hr : ∀ v w, R v < R (T.next v w))
      (hf : ∀ n, (f (n+1) = f n ∧ c (n+1) = c n) ∨
        ∃ w, f (n+1) = T.next (f n) w ∧ c (n+1) = c n + 1) (n : ℕ) :
      c n ≤ R (f n) := by
    induction n with
    | zero => simp [h0]
    | succ n ih =>
      rcases hf n with ⟨h, hc⟩ | ⟨w, h, hc⟩
      · simpa only [h,hc] using ih
      · rw [h,hc]
        exact Nat.lt_of_le_of_lt ih (hr _ _)
  have hwA (n : ℕ) : (A.hi (a n) - A.lo (a n)) * ((Nat.cast (d n) : ℝ)+1) ≤ C := by
    have h := rank_le A a d rankA rfl hRA hsideA n
    have hc : (Nat.cast (d n) : ℝ) ≤ Nat.cast (rankA (a n)) := by exact_mod_cast h
    exact (mul_le_mul_of_nonneg_left (add_le_add_left hc 1)
      (sub_nonneg.mpr (A.ordered _))).trans (hWA _)
  have hwB (n : ℕ) : (B.hi (b n) - B.lo (b n)) * ((Nat.cast (e n) : ℝ)+1) ≤ D := by
    have h := rank_le B b e rankB rfl hRB hsideB n
    have hc : (Nat.cast (e n) : ℝ) ≤ Nat.cast (rankB (b n)) := by exact_mod_cast h
    exact (mul_le_mul_of_nonneg_left (add_le_add_left hc 1)
      (sub_nonneg.mpr (B.ordered _))).trans (hWB _)
  have huA := trace_unbounded A B a b d e hs' (fun n => (p n).property.2.1) D hwB
  have hs'' n :
      (∃ w, b (n+1) = B.next (b n) w ∧ a (n+1) = a n ∧
        e (n+1) = e n + 1 ∧ d (n+1) = d n) ∨
      (∃ w, b (n+1) = b n ∧ a (n+1) = A.next (a n) w ∧
        e (n+1) = e n ∧ d (n+1) = d n + 1) := by
    rcases hs' n with ⟨w, h₁, h₂, h₃, h₄⟩ | ⟨w, h₁, h₂, h₃, h₄⟩
    · exact .inr ⟨w,h₂,h₁,h₄,h₃⟩
    · exact .inl ⟨w,h₂,h₁,h₄,h₃⟩
  have huB := trace_unbounded B A b a e d hs'' (fun n => (p n).property.2.2) C hwA
  have hd : Monotone d := monotone_nat_of_le_succ fun n => by
    rcases hsideA n with ⟨_, h⟩ | ⟨_, _, h⟩ <;> omega
  have he : Monotone e := monotone_nat_of_le_succ fun n => by
    rcases hsideB n with ⟨_, h⟩ | ⟨_, _, h⟩ <;> omega
  let E : Set (ℝ × ℝ) := {v | v.1 + v.2 = z}
  have hE : IsClosed E := isClosed_eq (continuous_fst.add continuous_snd) continuous_const
  let K (n : ℕ) := (A.level s n ×ˢ B.level t n) ∩ E
  have hKclosed n : IsClosed (K n) := ((A.level_closed _ _).prod (B.level_closed _ _)).inter hE
  have hK0 : IsCompact (K 0) := (isCompact_Icc.prod isCompact_Icc).inter_right hE
  have hKn (n : ℕ) : (K n).Nonempty := by
    obtain ⟨i, hi⟩ := huA n
    obtain ⟨j, hj⟩ := huB n
    let m := max i j
    have h0A : a 0 = s := rfl
    have h0B : b 0 = t := rfl
    have hA : A.hull (a m) ⊆ A.level s n :=
      ((by simpa only [GapTree.level, h0A, Nat.add_zero] using A.trace_level a d rfl hsideA m 0 :
        A.hull (a m) ⊆ A.level s (d m))).trans
        ((antitone_nat_of_succ_le (A.level_succ s)) (hi.trans (hd (le_max_left i j))))
    have hB : B.hull (b m) ⊆ B.level t n :=
      ((by simpa only [GapTree.level, h0B, Nat.add_zero] using B.trace_level b e rfl hsideB m 0 :
        B.hull (b m) ⊆ B.level t (e m))).trans
        ((antitone_nat_of_succ_le (B.level_succ t)) (hj.trans (he (le_max_right i j))))
    have hz' : z ∈ Icc (A.lo (a m)+B.lo (b m)) (A.hi (a m)+B.hi (b m)) :=
      (p m).property.1
    let x := max (A.lo (a m)) (z - B.hi (b m))
    have hx : x ∈ A.hull (a m) :=
      ⟨le_max_left _ _, max_le (A.ordered _) (by linarith [hz'.2])⟩
    have hy : z-x ∈ B.hull (b m) := by
      refine ⟨?_, by linarith [le_max_right (A.lo (a m)) (z - B.hi (b m))]⟩
      have h : x ≤ z - B.lo (b m) :=
        max_le (by linarith [hz'.1]) (by linarith [B.ordered (b m)])
      linarith
    exact ⟨(x,z-x), ⟨⟨hA hx,hB hy⟩, by change x+(z-x)=z; ring⟩⟩
  obtain ⟨v, hv⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
    (fun n => inter_subset_inter (prod_mono (A.level_succ s n) (B.level_succ t n)) Subset.rfl)
    hKn hK0 hKclosed
  have hv' := mem_iInter.mp hv
  exact ⟨v.1, mem_iInter.mpr fun n => (hv' n).1.1,
    v.2, mem_iInter.mpr fun n => (hv' n).1.2, (hv' 0).2⟩

theorem GapTree.limit_nonempty {S : Type} (T : GapTree S) (s : S) :
    (T.limitSet s).Nonempty := by
  have hn (s : S) (n : ℕ) : (T.level s n).Nonempty := by
    induction n generalizing s with
    | zero => exact ⟨T.lo s, le_rfl, T.ordered _⟩
    | succ n ih =>
      obtain ⟨x,hx⟩ := ih (T.next s false)
      exact ⟨x, Or.inl hx⟩
  exact IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (T.level s)
    (T.level_succ s) (hn s) isCompact_Icc (T.level_closed s)


end MixedCF
