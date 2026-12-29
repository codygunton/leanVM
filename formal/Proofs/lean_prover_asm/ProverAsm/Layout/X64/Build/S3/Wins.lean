module

public import ProverAsm.Layout.X64.Build.T.Base
public import ProverAsm.Layout.X64.Build.S3.Cuts
public import ProverAsm.Model.Witness.Columns.BuildWindows
public import ProverX64V3Clmul.Mle.EqEval.Facts
public import ProverAsm.Bus.X64.LayoutTables.Pair.Frame
public import Elf.X64.Sym.LoadBytes
import Mathlib.Tactic.SplitIfs

/-!
# The windows that S3 hands out (x86-64)

- `winsV`: the model's windows with the `KECCAK` words' redirected and `q_keccak`'s taken; `winsK`: its first `k`
  spare
slots handed out too. After all of them they are `build`'s (`winsK_all`).
- `carve_win`: a window of `split_stack` is empty or lies in the stack `q`.
- `winsAt_of`: the windows in memory from each column's two words; `leaf_word`: a word of a region after a walk.
-/

namespace ProverAsm.Layout.X64.Build.S3

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Model.Witness.Columns LeanVM.Protocol.Verifier LeanVM.Parameters

public section

/-! ## The model's windows -/

/-- `build`'s windows with the `KECCAK` words' redirected and `q_keccak`'s taken. -/
@[expose] def winsV (steps : Nat) (wins : Array Win) : Array Win := (virtualWindows wins steps).set! qkeccak Win.empty

/-- The first `k` spare slots of `q_keccak`'s window `qk` handed out. -/
@[expose] def winsK (steps : Nat) (qk : Win) (wins : Array Win) (k : Nat) : Array Win :=
  Nat.fold k (fun j _ w ↦ w.set! (keccakBase + spareLocal j) ⟨qk.buf, qk.off + qkeccakSlots * steps + j * steps, steps⟩)
      wins

/-- The spare slots. -/
@[expose] def nSp (steps : Nat) (qk : Win) : Nat := (qk.len - qkeccakSlots * steps) / steps

theorem winsK_all (steps : Nat) (qk : Win) (wins : Array Win) : winsK steps qk wins (nSp steps qk) = spareWindows wins
    qk steps := rfl

theorem winsK_succ (steps : Nat) (qk : Win) (wins : Array Win) (k : Nat) :
    winsK steps qk wins (k + 1) = (winsK steps qk wins k).set! (col3 k) ⟨qk.buf, qk.off + qkeccakSlots * steps + k *
        steps, steps⟩ := by
  have : keccakBase + spareLocal k = col3 k := by
    unfold spareLocal col3
    rw [keccakBase_eq, keccakIn_eq, show keccakCnt = 106 by decide]
    split <;> omega
  unfold winsK
  rw [Nat.fold_succ, this]

theorem winsK_size (steps : Nat) (qk : Win) (wins : Array Win) (k : Nat) : (winsK steps qk wins k).size = wins.size :=
  size_fold_set _ _ _ _

theorem winsV_size (steps : Nat) (wins : Array Win) : (winsV steps wins).size = wins.size := by
  unfold winsV
  rw [Array.size_set!, virtualWindows_eq, size_fold_set, size_fold_set]

theorem getD_set {wins : Array Win} {i c : Nat} (hi : i < wins.size) (w : Win) :
    (wins.set! i w).getD c Win.empty = if c = i then w else wins.getD c Win.empty := by
  simp only [Array.set!_eq_setIfInBounds, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds]
  by_cases hc : i = c
  · subst hc; simp [hi]
  · simp [hc, Ne.symm hc]

/-- **The redirected windows**, column by column. -/
theorem winsV_getD (steps : Nat) (wins : Array Win) (hs : wins.size = 210) (c : Nat) :
    (winsV steps wins).getD c Win.empty = if c = 5 then Win.empty else if 116 ≤ c ∧ c < 152 then ⟨.word (c - 116), 0,
    steps⟩
      else if 152 ≤ c ∧ c < 179 then ⟨.input (c - 152), 0, steps⟩ else wins.getD c Win.empty := by
  unfold winsV
  rw [virtualWindows_eq, getD_set (by rw [size_fold_set, size_fold_set, hs]; decide),
    getD_fold_set_add keccakInputWords 152 27 keccakInputWords_eq _ _ (by rw [size_fold_set]; omega),
    getD_fold_set_add keccakOutputWords 116 36 keccakOutputWords_eq _ _ (by omega)]
  have h5 : qkeccak = 5 := rfl
  rw [h5]
  split_ifs <;> first | rfl | omega

/-- **A window of `split_stack`** is empty or in the stack. -/
theorem carve_win {n : Nat} : ∀ {l : List (Nat × Placement)} {wins wins' : Array Win} {p p' : Nat}, carve n l wins p =
    some (wins', p') →
    (∀ c, (wins.getD c Win.empty).buf = .stack ∧ (wins.getD c Win.empty).off + (wins.getD c Win.empty).len ≤ n) →
    ∀ c, (wins'.getD c Win.empty).buf = .stack ∧ (wins'.getD c Win.empty).off + (wins'.getD c Win.empty).len ≤ n
  | [], _, _, _, _, h, hw => by obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h); exact hw
  | (i, q) :: l, wins, wins', p, p', h, hw => by
    unfold carve at h
    split at h
    · rename_i hc
      refine carve_win h fun c ↦ ?_
      by_cases hi : i < wins.size
      · rw [getD_set hi]
        split
        · exact ⟨rfl, hc.2⟩
        · exact hw c
      · have : wins.set! i ⟨.stack, p, 2 ^ q.variableCount⟩ = wins := by
          rw [Array.set!_eq_setIfInBounds, Array.setIfInBounds_eq_of_size_le (by omega)]
        rw [this]
        exact hw c
    · cases h

/-- `q_keccak`'s window lies in the stack. -/
theorem split_win {b b' : Bufs} {pl : List (Option Placement)} {wins : Array Win} (h : splitStack b pl = some
    (b', wins)) (c : Nat) :
    (wins.getD c Win.empty).buf = .stack ∧ (wins.getD c Win.empty).off + (wins.getD c Win.empty).len ≤ b.q.size := by
  unfold splitStack at h
  split at h
  · rename_i w p hc
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    refine carve_win hc (fun c ↦ ?_) c
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]
    split <;> exact ⟨rfl, Nat.zero_le _⟩
  · cases h

/-- `carve` keeps the windows of the columns that it does not place. -/
theorem carve_other {n c : Nat} : ∀ {l : List (Nat × Placement)} {wins wins' : Array Win} {p p' : Nat}, carve n l wins p
    =
    some (wins', p') → (∀ q, (c, q) ∉ l) → wins'.getD c Win.empty = wins.getD c Win.empty
  | [], _, _, _, _, h, _ => by obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h); rfl
  | (i, q) :: l, wins, wins', p, p', h, hn => by
    unfold carve at h
    split at h
    · rw [carve_other h fun q' hq ↦ hn q' (List.mem_cons_of_mem _ hq), Array.set!_eq_setIfInBounds,
        Array.getD_eq_getD_getElem?, Array.getD_eq_getD_getElem?, Array.getElem?_setIfInBounds_ne]
      rintro rfl
      exact hn q List.mem_cons_self
    · cases h

/-- **A placed column's window is as long as its placement says.** -/
theorem carve_placed {n c v : Nat} : ∀ {l : List (Nat × Placement)} {wins wins' : Array Win} {p p' : Nat}, carve n l
    wins p =
    some (wins', p') → c < wins.size → (∃ q, (c, q) ∈ l) → (∀ q, (c, q) ∈ l → q.variableCount = v) →
    (wins'.getD c Win.empty).len = 2 ^ v
  | [], _, _, _, _, _, _, hq, _ => by obtain ⟨_, hq⟩ := hq; cases hq
  | (i, q) :: l, wins, wins', p, p', h, hc, hq, hv => by
    unfold carve at h
    split at h
    · by_cases hl : ∃ q', (c, q') ∈ l
      · exact carve_placed h (by simpa using hc) hl fun q' hq' ↦ hv q' (List.mem_cons_of_mem _ hq')
      · obtain ⟨q', hq'⟩ := hq
        rcases List.mem_cons.1 hq' with he | he
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
          rw [carve_other h fun q'' hq'' ↦ hl ⟨q'', hq''⟩, getD_set hc, ite_eq_left_of_eq_true _ _ (eq_true rfl),
            ← hv _ List.mem_cons_self]
        · exact absurd ⟨q', he⟩ hl
    · cases h

/-- **A column's window** as `split_stack` leaves it, `2^variables` long. -/
theorem split_len {b b' : Bufs} {pl : List (Option Placement)} {wins : Array Win} (h : splitStack b pl = some
    (b', wins)) {c : Nat} {q : Placement} (hq : pl.getD c none = some q) :
    (wins.getD c Win.empty).len = 2 ^ q.variableCount := by
  have hc : c < pl.length := by
    by_contra hx
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hx)] at hq
    cases hq
  have hm : ∀ q', (c, q') ∈ placedOrder pl ↔ pl.getD c none = some q' := fun q' ↦ by
    unfold placedOrder
    rw [List.mem_mergeSort, List.mem_filterMap]
    constructor
    · rintro ⟨⟨p, i⟩, h1, h2⟩
      obtain ⟨-, h3, h4⟩ := List.mem_zipIdx h1
      cases p with
      | none => cases h2
      | some p =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h2)
        simp only [Nat.sub_zero, Nat.zero_add] at h3 h4
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h3, ← h4]
        rfl
    · intro hp
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc, Option.getD_some] at hp
      exact ⟨(some q', c), List.mem_iff_getElem.2 ⟨c, by simpa using hc, by simp [hp]⟩, rfl⟩
  unfold splitStack at h
  split at h
  · rename_i w p hcv
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact carve_placed hcv (by simpa using hc) ⟨q, (hm q).2 hq⟩ fun q' hq' ↦
      congrArg _ (Option.some.inj (((hm q').1 hq').symm.trans hq))
  · cases h

/-- `split_stack` keeps the stack's length. -/
theorem split_size {n steps : Nat} {b' : Bufs} {pl : List (Option Placement)} {wins : Array Win}
    (h : splitStack (bufs0 n steps) pl = some (b', wins)) :
    b'.q.size = n := by
  unfold splitStack at h
  split at h
  · rename_i w p hc
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    have hst := (zeroTail_stage (T := fun _ _ ↦ 0) (bufs0 n steps) p fun _ _ _ ↦ rfl).1
    exact (hst.len .stack).trans (Array.size_replicate (n := n) (v := none))
  · cases h

/-- `split_stack` keeps the words' buffers' lengths. -/
theorem split_words {n steps : Nat} {b' : Bufs} {pl : List (Option Placement)} {wins : Array Win}
    (h : splitStack (bufs0 n steps) pl = some (b', wins)) : b'.words.size = 36 ∧ ∀ w < 36, (b'.words.getD w #[]).size =
    steps := by
  unfold splitStack at h
  split at h
  · rename_i w p hc
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    have hst := (zeroTail_stage (T := fun _ _ ↦ 0) (bufs0 n steps) p fun _ _ _ ↦ rfl).1
    refine ⟨hst.sizes.1.trans ?_, fun w hw ↦ (hst.len (.word w)).trans ?_⟩
    · simp only [bufs0, Array.size_replicate]; decide
    · show ((bufs0 n steps).words.getD w #[]).size = steps
      have : w < keccakOutputWords := Nat.lt_of_lt_of_eq hw (by decide)
      simp [bufs0, Array.getD_eq_getD_getElem?, this]
  · cases h

/-! ## Numbers -/

/-- `x & -2^k` rounds down to a multiple of `2^k`. -/
theorem and_neg_pow (x : BitVec 64) {k : Nat} (hk : k < 64) :
    (x &&& (0#64 - BitVec.ofNat 64 (2 ^ k))).toNat = x.toNat / 2 ^ k * 2 ^ k := by
  have hp : 2 ^ k < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hk
  have hp0 := Nat.two_pow_pos k
  have e : (0#64 - BitVec.ofNat 64 (2 ^ k)).toNat = (2 ^ (64 - k) - 1) <<< k := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp, Nat.shiftLeft_eq, Nat.sub_mul,
        ← Nat.pow_add,
      show 64 - k + k = 64 by omega]
    omega
  rw [BitVec.toNat_and, e, ← Nat.shiftRight_eq_div_pow, ← Nat.shiftLeft_eq]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft, Nat.testBit_shiftRight,
      Nat.testBit_two_pow_sub_one]
  by_cases h6 : k ≤ i
  · by_cases h64 : i < 64
    · simp [h6, show i - k < 64 - k by omega, show k + (i - k) = i by omega]
    · have : x.toNat.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by
        decide) (by omega)))
      simp [h6, this, show ¬ i - k < 64 - k by omega, show k + (i - k) = i by omega]
  · simp [h6]

/-- **Five blocks of `2^62` bytes or more** that do not wrap around are not pairwise apart. -/
theorem five_blocks {bs : List (BitVec 64 × Nat)} (hl : 5 ≤ bs.length) (hb : ∀ x ∈ bs, 2 ^ 62 ≤ x.2 ∧ NoWrap x.1 x.2)
    (hap : bs.Pairwise BlockApart) : False := by
  have hq : ∀ i : Fin 5, bs[i.val].1.toNat / 2 ^ 62 < 4 := fun i ↦ by
    obtain ⟨h1, h2⟩ := hb _ (List.getElem_mem (show i.val < bs.length by omega))
    unfold NoWrap at h2
    omega
  obtain ⟨i, j, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin 5 ↦
      (⟨bs[i.val].1.toNat / 2 ^ 62, hq i⟩ : Fin 4)) (by simp)
  have he : bs[i.val].1.toNat / 2 ^ 62 = bs[j.val].1.toNat / 2 ^ 62 := congrArg Fin.val he
  have key : ∀ {i j : Fin 5}, i.val < j.val → bs[i.val].1.toNat / 2 ^ 62 = bs[j.val].1.toNat / 2 ^ 62 → False :=
      fun {i j} hlt he ↦ by
    obtain ⟨h1, h2⟩ := hb _ (List.getElem_mem (show i.val < bs.length by omega))
    obtain ⟨h3, h4⟩ := hb _ (List.getElem_mem (show j.val < bs.length by omega))
    have ha := List.pairwise_iff_getElem.1 hap i.val j.val (by omega) (by omega) hlt
    unfold NoWrap at h2 h4
    generalize bs[i.val] = x at *
    generalize bs[j.val] = y at *
    rcases Nat.le_total x.1.toNat y.1.toNat with h | h
    · exact ha y.1 ((Sym.inRange_iff h2).2 (by omega)) ((Sym.inRange_iff h4).2 (by omega))
    · exact ha x.1 ((Sym.inRange_iff h2).2 (by omega)) ((Sym.inRange_iff h4).2 (by omega))
  rcases Nat.lt_or_gt_of_ne (fun h ↦ hne (Fin.ext h)) with h | h
  · exact key h he
  · exact key h he.symm

/-! ## The windows in memory -/

section
variable [Kraken.Labels]

omit [Kraken.Labels] in
/-- **The windows in memory** from each column's two words. -/
theorem winsAt_of {d : DataMem} {wa : BitVec 64} {ba : BufAddrs} {wins : Array Win} (hs : wins.size = nCols)
    (h : ∀ c < nCols, ∃ p n : BitVec 64, WordAt d (wa + BitVec.ofNat 64 (16 * c)) 8 p.toNat ∧
    WordAt d (wa + BitVec.ofNat 64 (16 * c + 8)) 8 n.toNat ∧
      n.toNat = (wins.getD c Win.empty).len ∧
      ((wins.getD c Win.empty).len ≠ 0 → p = ba.at (wins.getD c Win.empty).buf + BitVec.ofNat 64
          (8 * (wins.getD c Win.empty).off))) :
    WinsAt d wa ba wins := by
  refine ⟨hs, fun c hc ↦ ?_⟩
  obtain ⟨p, n, h1, h2, h3, h4⟩ := h c (by rw [← hs]; exact hc)
  have e : wins.getD c Win.empty = wins[c] := by simp [Array.getD_eq_getD_getElem?, hc]
  rw [e] at h3 h4
  refine ⟨?_, fun hl ↦ ?_⟩
  · rw [← h3]
    exact ProverAsm.Bus.X64.usizeAt_of_wordAt h2 n.isLt
  · rw [← h4 hl]
    exact ProverAsm.Bus.X64.usizeAt_of_wordAt h1 p.isLt

omit [Kraken.Labels] in
/-- A column's two words, from the windows in memory. -/
theorem WinsAt.get {d : DataMem} {wa : BitVec 64} {ba : BufAddrs} {wins : Array Win} (h : WinsAt d wa ba wins) {c : Nat}
    (hc : c < nCols) :
    WordAt d (wa + BitVec.ofNat 64 (16 * c + 8)) 8 (wins.getD c Win.empty).len ∧ (wins.getD c Win.empty).len < 2 ^ 64 ∧
      ((wins.getD c Win.empty).len ≠ 0 →
        WordAt d (wa + BitVec.ofNat 64 (16 * c)) 8 (ba.at (wins.getD c Win.empty).buf + BitVec.ofNat 64
            (8 * (wins.getD c Win.empty).off)).toNat) := by
  have hc' : c < wins.size := by rw [h.1]; exact hc
  have e : wins.getD c Win.empty = wins[c] := by simp [Array.getD_eq_getD_getElem?, hc']
  rw [e]
  obtain ⟨h1, h2⟩ := h.2 c hc'
  exact ⟨ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt h1, h1.1, fun hl ↦
      ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt (h2 hl)⟩

/-! ## A word after a walk -/

variable {E : Env} {S : SState} {m : MachineData}

theorem join_eval (x : Sym) : (join x).eval E = x.eval E := by
  unfold join
  split
  · rename_i x y
    split
    · rename_i h
      subst h
      show x.eval E = BinOp.apply .or .W64 (UnOp.apply .trunc .W32 (x.eval E)) (BinOp.apply .shl .W64
          (BinOp.apply .shr .W64 (x.eval E)
        (BitVec.ofNat 64 32)) (BitVec.ofNat 64 32))
      generalize x.eval E = v
      have hs : shiftCount .W64 (BitVec.ofNat 64 32) = 32 := by decide
      simp only [BinOp.apply, UnOp.apply, low, ext, Width.bits, hs, BitVec.setWidth_eq]
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      by_cases h : i < 32
      · simp [h, hi]
      · simp [h, hi, show 32 + (i - 32) = i by omega]
    · rfl
  · rfl

/-- **A word of a region after a walk.** -/
theorem leaf_word (hm : Match E S m) (hwf : E.WFRo) {r o : Nat} {b : BitVec 64} {sz : Nat} (hb : E.regions[r]? = some
    (b, sz)) (ho : o + 8 ≤ sz) :
    WordAt m.dmem (b + BitVec.ofNat 64 o) 8 ((wordS S r o).eval E).toNat := by
  unfold wordS
  rw [join_eval]
  have := (hm.loadSym_ro hwf hb ho (Nat.le_refl 8)).1
  exact wordAt_of_digits (BitVec.isLt _) fun i hi ↦ by rw [get?_of_loadInt this hi, Nat.pow_mul]

end

end

end ProverAsm.Layout.X64.Build.S3
