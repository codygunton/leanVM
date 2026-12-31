module

public import ProverX64V3Clmul.Execute.WalkMem.Callee.Spread.EraseBits
public import ProverAsm.Runtime.X64.Topology.HashSet.RehashLoop
-- The walks' states, whose registers and writes the proofs read.
import all ProverAsm.Runtime.X64.Topology.HashSet.RehashWalks

/-!
# `reserve_rehash`: a bucket is written

`at170`: the slot's control byte is written, then its mirror and the string (`178`), and the loop goes on or ends
(`Next`). `leafW` is a walk that writes into the new table's block. `loop` puts the loop together, by induction on the
full buckets left.
-/

namespace ProverAsm.Runtime.Topo.HashSet.Rehash

open NativeRustcX64 NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.Hrk ProverX64V3Clmul.Runtime
open NativeRustcX64.Sym hiding toNat_sub_of_le
open ProverAsm.Runtime.HashTable
open ProverX64V3Clmul.KeccakGkr (toNat_add_of_lt scratch_iff scratchRet_iff stackOk_mapped not_isNone_of_isSome)
open ProverX64V3Clmul.Shim.Drop.Hints (clr_lo)
open ProverX64V3Clmul.Std.MakeHasherClosure0 (code jumpTargets)

public section

/-! ## Values -/

/-- The byte a one-byte store writes. -/
theorem byte_trunc (y : BitVec 64) : byteOf (UnOp.apply .trunc .W8 y) 0 = UInt8.ofNat y.toNat := by
  apply UInt8.toNat_inj.mp
  rw [byteOf, UInt8.toNat_ofNat', UInt8.toNat_ofNat', Nat.mul_zero, Nat.pow_zero, Nat.div_one]
  simp only [UnOp.apply]
  rw [toNat_ext, toNat_low]
  exact Nat.mod_mod _ _

theorem shr57 (x : BitVec 64) : (BinOp.apply .shr .W64 x (BitVec.ofNat 64 57)).toNat = x.toNat / 2 ^ 57 := by
  rw [ProverAsm.Commit.X64.shr_toNat _ (by decide)]
  exact Nat.shiftRight_eq_div_pow _ _

theorem trunc32_lo (z : BitVec 64) : (UnOp.apply .trunc .W32 z).toNat % 2 ^ 16 = z.toNat % 2 ^ 16 := by
  simp only [UnOp.apply]
  rw [toNat_ext, toNat_low]
  simp only [Width.bits]
  omega

theorem word_lt {d : DataMem} {a : BitVec 64} {v : Nat} (h : WordAt d a 8 v) : v < 2 ^ 64 :=
  Nat.lt_of_lt_of_eq (h.2 ▸ wordOf_lt_pow d a 8) (by decide)

/-- Two ranges of one block are apart. -/
theorem apart_in {a : BitVec 64} {N o n o' n' : Nat} (h : NoWrap a N) (h1 : o + n ≤ N) (h2 : o' + n' ≤ N)
    (hn : 0 < n) (hn' : 0 < n') (hd : o + n ≤ o' ∨ o' + n' ≤ o) :
    Apart (a + BitVec.ofNat 64 o) n (a + BitVec.ofNat 64 o') n' := by
  unfold NoWrap at h
  unfold Apart
  rw [toNat_add_of_lt (by omega), toNat_add_of_lt (by omega)]
  omega

/-- Ranges of two blocks apart are apart. -/
theorem apart_sub {a a' : BitVec 64} {N N' o n o' n' : Nat} (h : NoWrap a N) (h' : NoWrap a' N')
    (hd : Apart a N a' N') (h1 : o + n ≤ N) (h2 : o' + n' ≤ N') (hn : 0 < n) (hn' : 0 < n') :
    Apart (a + BitVec.ofNat 64 o) n (a' + BitVec.ofNat 64 o') n' := by
  unfold NoWrap at h h'
  unfold Apart at hd ⊢
  rw [toNat_add_of_lt (by omega), toNat_add_of_lt (by omega)]
  omega

/-- An offset of a block is in a part of it just when the numbers say so. -/
theorem in_part {a : BitVec 64} {N o n q : Nat} (h : NoWrap a N) (h1 : o + n ≤ N) (hn : 0 < n) (hq : q < N) :
    InRange (a + BitVec.ofNat 64 o) n (a + BitVec.ofNat 64 q) ↔ o ≤ q ∧ q < o + n := by
  unfold NoWrap at h
  have e1 : (a + BitVec.ofNat 64 o).toNat = a.toNat + o := toNat_add_of_lt (by omega)
  have e2 : (a + BitVec.ofNat 64 q).toNat = a.toNat + q := toNat_add_of_lt (by omega)
  rw [Sym.inRange_iff (by omega), e1, e2]
  omega

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 σ : RtState} {ctrl : BitVec 64} {t : SetTab}
  {m0 m m1 : MachineData} {R L : List Blk} {ex : List (Nat × BitVec 64)} {d : Nat} {Ws Rs : List Blk}
  {ret : BitVec 64}

/-- **A walk that writes into blocks of the function's**, not the old table's: what stays. -/
theorem leafW (he : Ent rt S σ0 ctrl t m0) (hS : 128 ≤ S) (h : Base rt S σ0 R ctrl t m0 σ L ex 8 m)
    (hex : aboveOk 8 128 ex pu = true) (hwin : ∀ w ∈ Ws, Win S m0 m w)
    (hin : ∀ w ∈ Ws, ∀ p, InRange w.1 w.2 p → InBlks L p ∧ ¬ InBlks (setBlk ctrl t) p) {S1 : SState}
    (hm : Match (wenv 128 m0 Ws Rs m ret) S1 m1) (hk : Kept m.dmem m1.dmem) {lim : List (Nat × Nat × Nat)}
    (hs : SameOutside m.dmem m1.dmem (InLim (wenv 128 m0 Ws Rs m ret) lim)) (hl : limOk 8 (Ws.map (·.2)) lim = true)
    (hd : S1.reg .rsp = some (.ptr 0 (d : Int))) :
    Base rt S σ0 R ctrl t m0 σ L ex d m1 ∧ ∀ p, ¬ scratchRet m0 S p → (∀ w ∈ Ws, ¬ InRange w.1 w.2 p) →
      m1.dmem.get? p = m.dmem.get? p := by
  have hoff : ∀ p, ¬ scratchRet m0 S p → (∀ w ∈ Ws, ¬ InRange w.1 w.2 p) → m1.dmem.get? p = m.dmem.get? p :=
    fun p hp hw ↦ hs p fun hi ↦ by
      rcases inLim hl hi with h1 | ⟨w, hw', h1⟩
      · refine hp ?_
        have h2 := he.pre.1.1
        have h3 := he.pre.1.2.1
        rw [fr_toNat he.pre.1 hS] at h1
        rw [scratchRet_iff h2 h3]
        omega
      · exact hw w hw' ((Sym.inRange_iff (hwin w hw').2.2.1).mpr h1)
  refine ⟨⟨h.body.leaf he.wr he.pre.1 hS hwin hk hs hl (by decide) (fun _ h ↦ .inl h) fun w hw p hp ↦
    .inr (hin w hw p hp).1, h.fr.next he.pre.1 hS hwin hm hs hl hex hd rfl, fun p hp ↦ ?_⟩, hoff⟩
  refine (hoff p (h.safe he (hp.imp id .inl)) fun w hw hpw ↦ ?_).trans (h.old p hp)
  obtain ⟨h1, h2⟩ := hin w hw p hpw
  rcases hp with hp | hp
  · obtain ⟨i, hi, rfl⟩ := inRange_off hp
    exact not_zone he.out.1 he.off i hi (h.body.zone _ h1)
  · exact h2 hp

end

section
variable [Host] {rt : Runtime} {S S0 k : Nat} {σ0 σ : RtState} {ctrl : BitVec 64} {t : SetTab} {m0 : MachineData}
  {R : List Blk} {nb : BitVec 64} {b G n i : Nat} {u : SetTab} {l : List Str} {st : MachineState}

/-- **The bucket `s` of the new table gets the string of the old bucket `i`.** -/
theorem at170 (hp : NativeRustcX64.Placed code k) (he : Ent rt S σ0 ctrl t m0) (hS : 128 ≤ S)
    (h : Cur rt S σ0 R ctrl t m0 σ nb b G i u l st.data) (hpr : Pr t b st.data) {s : Nat} (hs : s ≤ b - 1)
    (hsf : ¬ u.Full s) (hdx : reg st.data .rdx = BitVec.ofNat 64 s) (hdi : reg st.data .rdi = ctrl)
    (hpc : st.pc = Host.addrOf (k + 170)) (cont : Next rt S k σ0 R ctrl t m0 nb b i) :
    Eventually (step1 Host.exe) (Goal rt S σ0 ctrl t m0) st := by
  have hble := h.room.le
  obtain ⟨x, hx, hx0⟩ := h.room.pow.four
  have hum : u.mask = b - 1 := h.mid.fill.mask_eq
  have hlens := h.lens he
  have hmask := he.mask_lt
  have hitems := he.items_eq
  have hcapm := RawTable.capOf_lt t.mask
  have hi := h.hi
  have h0 := mask_ne he hi h.hf
  have hB := h.mid.base.body
  have hl := hB.at_.2.1.2.2 _ (hB.mem_live List.mem_cons_self)
  have hlo := hB.at_.2.1.2.2 _ (hB.mem_live (old_mem (nb := nb) (b := b) he h0))
  have hap : Apart nb (25 * b + 16) (oldAt ctrl t) (25 * (t.mask + 1) + 16) := by
    have hB' := hB
    rw [he.blk h0] at hB'
    exact blk_apart hB'
  -- Where the code writes: in the new block, not in the old one.
  have hblk : ∀ o n, 0 < n → o + n ≤ 25 * b + 16 → ∀ p, InRange (nb + BitVec.ofNat 64 o) n p →
      InBlks (tabBlk nb b :: setBlk ctrl t) p ∧ ¬ InBlks (setBlk ctrl t) p := fun o n hn ho p hp ↦ by
    obtain ⟨j, hj, rfl⟩ := inRange_off hp
    rw [addr_add]
    have hin := inRange_at hl.2.1 (show o + j < 25 * b + 16 by omega)
    refine ⟨⟨_, List.mem_cons_self, hin⟩, fun hq ↦ ?_⟩
    rw [he.blk h0] at hq
    exact not_inRange_of_apart hl.2.1 hlo.2.1 hap hin (inBlks_single.mp hq)
  -- The control byte.
  have hW1 := h.new_win he (o := 24 * b + s) (n := 1) (by decide) (by omega)
  refine wstep (Ws := [(nb + BitVec.ofNat 64 (24 * b + s), 1)]) (Rs := []) (j := 0) hp w170
    (wenv_wf he.pre.1 hS (hB.stack he.pre he.ok.2.2) hW1 (List.pairwise_singleton _ _) fun _ _ _ h ↦ nomatch h) hpc (by decide +kernel)
    rfl ⟨rfl, rfl, trivial⟩ ⟨h.mid.base.fr.rsp, trivial⟩ trivial (fun _ h ↦ nomatch h)
    ⟨al0 rfl (add64.trans (by
      show reg st.data .r12 + reg st.data .rdx = _
      rw [h.r12, hdx, addr_add])), trivial⟩ trivial [(1, 0, 1)] (by decide +kernel) fun lf hlf st1 hh hk1 hs1 ↦ ?_
  rw [List.mem_singleton] at hlf
  subst hlf
  obtain ⟨hm1, -, hpc1⟩ := hh
  obtain ⟨hB1, hoff1⟩ := leafW he hS h.mid.base rfl hW1 (fun w hw ↦ by
    rw [List.mem_singleton] at hw
    subst hw
    exact hblk _ _ (Nat.succ_pos _) (by omega)) hm1 hk1 hs1 rfl rfl
  -- The registers at `178`.
  have r12 : reg st1.data .r12 = nb + BitVec.ofNat 64 (24 * b) := (hm1.regs .r12 _ rfl).trans h.r12
  have r13 : reg st1.data .r13 = BitVec.ofNat 64 i := (hm1.regs .r13 _ rfl).trans h.r13
  have rdx1 : reg st1.data .rdx = BitVec.ofNat 64 s := (hm1.regs .rdx _ rfl).trans hdx
  have rdi1 : reg st1.data .rdi = ctrl := (hm1.regs .rdi _ rfl).trans hdi
  have rsi1 : reg st1.data .rsi = BitVec.ofNat 64 (RawTable.beforeOf u.mask s) := by
    refine (hm1.regs .rsi _ rfl).trans ?_
    obtain ⟨e, he1, -⟩ := h.room.pow
    have he64 : e ≤ 64 := by
      by_contra hc
      have : 2 ^ 65 ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have := ProverX64V3Clmul.Execute.WalkMem.Spread.before_apply (i := s) (m := b - 1) (n := e) (by omega) he64
    rw [hum, ← this, ← hdx, ← hpr.1]
    rfl
  have rax1 : (reg st1.data .rax).toNat = (reg st.data .rax).toNat / 2 ^ 57 :=
    (congrArg BitVec.toNat (hm1.regs .rax _ rfl)).trans (shr57 _)
  have rcx1 : reg st1.data .rcx = BinOp.apply .and .W32 (UnOp.apply .trunc .W32 (BinOp.apply .add .W64
      (reg st.data .r14) (BitVec.ofNat 64 18446744073709551615))) (reg st.data .r14) := hm1.regs .rcx _ rfl
  have r151 : reg st1.data .r15 = BitVec.ofNat 64 (rest t (i + 1)).length := by
    refine (hm1.regs .r15 _ rfl).trans (sub64.trans ?_)
    show reg st.data .r15 - BitVec.ofNat 64 1 = _
    rw [h.r15, pred_ofNat]
  -- The byte.
  obtain ⟨c, hc⟩ : ∃ c, c = UInt8.ofNat ((reg st.data .rax).toNat / 2 ^ 57) := ⟨_, rfl⟩
  have hc7 : c.toNat < 0x80 := hc ▸ h2_full _
  have hb1 : st1.data.dmem.get? (nb + BitVec.ofNat 64 (24 * b + s)) = some c := by
    have hw := word_written hm1 (r := 1) (o := 0) (n := 1) (b := nb + BitVec.ofNat 64 (24 * b + s)) (sz := 1) rfl
      (by decide) (v := .un .trunc .W8 (.bin .shr .W64 (.reg .rax) (.lit 57))) (by decide +kernel) (by
        rw [Sym.eval]
        simp only [UnOp.apply]
        rw [toNat_ext, toNat_low]
        exact Nat.mod_lt _ (by decide))
    have := hw.bytes 0 (by decide)
    rw [show nb + BitVec.ofNat 64 (24 * b + s) + BitVec.ofNat 64 (0 + 0) = nb + BitVec.ofNat 64 (24 * b + s) from
      BitVec.add_zero _] at this
    refine this.trans (congrArg some ?_)
    rw [hc, ← shr57]
    exact byte_trunc _
  -- The mirror and the string.
  have hbef : RawTable.beforeOf u.mask s ≤ b - 1 := by
    have : RawTable.beforeOf u.mask s < u.mask + 1 := Nat.mod_lt _ (Nat.succ_pos _)
    omega
  have hmp : RawTable.mirrorPos u.mask s = RawTable.beforeOf u.mask s + 16 := rfl
  have hold1 := hB1.oldMem he h0
  have hwo := blk_win (o := 24 * (t.mask + 1 - 1 - i)) (k := 24) he hB1 (old_mem he h0) (by decide) (by omega)
  have hwm := blk_win (o := 24 * b + RawTable.mirrorPos u.mask s) (k := 1) he hB1 List.mem_cons_self (by decide)
    (by omega)
  have hwe := blk_win (o := 24 * (b - 1 - s)) (k := 24) he hB1 List.mem_cons_self (by decide) (by omega)
  have hW2 : ∀ w ∈ [((nb + BitVec.ofNat 64 (24 * b + RawTable.mirrorPos u.mask s), 1) : Blk),
      (nb + BitVec.ofNat 64 (24 * (b - 1 - s)), 24)], Win S m0 st1.data w := fun w hw ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact hwm
    · exact hwe
  have a24 : BitVec.ofInt 64 24 = BitVec.ofNat 64 24 := rfl
  refine wstep (Ws := [(nb + BitVec.ofNat 64 (24 * b + RawTable.mirrorPos u.mask s), 1),
      (nb + BitVec.ofNat 64 (24 * (b - 1 - s)), 24)])
    (Rs := [(oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1 - 1 - i)), 24)]) (j := 0) hp w178
    (wenv_wf he.pre.1 hS (hB1.body.stack he.pre he.ok.2.2) (fun r hr ↦ ?_) (List.Pairwise.cons (fun r hr ↦ ?_)
      (List.pairwise_singleton _ _)) fun w hw r hr ↦ ?_) hpc1 (by decide +kernel) rfl ⟨rfl, rfl, rfl, rfl, trivial⟩
    ⟨hB1.fr.rsp, trivial⟩ trivial (fun _ h ↦ nomatch h) ⟨?_, ?_, ?_, ?_, trivial⟩ trivial [(1, 0, 1), (2, 0, 24)]
    (by decide +kernel) fun lf hlf st2 hh hk2 hs2 ↦ ?_
  · rcases List.mem_append.mp hr with h | h
    · exact hW2 r h
    · rw [List.mem_singleton] at h
      subst h
      exact hwo
  · rw [List.mem_singleton] at hr
    subst hr
    exact apart_in hl.2.1 (by simp only; omega) (by simp only; omega) (Nat.succ_pos _) (Nat.succ_pos _) (by omega)
  · rw [List.mem_singleton] at hr
    subst hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact apart_sub hl.2.1 hlo.2.1 hap (by simp only; omega) (by simp only; omega) (Nat.succ_pos _) (Nat.succ_pos _)
    · exact apart_sub hl.2.1 hlo.2.1 hap (by simp only; omega) (by simp only; omega) (Nat.succ_pos _) (Nat.succ_pos _)
  · refine Eq.trans ?_ (congrArg (· + BitVec.ofInt 64 (-16)) (Env.base_eq (n := 1) rfl).symm)
    refine add64.trans ?_
    show reg st1.data .r12 + reg st1.data .rsi = _
    rw [r12, rsi1, show BitVec.ofInt 64 (-16) = -BitVec.ofNat 64 16 from by decide, ← BitVec.sub_eq_add_neg,
      add_sub_ofNat (by omega), addr_add]
    congr 2
  · refine Eq.trans ?_ (congrArg (· + BitVec.ofInt 64 24) (Env.base_eq (n := 24) rfl).symm)
    refine sub64.trans ?_
    rw [x24_eval (i := i) r13]
    show reg st1.data .rdi - _ = _
    rw [rdi1, a24, addr_add]
    conv => lhs; rw [ctrl_eq (ctrl := ctrl) (t := t)]
    rw [add_sub_ofNat (by omega)]
    congr 2
    omega
  · refine Eq.trans ?_ (congrArg (· + BitVec.ofInt 64 24) (Env.base_eq (n := 24) rfl).symm)
    refine sub64.trans ?_
    rw [x24_eval (i := s) rdx1]
    show reg st1.data .r12 - _ = _
    rw [r12, a24, addr_add, add_sub_ofNat (by omega)]
    congr 2
    omega
  · refine Eq.trans ?_ (congrArg (· + BitVec.ofInt 64 24) (Env.base_eq (n := 24) rfl).symm)
    refine add64.trans ?_
    rw [neg_eval, x24_eval (i := s) rdx1, ← BitVec.sub_eq_add_neg]
    show reg st1.data .r12 - _ = _
    rw [r12, a24, addr_add, add_sub_ofNat (by omega)]
    congr 2
    omega
  -- What both leaves leave: the new table with the string.
  have key : ∀ {S1 : SState}, Match (wenv 128 m0 [(nb + BitVec.ofNat 64 (24 * b + RawTable.mirrorPos u.mask s), 1),
      (nb + BitVec.ofNat 64 (24 * (b - 1 - s)), 24)] [(oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1 - 1 - i)), 24)]
      st1.data (Host.addrOf (k + 0)).toBitVec) S1 st2.data → S1.reg .rsp = some (.ptr 0 8) →
      (findWrite 1 0 S1.mem = some (.un .trunc .W8 (.reg .rax), 0)) →
      (∀ j < 8, findWrite 2 (0 + j) S1.mem = some (.load 3 0 8, j)) →
      (∀ j < 8, findWrite 2 (8 + j) S1.mem = some (.load 3 8 8, j)) →
      (∀ j < 8, findWrite 2 (16 + j) S1.mem = some (.load 3 16 8, j)) →
      Mid rt S σ0 R ctrl t m0 σ nb b (exD ctrl t m0 b) 8 (put u s (t.key i) c) (t.key i :: l) st2.data := by
    intro S1 hm hsp f1 g0 g8 g16
    obtain ⟨hB2, hoff2⟩ := leafW he hS hB1 rfl hW2 (fun w hw ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact hblk _ _ (Nat.succ_pos _) (by omega)
      · exact hblk _ _ (Nat.succ_pos _) (by omega)) hm hk2 hs2 rfl hsp
    have hlt : ∀ y : BitVec 64, y.toNat < 256 ^ 8 := fun y ↦ Nat.lt_of_lt_of_eq y.isLt (by decide)
    have safe : ∀ o < 25 * b + 16, ¬ scratchRet m0 S (nb + BitVec.ofNat 64 o) := fun o ho ↦
      h.mid.base.safe he (.inr (.inr ⟨_, List.mem_cons_self, inRange_at hl.2.1 ho⟩))
    -- The two steps' writes, by offsets of the block.
    have same1 : ∀ o < 25 * b + 16, o ≠ 24 * b + s →
        st1.data.dmem.get? (nb + BitVec.ofNat 64 o) = st.data.dmem.get? (nb + BitVec.ofNat 64 o) := fun o ho hne ↦
      hoff1 _ (safe o ho) fun w hw hq ↦ by
        rw [List.mem_singleton] at hw
        subst hw
        have := (in_part hl.2.1 (by simp only; omega) (Nat.succ_pos _) ho).mp hq
        omega
    have same2 : ∀ o < 25 * b + 16, o ≠ 24 * b + RawTable.mirrorPos u.mask s →
        ¬ (24 * (b - 1 - s) ≤ o ∧ o < 24 * (b - 1 - s) + 24) →
        st2.data.dmem.get? (nb + BitVec.ofNat 64 o) = st1.data.dmem.get? (nb + BitVec.ofNat 64 o) :=
      fun o ho hne hne2 ↦ hoff2 _ (safe o ho) fun w hw hq ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · have := (in_part hl.2.1 (by simp only; omega) (Nat.succ_pos _) ho).mp hq
          omega
        · have := (in_part hl.2.1 (by simp only; omega) (Nat.succ_pos _) ho).mp hq
          omega
    have hb2 : st2.data.dmem.get? (nb + BitVec.ofNat 64 (24 * b + RawTable.mirrorPos u.mask s)) = some c := by
      have hw := word_written hm (r := 1) (o := 0) (n := 1)
        (b := nb + BitVec.ofNat 64 (24 * b + RawTable.mirrorPos u.mask s)) (sz := 1) rfl (by decide)
        (v := .un .trunc .W8 (.reg .rax)) (fun j hj ↦ by
          obtain rfl : j = 0 := by omega
          exact f1) (by
          rw [Sym.eval]
          simp only [UnOp.apply]
          rw [toNat_ext, toNat_low]
          exact Nat.mod_lt _ (by decide))
      have := hw.bytes 0 (by decide)
      rw [show nb + BitVec.ofNat 64 (24 * b + RawTable.mirrorPos u.mask s) + BitVec.ofNat 64 (0 + 0) =
        nb + BitVec.ofNat 64 (24 * b + RawTable.mirrorPos u.mask s) from BitVec.add_zero _] at this
      refine this.trans (congrArg some ?_)
      rw [hc, ← rax1]
      exact byte_trunc _
    -- The string's words.
    obtain ⟨v0, v8, v16, vle⟩ := hold1.elems i (by omega) h.hf
    have copy : ∀ (o v : Nat), o + 8 ≤ 24 → (∀ j < 8, findWrite 2 (o + j) S1.mem = some (.load 3 o 8, j)) →
        WordAt st1.data.dmem (oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1 - 1 - i)) + BitVec.ofNat 64 o) 8 v →
        WordAt st2.data.dmem (nb + BitVec.ofNat 64 (24 * (b - 1 - s)) + BitVec.ofNat 64 o) 8 v := fun o v ho hf hv ↦ by
      have hw := word_written hm (r := 2) (o := o) (n := 8) (b := nb + BitVec.ofNat 64 (24 * (b - 1 - s))) (sz := 24)
        rfl ho hf (hlt _)
      rw [show (Sym.load 3 o 8).eval _ = BitVec.ofNat 64 v from load_word (by rw [Env.base_eq (n := 24) rfl]) hv,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (word_lt hv)] at hw
      exact hw
    have z : ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a := fun a ↦ BitVec.add_zero a
    have c0 := copy 0 _ (by decide) g0 (by rw [z]; exact v0)
    rw [z] at c0
    refine ⟨hB2, h.mid.mem.put h.mid.fill.shape (by omega) (by omega) (fun j hj hjs ↦ ?_)
      ⟨c0, copy 8 _ (by decide) g8 v8, copy 16 _ (by decide) g16 v16, vle⟩ (fun o ho h1 h2 h3 ↦
        (same2 o ho h3 h1).trans (same1 o ho h2)), h.mid.fill.put hs hsf hc7⟩
    by_cases hjm : j = RawTable.mirrorPos u.mask s
    · rw [hjm]
      exact hb2
    · obtain rfl := hjs.resolve_right hjm
      exact (same2 _ (by omega) (by omega) (by omega)).trans hb1
  have hall : (t.key i :: l ++ (rest t (i + 1)).map t.key).Perm (setStrs t) := List.perm_middle.symm.trans h.all
  have hlen64 : (rest t (i + 1)).length < 2 ^ 64 := by omega
  have h15 : (reg st1.data .r15).toNat = (rest t (i + 1)).length := by
    rw [r151, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64]
  rcases List.mem_cons.mp hlf with rfl | hlf
  · -- More buckets.
    obtain ⟨hm, hc2, hpc2⟩ := hh
    have hne : reg st1.data .r15 ≠ 0 := ne64 (not_true hc2.1)
    have hM2 := key hm rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    obtain ⟨⟨c0, hx0'⟩, hnz, hctz⟩ := h.r14
    obtain ⟨j, hj, hj16, -, -, -⟩ := hx0'.first hnz
    refine cont.1 st2 σ G _ _ (j + 1) ⟨hM2, h.room, h.hG, fun h0' ↦ hne (BitVec.eq_of_toNat_eq (by
      rw [h15, h0']; rfl)), hall, (hm.regs .r12 _ rfl).trans r12, (hm.regs .rbx _ rfl).trans
        ((hm1.regs .rbx _ rfl).trans h.rbx), (hm.regs .rbp _ rfl).trans ((hm1.regs .rbp _ rfl).trans h.rbp),
      (hm.regs .r15 _ rfl).trans r151, (hm.regs .rdi _ rfl).trans rdi1⟩ (by rw [hj] at hctz; omega) (by omega) ?_ hpc2
    rw [← hj]
    refine hx0'.clear hnz ?_
    refine (congrArg (·.toNat % 2 ^ 16) (hm.regs .r14 _ rfl)).trans ?_
    show (UnOp.apply .trunc .W32 (reg st1.data .rcx)).toNat % 2 ^ 16 = _
    rw [trunc32_lo, rcx1]
    exact clr_lo _ hnz
  · -- The last one.
    rw [List.mem_singleton] at hlf
    subst hlf
    obtain ⟨hm, hc2, hpc2⟩ := hh
    have hz : reg st1.data .r15 = 0 := zero64 (not_false hc2.1)
    have hrest : rest t (i + 1) = [] := List.length_eq_zero_iff.mp (by rw [← h15, hz]; rfl)
    have hM2 := key hm rfl (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    rw [hrest, List.map_nil, List.append_nil] at hall
    have ld : ∀ {o : Nat} {y : BitVec 64}, (o, y) ∈ exD ctrl t m0 b → (Sym.load 0 o 8).eval (wenv 128 m0
        [(nb + BitVec.ofNat 64 (24 * b + RawTable.mirrorPos u.mask s), 1),
          (nb + BitVec.ofNat 64 (24 * (b - 1 - s)), 24)]
        [(oldAt ctrl t + BitVec.ofNat 64 (24 * (t.mask + 1 - 1 - i)), 24)] st1.data (Host.addrOf (k + 0)).toBitVec) =
        y := fun hy ↦ hB1.fr.load (List.mem_append_left _ hy)
    refine cont.2 st2 σ _ _ ⟨⟨⟨hM2.base.body, hM2.base.fr.sub (fun _ h ↦ nomatch h), hM2.base.old⟩, hM2.mem, hM2.fill⟩,
      h.room, hall, (hm.regs .r12 _ rfl).trans r12, (hm.regs .r8 _ rfl).trans ((hm1.regs .r8 _ rfl).trans hpr.1),
      (hm.regs .r9 _ rfl).trans ((hm1.regs .r9 _ rfl).trans hpr.2), (hm.regs .rdi _ rfl).trans rdi1,
      (hm.regs .r14 _ rfl).trans (ld (by simp [exD])), (hm.regs .rax _ rfl).trans (ld (by simp [exD])),
      (hm.regs .r15 _ rfl).trans (ld (by simp [exD]))⟩ hpc2

/-- **The loop**, from its head: every full bucket left is moved, then the end. -/
theorem loop (hp : NativeRustcX64.Placed code k) (hh1 : HashOneSpec S0) (he : Ent rt S σ0 ctrl t m0) (hS : 128 + S0 ≤ S)
    (fin : ∀ st σ u l, Done rt S σ0 R ctrl t m0 σ nb b u l st.data → st.pc = Host.addrOf (k + 386) →
      Eventually (step1 Host.exe) (Goal rt S σ0 ctrl t m0) st) : ∀ (f : Nat) {σ : RtState} {G n c : Nat} {u : SetTab}
    {l : List Str} {st : MachineState}, Lp rt S σ0 R ctrl t m0 σ nb b G n u l st.data → (rest t n).length ≤ f →
    16 * G + c = n → c ≤ 16 → Fulls (fun j ↦ t.ctrl (16 * G + j)) c (reg st.data .r14) →
    st.pc = Host.addrOf (k + 133) → Eventually (step1 Host.exe) (Goal rt S σ0 ctrl t m0) st
  | 0, _, _, _, _, _, _, _, h, hf, _, _, _, _ => absurd (List.length_eq_zero_iff.mp (Nat.le_zero.mp hf)) h.left
  | f + 1, _, _, _, _, _, _, _, h, hf, hc, hc16, hx, hpc =>
    have hS' : 128 ≤ S := by omega
    at133 hp he hS' h hc hc16 hx hpc fun _ _ _ h1 hdi hlt hpc1 ↦
    at147 hp hh1 he hS h1 hdi hpc1 fun _ h2 hpc2 ↦
    at155 hp he hS' h2 hpc2 fun _ _ h3 hpr hs hsf hdx hdi3 hpc3 ↦
    at170 hp he hS' h3 hpr hs hsf hdx hdi3 hpc3
      ⟨fun _ _ _ _ _ _ h4 hc4 h16 hx4 hpc4 ↦ loop hp hh1 he hS fin f h4 (by omega) hc4 h16 hx4 hpc4, fin⟩

end

end

end ProverAsm.Runtime.Topo.HashSet.Rehash
