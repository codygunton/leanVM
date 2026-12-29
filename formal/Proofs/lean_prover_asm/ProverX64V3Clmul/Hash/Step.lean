module

public import ProverX64V3Clmul.Hash.StepVals

/-!
# hashbrown's `reserve_rehash` copies, x86v3clmul: what the steps share

- `Wr c B d d'`: `d'` is `d` with writes in the frame and `B`; `WB ctrl E js is`, the control bytes
  `js` and the buckets `is`. `CtrlAt.wr`, `bytes_wr`, `RtNow.wr`, `NewT.wr`, `Cp.frame`: the facts after
  such writes; `leaf_wr`: a leaf's.
- `win_*`: windows into the tables.
- The scan's lowest bucket (`ScanL.bucket`), the search for a slot (`probe_next`, `slot_free`, `slot_fix`), a
  slot's mirror (`mirror_eval`).
-/

namespace ProverX64V3Clmul.Hash

set_option linter.unusedSectionVars false

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Runtime.HashTable.RawTable ProverAsm.Statement.TranscriptTier

/-! ## Writes -/

@[expose] public section

/-- The bytes of a table's control bytes `js` and buckets `is`. -/
def WB (E : Nat) (ctrl : BitVec 64) (js is : List Nat) (a : BitVec 64) : Prop :=
  (∃ j ∈ js, a = ctrl + BitVec.ofNat 64 j) ∨ ∃ i ∈ is, InRange (bucketAt ctrl E i) E a

/-- **`d'` is `d` after writes in the frame and `B`**, bytes of data memory. -/
structure Wr {C : Copy} (c : Ctx C) (B : BitVec 64 → Prop) (d d' : MachineData) : Prop where
  same : SameOutside d.dmem d'.dmem fun a => InRange c.base 120 a ∨ B a
  kept : Kept d.dmem d'.dmem
  df : d'.df = d.df
  hole : HoleKept d d'

/-- The windows a leaf's writes `lim` name. -/
def wOf (lim : List (Nat × Nat × Nat)) (ws : List (Nat × Nat)) : List (Nat × Nat) :=
  lim.filterMap fun q => if 5 ≤ q.1 then ws[q.1 - 5]? else none

/-- Each of region `r`'s first `n` bytes is written with region `s`'s byte at the same offset. -/
def cpOk (S : SState) (r s n : Nat) : Bool :=
  (List.range n).all fun i => match findWrite r i S.mem with
    | some (.load s' o w, t) => s' == s && o + t == i && decide (t < w) && decide (w ≤ 8)
    | _ => false

end

public section

variable {C : Copy} [Kraken.Labels] {c : Ctx C} {B : BitVec 64 → Prop} {d d' : MachineData}

theorem Wr.mono {B' : BitVec 64 → Prop} (h : Wr c B d d') (hB : ∀ a, B a → B' a) : Wr c B' d d' :=
  ⟨h.same.mono fun a ha => ha.imp id (hB a), h.kept, h.df, h.hole⟩

theorem Wr.base {x1 x2 x3 : BitVec 64} (h : Wr c B d d') (hb : Base c x1 x2 x3 d) : Base c x1 x2 x3 d' :=
  ⟨hb.ctrl, hb.mask, hb.items, h.df.trans hb.df, hb.hole.trans h.hole⟩

/-- A byte of a window out of `B` is the same. -/
theorem Wr.win (h : Wr c B d d') (hfr : NoWrap c.base 120) {D : MachineData} {b : BitVec 64} {n : Nat}
    (hW : Win c D b n) {a : BitVec 64} (ha : InRange b n a) (hB : ¬B a) :
    d'.dmem.get? a = d.dmem.get? a := h.same a (by
  rintro (hf | hb)
  · obtain ⟨i, hi, rfl⟩ := inRange_off ha
    exact apart_not_mem (hW.apart (c.base, 120) (by simp [baseRegs])) hW.noWrap hfr hi hf
  · exact hB hb)

section
variable {ctrl : BitVec 64} {m : Nat} {js is : List Nat} {D : MachineData}

/-- **The control bytes after writes**: `f'` where they are, the same elsewhere. -/
theorem CtrlAt.wr {f f' : Nat → UInt8} {n : Nat} (hf : CtrlAt d.dmem ctrl f n)
    (h : Wr c (WB C.esz ctrl js is) d d') (hfr : NoWrap c.base 120)
    (hW : Win c D (blkOf C.esz ctrl m).1 (blkOf C.esz ctrl m).2) (hN : BlkN C.esz ctrl m) (hn : n ≤ m + 17)
    (hjs : ∀ j ∈ js, j < m + 17) (his : ∀ i ∈ is, i ≤ m)
    (hs : ∀ x < n, x ∉ js → f' x = f x)
    (hw : ∀ x ∈ js, x < n → d'.dmem.get? (ctrl + BitVec.ofNat 64 x) = some (f' x)) :
    CtrlAt d'.dmem ctrl f' n := fun x hx => by
  by_cases hj : x ∈ js
  · exact hw x hj hx
  · rw [h.win hfr hW (hN.in_ctrl (by omega)) ?_, hf x hx, hs x hx hj]
    rintro (⟨j, hj', he⟩ | ⟨i, hi, hin⟩)
    · exact hN.ctrl_ne (by omega) (hjs j hj') (fun e => hj (by rw [e]; exact hj')) he
    · exact hN.ctrl_bk (his i hi) (by omega) hin

/-- **A bucket's bytes after writes elsewhere.** -/
theorem bytes_wr {bs : List UInt8} {i : Nat} (hb : BytesAt d.dmem (bucketAt ctrl C.esz i) bs)
    (hl : bs.length = C.esz) (h : Wr c (WB C.esz ctrl js is) d d') (hfr : NoWrap c.base 120)
    (hW : Win c D (blkOf C.esz ctrl m).1 (blkOf C.esz ctrl m).2) (hN : BlkN C.esz ctrl m)
    (hi : i ≤ m) (hjs : ∀ j ∈ js, j < m + 17) (his : ∀ i ∈ is, i ≤ m) (hni : i ∉ is) :
    BytesAt d'.dmem (bucketAt ctrl C.esz i) bs := fun k hk => by
  rw [h.win hfr hW (hN.in_bk hi (by omega)) ?_, hb k hk]
  rintro (⟨j, hj', he⟩ | ⟨i', hi', hin⟩)
  · exact hN.bk_ctrl hi (hjs j hj') (by omega) he
  · exact hN.bk_bk hi (his i' hi') (fun e => hni (by rw [e]; exact hi')) (by omega) hin

/-- The writes are in the block. -/
theorem WB.blk (hN : BlkN C.esz ctrl m) (hjs : ∀ j ∈ js, j < m + 17) (his : ∀ i ∈ is, i ≤ m) {a : BitVec 64}
    (h : WB C.esz ctrl js is a) : InRange (blkOf C.esz ctrl m).1 (blkOf C.esz ctrl m).2 a := by
  rcases h with ⟨j, hj, rfl⟩ | ⟨i, hi, hin⟩
  · exact hN.in_ctrl (hjs j hj)
  · obtain ⟨k, hk, rfl⟩ := inRange_off hin
    exact hN.in_bk (his i hi) hk

end

/-- **The runtime after writes in live blocks.** -/
theorem RtNow.wr (he : Entry c) {σ' : RtState} {L bl : List Region} (h : RtNow c σ' L bl d)
    (hw : Wr c B d d') (hB : ∀ a, B a → ∃ b ∈ σ'.live, InRange b.1 b.2 a) : RtNow c σ' L bl d' :=
  h.keep hw.same hw.kept fun a ha => by
    rcases ha with ha | ha
    · obtain ⟨i, hi, rfl⟩ := inRange_off ha
      exact he.safe_frame h.own hi
    · obtain ⟨b, hb, hin⟩ := hB a ha
      obtain ⟨i, hi, rfl⟩ := inRange_off hin
      exact safe_live h.at' hb hi

/-- The old table's block. -/
theorem blk_eq (he : Entry c) (h0 : c.t.mask ≠ 0) : c.blk = [blkOf C.esz c.ctrl c.t.mask] :=
  block_ne he.ok.e16 h0

/-- **The old table's block is a window**, live. -/
theorem win_oldBlk (he : Entry c) (hk : Alive c d) (h0 : c.t.mask ≠ 0) :
    Win c d (blkOf C.esz c.ctrl c.t.mask).1 (blkOf C.esz c.ctrl c.t.mask).2 :=
  win_old he hk (by rw [blk_eq he h0]; exact List.mem_singleton_self _)

theorem old_blkN (he : Entry c) (h0 : c.t.mask ≠ 0) : BlkN C.esz c.ctrl c.t.mask :=
  blkN_of he.ok.e1 (win_oldBlk he ⟨_, _, rt_entry he⟩ h0).noWrap

/-- The new table's block was the runtime's or unmapped at the entry. -/
theorem NewT.heapish {g : Nat → BitVec 64} (h : NewT c (g 24) (g 25).toNat d) {a : BitVec 64}
    (ha : heapN C g a) : Heapish c a := by
  obtain ⟨σ', hrt⟩ := h.rt
  obtain ⟨i, hi, rfl⟩ := inRange_off ha
  exact heapish_handed (hrt.handed _ (List.mem_singleton_self _)) i hi

theorem NewT.alive {nc : BitVec 64} {nm : Nat} (h : NewT c nc nm d) : Alive c d := h.rt.imp fun _ h => ⟨_, h⟩

theorem Ip.alive {x1 x2 x3 cp : BitVec 64} (h : Ip c x1 x2 x3 cp d) : Alive c d := ⟨_, _, h.rt⟩

/-- **The caller's blocks are live at each cut** but the entry's and after `free`. -/
theorem fact_alive {g : Nat → BitVec 64} : ∀ {j : Nat}, j ≠ 0 ∧ j ≠ 11 → fact c j g d → Alive c d
  | 0, h, _ => absurd rfl h.1
  | 1, _, h => (show Cp c _ _ _ _ _ _ _ _ from h).newt.alive
  | 2, _, h => (show P42 c g d from h).cp.newt.alive
  | 3, _, h => (show P54 c g d from h).cp.newt.alive
  | 4, _, h => (show P61 c g d from h).cp.newt.alive
  | 5, _, h => (show P73 c g d from h).cp.newt.alive
  | 6, _, h => (show P103 c g d from h).cp.newt.alive
  | 7, _, h => (show P77 c g d from h).cp.newt.alive
  | 8, _, h => (show P83 c g d from h).cp.newt.alive
  | 9, _, h => (show P90 c g d from h).newt.alive
  | 10, _, h => (show Cp c _ _ _ _ _ _ _ _ from h).newt.alive
  | 11, h, _ => absurd rfl h.2
  | 12, _, h => (show P161 c g d from h).ip.alive
  | 13, _, h => (show P173 c g d from h).ip.alive
  | 14, _, h => (show P178 c g d from h).ip.alive
  | 15, _, h => (show P188 c g d from h).ip.alive
  | 16, _, h => (show P264 c g d from h).ip.alive
  | 17, _, h => let ⟨_, h⟩ := (show P193 c g d from h); h.ip.alive
  | 18, _, h => let ⟨_, h, _⟩ := (show P199 c g d from h); h.ip.alive
  | 19, _, h => let ⟨_, h, _⟩ := (show P239 c g d from h); h.ip.alive
  | 20, _, h => let ⟨_, h, _⟩ := (show P204 c g d from h); h.ip.alive
  | 21, _, h => let ⟨_, h, _⟩ := (show P210 c g d from h); h.ip.alive
  | 22, _, h => let ⟨_, h, _⟩ := (show P254 c g d from h); h.ip.alive
  | 23, _, h => let ⟨_, _, h, _⟩ := (show P259 c g d from h); h.alive
  | 24, _, h => let ⟨_, _, _, h, _⟩ := (show P228 c g d from h); h.alive
  | 25, _, h => let ⟨_, _, h, _⟩ := (show P280 c g d from h); h.alive
  | _ + 26, _, h => (show P284 c g d from h).ip.alive

/-- **What the walks write** was the runtime's, unmapped or the old block's at the entry. -/
theorem fact_heap {g : Nat → BitVec 64} {a : BitVec 64} : ∀ {j : Nat}, fact c j g d → heap c j g a → Heapish c a ∨ InRegions c.blk a
  | 0, _, h => h.elim
  | 1, h, ha => .inl (NewT.heapish (show Cp c _ _ _ _ _ _ _ _ from h).newt ha)
  | 2, h, ha => .inl (NewT.heapish (show P42 c g d from h).cp.newt ha)
  | 3, h, ha => .inl (NewT.heapish (show P54 c g d from h).cp.newt ha)
  | 4, h, ha => .inl (NewT.heapish (show P61 c g d from h).cp.newt ha)
  | 5, h, ha => .inl (NewT.heapish (show P73 c g d from h).cp.newt ha)
  | 6, h, ha => .inl (NewT.heapish (show P103 c g d from h).cp.newt ha)
  | 7, h, ha => .inl (NewT.heapish (show P77 c g d from h).cp.newt ha)
  | 8, h, ha => .inl (NewT.heapish (show P83 c g d from h).cp.newt ha)
  | 9, h, ha => .inl (NewT.heapish (show P90 c g d from h).newt ha)
  | 10, h, ha => .inl (NewT.heapish (show Cp c _ _ _ _ _ _ _ _ from h).newt ha)
  | 11, h, ha => .inl ((show P150 c g d from h).1 a ha)
  | 12, _, h => .inr h
  | 13, _, h => .inr h
  | 14, _, h => .inr h
  | 15, _, h => .inr h
  | 16, _, h => .inr h
  | 17, _, h => .inr h
  | 18, _, h => .inr h
  | 19, _, h => .inr h
  | 20, _, h => .inr h
  | 21, _, h => .inr h
  | 22, _, h => .inr h
  | 23, _, h => .inr h
  | 24, _, h => .inr h
  | 25, _, h => .inr h
  | _ + 26, _, h => .inr h

/-- **The new table's block is a window.** -/
theorem NewT.win (he : Entry c) {nc : BitVec 64} {nm : Nat} (h : NewT c nc nm d) :
    Win c d (blkOf C.esz nc nm).1 (blkOf C.esz nc nm).2 := by
  obtain ⟨σ', hrt⟩ := h.rt
  exact win_new he (hrt.handed _ (List.mem_singleton_self _)) (by unfold blkOf; simp only; omega) hrt.at' (by rw [hrt.live]; exact List.mem_cons_self)

theorem NewT.blkN (he : Entry c) {nc : BitVec 64} {nm : Nat} (h : NewT c nc nm d) : BlkN C.esz nc nm :=
  blkN_of he.ok.e1 (h.win he).noWrap

/-- **The new table after writes in its block.** -/
theorem NewT.wr (he : Entry c) {nc : BitVec 64} {nm : Nat} (h : NewT c nc nm d)
    (hw : Wr c B d d')
    (hB : ∀ a, B a → InRange (blkOf C.esz nc nm).1 (blkOf C.esz nc nm).2 a) : NewT c nc nm d' := by
  obtain ⟨σ', hrt⟩ := h.rt
  have hn : blkOf C.esz nc nm ∈ σ'.live := by rw [hrt.live]; exact List.mem_cons_self
  refine ⟨h.pow2, h.m3, h.cap, h.al, ⟨σ', hrt.wr he hw fun a ha => ⟨_, hn, hB a ha⟩⟩, fun h0 => ?_⟩
  have hWo := win_oldBlk he h.alive h0
  have hN := old_blkN he h0
  have hap : Apart (blkOf C.esz nc nm).1 (blkOf C.esz nc nm).2 (blkOf C.esz c.ctrl c.t.mask).1
      (blkOf C.esz c.ctrl c.t.mask).2 := by
    have := hrt.at'.2.1.2.1
    rw [LiveDisjoint, hrt.live] at this
    exact (List.pairwise_cons.1 this).1 _ (he.live _ (by
      rw [blk_eq he h0]; exact List.mem_singleton_self _)).1
  have hout : ∀ a, InRange (blkOf C.esz c.ctrl c.t.mask).1 (blkOf C.esz c.ctrl c.t.mask).2 a → ¬B a :=
    fun a ha hb => by
      obtain ⟨i, hi, rfl⟩ := inRange_off (hB a hb)
      exact apart_not_mem hap (h.win he).noWrap hWo.noWrap hi ha
  refine ⟨fun j hj => ?_, fun i hi hf k hk' => ?_⟩
  · have hin := hN.in_ctrl (j := j) (by omega)
    rw [hw.win he.frame_clean.1 hWo hin (hout _ hin)]
    exact (h.old h0).1 j hj
  · have hin := hN.in_bk hi (k := k) (by rw [← he.ok.len]; exact hk')
    rw [hw.win he.frame_clean.1 hWo hin (hout _ hin)]
    exact (h.old h0).2 i hi hf k hk'

/-- No bucket nor control byte. -/
theorem WB.nil {E : Nat} {ctrl a : BitVec 64} : ¬WB E ctrl [] [] a := by
  rintro (⟨_, h, _⟩ | ⟨_, h, _⟩) <;> cases h

/-- **A table after writes to the frame alone.** -/
theorem TabAt.frame (he : Entry c) {ctrl : BitVec 64} {t : Tab C} {D : MachineData}
    (h : TabAt d.dmem ctrl t) (hw : Wr c (fun _ => False) d d')
    (hW : Win c D (blkOf C.esz ctrl t.mask).1 (blkOf C.esz ctrl t.mask).2) : TabAt d'.dmem ctrl t := by
  have hN := blkN_of he.ok.e1 hW.noWrap
  have hw' : Wr c (WB C.esz ctrl [] []) d d' := hw.mono fun _ h => h.elim
  exact ⟨h.1.wr hw' he.frame_clean.1 hW hN (by omega) (by simp) (by simp) (fun _ _ _ => rfl) (by simp),
    fun i hi hf => bytes_wr (h.2 i hi hf) (he.ok.len _ _) hw' he.frame_clean.1 hW hN hi (by simp)
      (by simp) (by simp)⟩

/-- **The resize's facts after writes to the frame alone.** -/
theorem Cp.frame (he : Entry c) {x1 x2 x3 nc nk ng : BitVec 64} {nx : Nat}
    (h : Cp c x1 x2 x3 nc nk ng d nx) (hw : Wr c (fun _ => False) d d') :
    Cp c x1 x2 x3 nc nk ng d' nx :=
  ⟨hw.base h.base, h.cap, h.newt.wr he hw fun _ h => h.elim,
    h.tab.frame he hw (by rw [cur_mask]; exact h.newt.win he)⟩

/-! ## Windows -/

/-- **A window over control bytes.** -/
theorem win_ctrl {D : MachineData} {ctrl : BitVec 64} {m : Nat}
    (hW : Win c D (blkOf C.esz ctrl m).1 (blkOf C.esz ctrl m).2) (hN : BlkN C.esz ctrl m) {o n : Nat}
    (hn : 0 < n) (h : o + n ≤ m + 17) : Win c D (ctrl + BitVec.ofNat 64 o) n := by
  have h1 := hN.le
  have := hN.ctrlN (j := o) (by omega)
  refine hW.sub ?_ ?_ <;> rw [hN.fst, this] <;> (try simp only [blkOf]) <;> omega

/-- The first control bytes. -/
theorem win_ctrl0 {D : MachineData} {ctrl : BitVec 64} {m : Nat}
    (hW : Win c D (blkOf C.esz ctrl m).1 (blkOf C.esz ctrl m).2) (hN : BlkN C.esz ctrl m) :
    Win c D ctrl 16 := by
  have := win_ctrl hW hN (o := 0) (n := 16) (by decide) (by omega)
  rwa [BitVec.add_zero] at this

/-- **A window over a bucket's first bytes.** -/
theorem win_bk {D : MachineData} {ctrl : BitVec 64} {m : Nat}
    (hW : Win c D (blkOf C.esz ctrl m).1 (blkOf C.esz ctrl m).2) (hN : BlkN C.esz ctrl m) {i n : Nat}
    (hi : i ≤ m) (hn : n ≤ C.esz) : Win c D (bucketAt ctrl C.esz i) n := by
  have h1 := hN.le
  have h2 := hN.bk_le hi
  have := hN.bkN hi (Nat.zero_le C.esz)
  rw [BitVec.add_zero] at this
  refine hW.sub ?_ ?_ <;> rw [hN.fst] <;> (try simp only [blkOf]) <;> omega

/-- Two ranges, one with no byte in the other. -/
theorem ap_of {b b2 : BitVec 64} {n n2 : Nat} (_ : NoWrap b n) (_ : NoWrap b2 n2) (hn : 0 < n)
    (hn2 : 0 < n2) (h : ∀ i < n2, ¬InRange b n (b2 + BitVec.ofNat 64 i)) : Apart b n b2 n2 :=
  apart_of_bytes hn hn2 h

/-! ## The scan and the search -/

/-- The old table is not the empty one while entries are left. -/
theorem mask_ne_of_items (he : Entry c) (h : c.t.items ≠ 0) : c.t.mask ≠ 0 := fun hm =>
  h (he.rep.empty hm).1

theorem Scan.items {r8 bp r11 r10 : BitVec 64} {lo : Nat} (h : Scan c r8 bp r11 r10 lo)
    (h0 : 0 < r11.toNat) : c.t.items ≠ 0 := by have := h.left; omega

/-- **The scan's lowest bucket left** is a full bucket of the old table, and an entry is left. -/
theorem ScanL.bucket (he : Entry c) {r8 bp r11 r10 : BitVec 64} (h : ScanL c r8 bp r11 r10) :
    c.t.Full (r8.toNat + low1 bp) ∧ r8.toNat + low1 bp ≤ c.t.mask ∧ low1 bp < 16 ∧
      (∀ q < low1 bp, bp.toNat.testBit q = false) ∧ c.t.mask ≠ 0 ∧ 0 < r11.toNat := by
  obtain ⟨lo, hsc⟩ := h.scan
  obtain ⟨hb1, hb0, hb16⟩ := ctz16 h.nz
  have hbit := hsc.bits _ hb16
  rw [hb1] at hbit
  simp only [Bool.true_eq, Bool.and_eq_true, decide_eq_true_eq] at hbit
  have hle := full_le_mask he.rep.shape hsc.al hsc.le hb16 hbit.2
  refine ⟨hbit.2, hle, hb16, hb0, mask_ne_of_items he fun h0 => ?_, ?_⟩
  · -- a full bucket is an item
    rw [he.rep.items, ← fullList_length, List.length_eq_zero_iff] at h0
    have : r8.toNat + low1 bp ∈ c.t.fullList := by
      simp only [fullList, List.mem_filter, List.mem_range, decide_eq_true_eq]; exact ⟨by omega, hbit.2⟩
    rw [h0] at this; cases this
  · refine Nat.pos_of_ne_zero fun h0 => ?_
    have hl := hsc.left
    rw [h0, Nat.zero_add, he.rep.items, ← fullList_length] at hl
    have hsub := (done_sub c.t (r8.toNat + lo)).eq_of_length hl
    have hm : r8.toNat + low1 bp ∈ c.t.fullList := by
      simp only [fullList, List.mem_filter, List.mem_range, decide_eq_true_eq]; exact ⟨by omega, hbit.2⟩
    rw [← hsub, done, List.mem_filter] at hm
    have := of_decide_eq_true hm.2
    omega

/-- **The search at a group**: it goes on past a group without a special byte, and ends in a group
with one. -/
theorem probe_next {t : Tab C} {h pos st F : Nat} {M : BitVec 64} (hp : pos ≤ t.mask) (hst : st % 16 = 0)
    (hF : F + 1 + st / 16 = t.mask + 1) (hl : t.slotFrom (F + 1) pos st = Look t h)
    (hb : ∀ q, M.toNat.testBit q = (decide (q < 16) && decide (0x80 ≤ (t.ctrl (pos + q)).toNat)))
    (hM : M.toNat < 2 ^ 16) :
    (M.toNat = 0 → Probing t h pos (st + 16)) ∧ (M.toNat ≠ 0 → Hit t h pos M) := by
  constructor
  · intro h0
    refine ⟨hp, by omega, F, by omega, ?_⟩
    rw [← hl]
    simp only [RawTable.slotFrom, fs_none hb h0, Nat.add_assoc]
  · intro h0
    refine ⟨hp, hM, h0, ?_⟩
    rw [← hl]
    simp only [RawTable.slotFrom, fs_some hb (show M.toNat % 2 ^ 16 ≠ 0 by omega)]

/-- The search from its first group. -/
theorem look_first {t : Tab C} {h : Nat} : t.slotFrom (t.mask + 1) (h &&& t.mask) 0 = Look t h := rfl

/-- **The search has fuel left**: it finds a slot. -/
theorem Probing.fuel {t : Tab C} {h pos st : Nat} (hp : Probing t h pos st) (hs : Look t h ≠ none) :
    st ≤ 16 * t.mask ∧ ∃ F, F + 1 + st / 16 = t.mask + 1 ∧
      t.slotFrom (F + 1) ((pos + st) &&& t.mask) st = Look t h := by
  obtain ⟨-, h16, F, hF, hl⟩ := hp
  rcases F with _ | F
  · exact absurd (hl.symm.trans rfl) hs
  · exact ⟨by omega, F, hF, hl⟩

theorem look_ne_none {t : Tab C} (hs : t.Shape) (hne : ∃ e ≤ t.mask, ¬t.Full e) (h : Nat) :
    Look t h ≠ none := fun h0 => by
  obtain ⟨i, hi⟩ := hs.findInsertSlot_isSome hne h
  unfold findInsertSlot at hi
  rw [show t.slotFrom (t.mask + 1) (h &&& t.mask) 0 = Look t h from rfl, h0] at hi
  cases hi

/-- **The slot**: the search's bucket if it is not full. -/
theorem slot_free {t : Tab C} {h pos : Nat} {M : BitVec 64} (hh : Hit t h pos M)
    (hf : ¬t.Full ((pos + low1 M) &&& t.mask)) : (pos + low1 M) &&& t.mask = slotOf t h := by
  unfold slotOf findInsertSlot
  rw [show t.slotFrom (t.mask + 1) (h &&& t.mask) 0 = Look t h from rfl, hh.2.2.2]
  simp [fixup, hf]

/-- **The slot, fixed up**: the first special byte of the first group. -/
theorem slot_fix {t : Tab C} {h pos : Nat} {M M0 : BitVec 64} (hh : Hit t h pos M) (hs : t.Shape)
    (hne : ∃ e ≤ t.mask, ¬t.Full e) (hf : t.Full ((pos + low1 M) &&& t.mask))
    (hb : ∀ q, M0.toNat.testBit q = (decide (q < 16) && decide (0x80 ≤ (t.ctrl (0 + q)).toNat)))
    (hM : M0.toNat < 2 ^ 16) : low1 M0 = slotOf t h := by
  obtain ⟨i, hi⟩ := hs.findInsertSlot_isSome hne h
  have hsp := hs.findInsertSlot_spec hne hi
  unfold slotOf
  have hi' := hi
  unfold findInsertSlot at hi
  rw [show t.slotFrom (t.mask + 1) (h &&& t.mask) 0 = Look t h from rfl, hh.2.2.2] at hi
  simp only [Option.map_some, fixup, hf, ↓reduceIte, Option.some.injEq] at hi
  have h0 : M0.toNat ≠ 0 := fun h0 => by
    rw [fs_none hb h0] at hi
    simp only [Option.getD_none] at hi
    have h1 := hb 0
    have h2 := hs.special hsp.1 hsp.2.1
    rw [h0, ← hi] at *
    simp at h1
    omega
  rw [fs_some hb (show M0.toNat % 2 ^ 16 ≠ 0 by omega)] at hi
  rw [hi']; exact hi

/-- The insert slot is a bucket not full. -/
theorem slotOf_spec {t : Tab C} (hs : t.Shape) (hne : ∃ e ≤ t.mask, ¬t.Full e) (h : Nat) :
    slotOf t h ≤ t.mask ∧ ¬t.Full (slotOf t h) := by
  obtain ⟨i, hi⟩ := hs.findInsertSlot_isSome hne h
  have := hs.findInsertSlot_spec hne hi
  unfold slotOf
  rw [hi]
  exact ⟨this.1, this.2.1⟩

/-- `mirrorPos` is a control byte. -/
theorem mirror_lt (m i : Nat) : mirrorPos m i < m + 17 := by
  unfold mirrorPos
  have := Nat.mod_lt (i + 16 * m) (show 0 < m + 1 by omega)
  omega

/-- `t - 16` modulo a divisor of `N`, `N` generic: the kernel never unfolds `2 ^ 64`. -/
theorem mirror_mod {t m q N : Nat} (hN : 16 ≤ N) (hq : N = (m + 1) * q) :
    (t + (N - 16)) % (m + 1) = (t + 16 * m) % (m + 1) := by
  have h1 : (t + 16 * m + 16) % (m + 1) = t % (m + 1) := by
    rw [show t + 16 * m + 16 = t + 16 * (m + 1) by omega, Nat.add_mul_mod_self_right]
  have h2 : (t + (N - 16) + 16) % (m + 1) = t % (m + 1) := by
    rw [show t + (N - 16) + 16 = t + N by omega, hq, Nat.add_mul_mod_self_left]
  exact Nat.ModEq.add_right_cancel' 16 (h2.trans h1.symm)

/-- The machine's mirror less 16: `(i - 16) & mask`. -/
theorem mirror_eval {t : Nat} {x m : BitVec 64} (hp : ∃ n, m.toNat + 1 = 2 ^ n) (hx : x.toNat = t) :
    ((x + BitVec.ofNat 64 18446744073709551600) &&& m).toNat + 16 = mirrorPos m.toNat t := by
  obtain ⟨n, hn⟩ := hp
  have hn64 : n ≤ 64 := by
    refine Classical.byContradiction fun h => ?_
    have := Nat.pow_le_pow_right (n := 2) (by decide) (show 65 ≤ n by omega)
    have := m.isLt
    omega
  have hd : (m.toNat + 1) ∣ 2 ^ 64 := by rw [hn]; exact Nat.pow_dvd_pow 2 hn64
  unfold mirrorPos
  rw [BitVec.toNat_and, show m.toNat = 2 ^ n - 1 by omega, Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_add,
    show 2 ^ n - 1 + 1 = m.toNat + 1 by omega, ← hn, Nat.mod_mod_of_dvd _ hd, hx,
    show (BitVec.ofNat 64 18446744073709551600).toNat = 2 ^ 64 - 16 from rfl]
  congr 1
  obtain ⟨q, hq⟩ := hd
  rw [show m.toNat + 1 - 1 = m.toNat by omega]
  exact mirror_mod (by decide) hq

end

public section

variable [Host] {k : Nat} {C : Copy} {c : Ctx C}

/-- **What a leaf writes**: the frame and the windows its ranges name. -/
theorem leaf_wr (ok : C.Ok) {A B : Cut2} {ws : List (Nat × Nat)} (cA : CutOk C A ws)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k c.m0 frameSize (Out c) H A P g st c.rel)
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) {σ : List (Nat × Sym)}
    {lim : List (Nat × Nat × Nat)} (hok : eOk σ A B S lim = true) :
    Wr c (InRegions ((wOf lim ws).map fun q => (g q.1, q.2))) st.data st'.data := by
  obtain ⟨h17, -, -⟩ := base_ghosts ok cA hA
  have hreg : ∀ r : Nat, (A.envAt k g st.data).regions[r]? = ((base5 ++ ws)[r]?).map fun q : Nat × Nat => (g q.1, q.2) :=
    fun r => by show (A.regions g)[r]? = _; rw [Cut.regions_get, cA.rs]
  refine ⟨fun a ha => hm.sameOutside_within hA.wf (writes_of_ok hok) a fun ⟨q, hq, b, sz, hb, h1, h2⟩ =>
    ha ?_, hm.kept_ro hA.wf, hm.df, leaf_hole hA hm⟩
  have hnw := hA.wf.noWrap q.1 b sz hb
  simp only [eOk, Bool.and_eq_true] at hok
  have hl := List.all_eq_true.mp hok.2 q hq
  simp only [limOk', Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hl
  rw [hreg] at hb
  rcases hl with ⟨h0, hhi⟩ | ⟨h5, hhi⟩
  · left
    rw [h0] at hb
    cases hb
    rw [← h17, inRange_iff hnw]
    omega
  · right
    have hsz : sz = sizeAt A.toCut q.1 := by
      unfold sizeAt; rw [cA.rs]
      obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.mp hb
      rw [hx]; cases he; rfl
    rw [List.getElem?_append_right (by simp [base5]; omega)] at hb
    obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.mp hb
    cases he
    refine ⟨(g x.1, x.2), List.mem_map.mpr ⟨x, List.mem_filterMap.mpr ⟨q, hq, ?_⟩, rfl⟩, ?_⟩
    · rw [ite_eq_left h5]; exact hx
    · rw [inRange_iff hnw]
      omega

/-- **What a leaf writing only the frame leaves.** -/
theorem leaf_fr (ok : C.Ok) {A B : Cut2} {ws : List (Nat × Nat)} (cA : CutOk C A ws)
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} (hA : At2 k c.m0 frameSize (Out c) H A P g st c.rel)
    {S : SState} (hm : Match (A.envAt k g st.data) S st'.data) {σ : List (Nat × Sym)}
    {lim : List (Nat × Nat × Nat)} (hok : eOk σ A B S lim = true) (hl : wOf lim ws = []) :
    Wr c (fun _ => False) st.data st'.data :=
  (leaf_wr ok cA hA hm hok).mono fun a ⟨r, hr, _⟩ => by rw [hl] at hr; cases hr

/-- **A byte a leaf writes** to window `r`. -/
theorem leaf_byte {env : Env} {S : SState} {d' : MachineData} (hm : Match env S d') {r n i t : Nat} {x : Sym}
    {b : BitVec 64} (hb : env.regions[r]? = some (b, n)) (hi : i < n) (hw : findWrite r i S.mem = some (x, t)) :
    d'.dmem.get? (b + BitVec.ofNat 64 i) = some (byteOf (x.eval env) t) := by
  rw [hm.mem r b n hb i hi, memByte, hw]

/-- **A region copied into another.** -/
theorem leaf_copy {env : Env} {S : SState} {d' : MachineData} (hm : Match env S d') (_ : env.WFRo)
    {r s n : Nat} {b b2 : BitVec 64} (hb : env.regions[r]? = some (b, n)) (hb2 : env.regions[s]? = some (b2, n))
    (hc : cpOk S r s n = true) {bs : List UInt8} (hl : bs.length = n) (h : BytesAt env.mem0 b2 bs) :
    BytesAt d'.dmem b bs := fun i hi => by
  have h1 := List.all_eq_true.mp hc i (List.mem_range.mpr (by omega))
  revert h1
  split
  · rename_i s' o w t hw
    intro h1
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
    obtain ⟨⟨⟨rfl, ho⟩, ht⟩, hw8⟩ := h1
    rw [leaf_byte hm hb (by omega) hw, Sym.eval, byteOf_load ht hw8, Env.base_eq hb2, ho, h i hi]
    rfl
  · intro h1; cases h1

/-- A cut's windows lie in live blocks. -/
theorem accW_of {j : Nat} {ws : List (Nat × Nat)} (hrs : (node C j).rs = base5 ++ ws) {g : Nat → BitVec 64} {d : MachineData}
    (h : AllOf (fun q => Win c d (g q.1) q.2) ws) : AccW c j g d := by
  intro r b n hr hb
  rw [Cut.regions_get, hrs, List.getElem?_append_right (by simp [base5]; omega)] at hb
  obtain ⟨q, hq, hqe⟩ := Option.map_eq_some_iff.mp hb
  cases hqe
  exact ⟨(mem_of_allOf h (List.mem_of_getElem? hq)).live, (mem_of_allOf h (List.mem_of_getElem? hq)).born⟩

/-- **A step's end at another cut.** -/
theorem go (ok : C.Ok) {j j' : Nat} {wsA wsB : List (Nat × Nat)} (cA : CutOk C (node C j) wsA)
    (cB : CutOk C (node C j') wsB) {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k c.m0 frameSize (Out c) (heap c j) (node C j) (factW c j) g st c.rel) {S : SState}
    (hm : Match ((node C j).envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + (node C j').i)) {σ : List (Nat × Sym)}
    {lim : List (Nat × Nat × Nat)} (hok : eOk σ (node C j) (node C j') S lim = true)
    (hwA : ∀ a, InRegions ((wOf lim wsA).map fun q => (g q.1, q.2)) a →
      heap c j' (gOf σ ((node C j).envAt k g st.data)) a)
    (hH : ∀ a, heap c j g a → heap c j' (gOf σ ((node C j).envAt k g st.data)) a)
    (hwinB : AllOf (fun q => Win c st'.data (gOf σ ((node C j).envAt k g st.data) q.1) q.2) wsB)
    (happ : PaW (gOf σ ((node C j).envAt k g st.data)) (node C j').ro 5 wsB)
    (hal : AllOf (fun q => q.1.eval ((node C j').envAt k (gOf σ ((node C j).envAt k g st.data)) st'.data) =
      ((node C j').envAt k (gOf σ ((node C j).envAt k g st.data)) st'.data).base q.2.1 +
        BitVec.ofInt 64 q.2.2) (node C j').aliases)
    (hbd : AllOf (fun q => (q.1.eval ((node C j').envAt k (gOf σ ((node C j).envAt k g st.data))
      st'.data)).toNat < q.2) (node C j').bounds)
    (hP : fact c j' (gOf σ ((node C j).envAt k g st.data)) st'.data)
    (hμ : μ c j' (gOf σ ((node C j).envAt k g st.data)) st'.data < μ c j g st.data) :
    Eventually c.E.tr (fun st' ↦ Q c st' ∨ ∃ j' g',
      At2 k c.m0 frameSize (Out c) (heap c j') (node C j') (factW c j') g' st' c.rel ∧
        μ c j' g' st'.data < μ c j g st.data) st' := by
  refine .done _ (.inr ⟨j', _, At2.edge ok cA cB hA hm hpc hok (fun q hq h5 b n hb i hi => hwA _ ?_) hH
    hwinB happ hal hbd ⟨hP, accW_of cB.rs hwinB⟩, hμ⟩)
  have hb' : ((base5 ++ wsA)[q.1]?).map (fun q => (g q.1, q.2)) = some (b, n) := by
    rw [← cA.rs, ← Cut.regions_get]; exact hb
  rw [List.getElem?_append_right (by simp [base5]; omega)] at hb'
  obtain ⟨x, hx, he⟩ := Option.map_eq_some_iff.mp hb'
  cases he
  exact ⟨(g x.1, x.2), List.mem_map.mpr ⟨x, List.mem_filterMap.mpr ⟨q, hq, by rw [ite_eq_left h5]; exact hx⟩, rfl⟩,
    inRange_add _ hi⟩

end

end ProverX64V3Clmul.Hash
