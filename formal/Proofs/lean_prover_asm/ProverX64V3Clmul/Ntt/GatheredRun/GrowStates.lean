module

public import ProverX64V3Clmul.Ntt.GatheredRun.GrowRun
public import ProverX64V3Clmul.Runtime.ReservePcsSeg
public import ProverX64V3Clmul.Runtime.SegAlloc
public import ProverAsm.Runtime.X64.ClaimConf
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s job: the boundaries 3 and 4, in the growth of the worker's lines

The claim's code calls `do_reserve_and_handle`, whose `finish_grow` calls the allocator (`ReservePcsSeg`). The RSP at
the entry of the allocator's functions is `gbase m0`, 640 bytes below the closure's entry.

- `Rest3`, boundary 3: the return of `posix_memalign`, with a block or without one. The old lines are in place.
- `Rest4`, boundary 4: the return of `free` of the old lines. The worker holds the new block only.
- At both, the other case is `Ready`: the lines are resized, or need no block.
- `Rest3.stable`, `Rest4.stable`: `LocalJob.stable` for them.
- `room_of`, `acc_of`: the premises of `ReservePcsSeg` on the frames, the cell and the GOT slots.
- `Still.call`, `cell_call`, `base_call`: what a call of the allocator leaves as it was.

**The premises beside `Site`** are `GrowOk`: 640 bytes of stack above the runtime's budget, the cells off the GOT
slots, at most 18 layers in the pass, and a need that has a size in 64 bits.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.Transpose (ScratchF)

set_option Elab.async false

@[expose] public section

/-- The worker's `SCRATCH` cell. -/
abbrev cellOf (D : Disp) (c : Claim) : BitVec 64 := scratchCell (D.tbs c.worker) D.off

/-- **What the growth needs of a dispatch beside `Site`.** -/
structure GrowOk [Kraken.Labels] (D : Disp) {κ : SrcKind} (y : GJob κ) : Prop where
  room : D.rt.budget + 640 ≤ D.S
  cells : CellsGot D.T D.tbs D.off
  small : y.gp.g ≤ 18
  fits : y.need ≤ 2 ^ 61

/-- The RSP at the entries of the allocator's functions. -/
def gbase (m0 : MachineData) : BitVec 64 := fr m0 0 - 128#64

/-- **What holds at every boundary from the borrow on**: the claim's entry, the claim's bytes as at the dispatch, and
the frame. -/
structure Still [Kraken.Labels] (D : Disp) {κ : SrcKind} (y : GJob κ) (c : Claim) (m0 : MachineData) (d : DataMem) :
    Prop where
  pre : ClaimPre D.S D.job D.cell (fun _ => True) (fun _ => False) (fun _ _ => True) c m0
  stk : rspOf m0 = D.stk c.worker
  mem : ∀ q, y.R q ∨ y.W c q → d.get? q = D.mem.get? q
  frame : Frame y m0 (cellOf D c) d

/-- **The closure's call of `do_reserve_and_handle`**, for the lines `line`, with the callee-saved registers `sv`. -/
def resOf [Host] (k : Nat) (m0 : MachineData) (cell : BitVec 64) (line : BitVec 64 × Nat) (sv : Reg64 → BitVec 64) :
    ReservePcsSeg.Res where
  base := gbase m0
  cell := cell + 8#64
  ret := (Host.addrOf (k + 1608)).toBitVec
  cap := BitVec.ofNat 64 line.2
  ptr := line.1
  sv := sv

/-- **The numbers of a growth**: the capacity is too small, the new capacity `nc` is enough; and the closure's registers
that the growth keeps. -/
structure Nums {κ : SrcKind} (y : GJob κ) (line : BitVec 64 × Nat) (len : Nat) (sv : Reg64 → BitVec 64)
    (nc : BitVec 64) : Prop where
  short : 8 * len < y.need
  few : line.2 < (y.need + 7) / 8
  le : len ≤ line.2
  enough : (y.need + 7) / 8 ≤ nc.toNat
  small : 64 * nc.toNat + 64 ≤ 2 ^ 63
  rbx : sv .rbx = BitVec.ofNat 64 ((y.need + 7) / 8)
  r13 : sv .r13 = BitVec.ofNat 64 y.need
  r14 : sv .r14 = BitVec.ofNat 64 len
  r15 : sv .r15 = BitVec.ofNat 64 ((y.need + 7) / 8 - len)

/-- **At the return of `posix_memalign`** in `finish_grow` (placed at `kf`), for the old capacity 0 (98) or not (66).
`do_reserve_and_handle` is placed at `ka`. -/
structure Asked [Host] (k ka kf : Nat) {κ : SrcKind} (y : GJob κ) (m0 : MachineData) (cell : BitVec 64)
    (line : BitVec 64 × Nat) (len : Nat) (sv : Reg64 → BitVec 64) (nc : BitVec 64) (st : MachineState) : Prop where
  rsp : rspOf st.data = gbase m0 + 8#64
  scr : ScratchF st.data.dmem cell line (2 ^ 64 - 1) len
  nums : Nums y line len sv nc
  place : (line.2 = 0 ∧ st.pc = Host.addrOf (kf + 98) ∧
      ReservePcsSeg.Mid (resOf k m0 cell line sv) ka nc 64#64 (sv .r12) st.data) ∨
    (line.2 ≠ 0 ∧ st.pc = Host.addrOf (kf + 66) ∧
      ReservePcsSeg.Mid (resOf k m0 cell line sv) ka nc 64#64 64#64 st.data ∧
      ReservePcsSeg.W8 st.data.dmem (gbase m0 + 24#64) (BitVec.ofNat 64 line.2))

/-- **The cell while its lines are not in place**: the borrow flag, the length, the state byte. -/
def Bare (d : DataMem) (cell : BitVec 64) (len : Nat) : Prop :=
  WordAt d cell 8 (2 ^ 64 - 1) ∧ WordAt d (cell + 24#64) 8 len ∧ (∃ s, WordAt d (cell + 32#64) 1 s ∧ (s = 0 ∨ s = 1)) ∧
    Mapped d cell scratchCellBytes ∧ NoWrap cell scratchCellBytes

/-- **At the return of `free`** of the old lines `line`; the new block is at `q`. -/
structure Freed [Host] (k ka kf : Nat) {κ : SrcKind} (y : GJob κ) (m0 : MachineData) (cell : BitVec 64)
    (line : BitVec 64 × Nat) (len : Nat) (sv : Reg64 → BitVec 64) (nc q : BitVec 64) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (kf + 80)
  rsp : rspOf st.data = gbase m0 + 8#64
  bare : Bare st.data.dmem cell len
  nums : Nums y line len sv nc
  mid : ReservePcsSeg.Mid (resOf k m0 cell line sv) ka nc 64#64 q st.data
  align : q.toNat % 64 = 0

/-- **Boundary 3**: the lines are ready; or `posix_memalign` returned, with the block `(q, 64 * nc)` or with none. -/
def Rest3 [Host] (k ka kf : Nat) (D : Disp) {κ : SrcKind} (y : GJob κ) (c : Claim) (m0 : MachineData)
    (tk : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  Still D y c m0 st.data.dmem ∧ ∃ line len, (tk = lineTok line ∧ Ready k y m0 (cellOf D c) line len st) ∨
    ∃ sv nc, Asked k ka kf y m0 (cellOf D c) line len sv nc st ∧
      ((tk = lineTok line ∧ (reg st.data .rax).setWidth 32 ≠ 0#32) ∨
        ∃ q, tk = (q, 64 * nc.toNat) :: lineTok line ∧ (reg st.data .rax).setWidth 32 = 0#32 ∧
          ReservePcsSeg.W8 st.data.dmem (gbase m0 + 16#64) q ∧ q.toNat % 64 = 0)

/-- **Boundary 4**: the lines are ready; or `free` took the old lines, and the worker holds the new block only. -/
def Rest4 [Host] (k ka kf : Nat) (D : Disp) {κ : SrcKind} (y : GJob κ) (c : Claim) (m0 : MachineData)
    (tk : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  Still D y c m0 st.data.dmem ∧ ((∃ line len, tk = lineTok line ∧ Ready k y m0 (cellOf D c) line len st) ∨
    ∃ line len sv nc q, tk = [(q, 64 * nc.toNat)] ∧ Freed k ka kf y m0 (cellOf D c) line len sv nc q st)

end

public section

/-! ## The bytes below the closure's frame -/

section
variable {m0 : MachineData} {N : Nat}

theorem gbase_sub (m0 : MachineData) : gbase m0 = rspOf m0 - BitVec.ofNat 64 640 := by
  unfold gbase fr
  bv_omega

theorem gbase_toNat (h0 : StackOk m0 N) (hN : 640 ≤ N) : (gbase m0).toNat = (rspOf m0).toNat - 640 := by
  obtain ⟨h1, -, -⟩ := h0
  rw [gbase_sub]
  exact ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)

/-- The closure's frame starts 128 bytes above. -/
theorem gbase_fr (m0 : MachineData) (o : Nat) : gbase m0 + BitVec.ofNat 64 (128 + o) = fr m0 o := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  show fr m0 0 - 128#64 + 128#64 + BitVec.ofNat 64 o = _
  rw [BitVec.sub_add_cancel, fr_add, Nat.zero_add]

/-- **The bytes from `S` below `gbase` up to the closure's return address** are on the claim's stack. -/
theorem low_stk (h0 : StackOk m0 N) {S : Nat} (hS : S + 640 ≤ N) {i : Nat} (hi : i < S + 648) :
    scratchRet m0 N (gbase m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 i) := by
  have hb := gbase_toNat h0 (by omega)
  obtain ⟨h1, h2, -⟩ := h0
  have e0 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := N) h1
  have e1 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := gbase m0) (n := S) (by omega)
  have e2 : (gbase m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 640 - S + i := by
    rw [BitVec.toNat_add, e1, hb, BitVec.toNat_ofNat]
    omega
  unfold scratchRet
  rw [NativeRustcX64.Sym.inRange_iff (by rw [e0]; omega), e0, e2]
  omega

/-- The frames' bytes are on the claim's stack. -/
theorem gbase_stk (h0 : StackOk m0 N) (hN : 640 ≤ N) {o : Nat} (ho : o < 648) :
    scratchRet m0 N (gbase m0 + BitVec.ofNat 64 o) := by
  have h := low_stk h0 (S := 0) (by omega) (i := o) (by omega)
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at h

/-- The frames' bytes from `gbase` on are above the stack of a callee entered there. -/
theorem gbase_above (h0 : StackOk m0 N) {S : Nat} (hS : S + 640 ≤ N) {m : MachineData} (hr : rspOf m = gbase m0)
    {o : Nat} (ho : o < 648) : ¬ scratch m S (gbase m0 + BitVec.ofNat 64 o) := by
  have hb := gbase_toNat h0 (by omega)
  obtain ⟨h1, h2, -⟩ := h0
  have e1 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := gbase m0) (n := S) (by omega)
  have e2 : (gbase m0 + BitVec.ofNat 64 o).toNat = (rspOf m0).toNat - 640 + o := by
    rw [BitVec.toNat_add, hb, BitVec.toNat_ofNat]
    omega
  unfold scratch
  rw [hr, NativeRustcX64.Sym.inRange_iff (by rw [e1]; omega), e1, e2]
  omega

/-- From offset 8 on, they are off its return address too. -/
theorem gbase_off_ret (h0 : StackOk m0 N) {S : Nat} (hS : S + 640 ≤ N) {m : MachineData} (hr : rspOf m = gbase m0)
    {o : Nat} (h8 : 8 ≤ o) (ho : o < 648) : ¬ scratchRet m S (gbase m0 + BitVec.ofNat 64 o) := by
  have hb := gbase_toNat h0 (by omega)
  obtain ⟨h1, h2, -⟩ := h0
  have e1 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := gbase m0) (n := S) (by omega)
  have e2 : (gbase m0 + BitVec.ofNat 64 o).toNat = (rspOf m0).toNat - 640 + o := by
    rw [BitVec.toNat_add, hb, BitVec.toNat_ofNat]
    omega
  unfold scratchRet
  rw [hr, NativeRustcX64.Sym.inRange_iff (by rw [e1]; omega), e1, e2]
  omega

end

/-! ## The scratch's cell -/

section
variable {d d' : DataMem} {cell : BitVec 64} {line : BitVec 64 × Nat} {f len : Nat}

/-- A word of the cell where the cell's bytes agree. -/
theorem cell_word {o n v : Nat} (h : WordAt d (cell + BitVec.ofNat 64 o) n v)
    (he : ∀ q, InRange cell scratchCellBytes q → d'.get? q = d.get? q) (ho : o + n ≤ scratchCellBytes) :
    WordAt d' (cell + BitVec.ofNat 64 o) n v :=
  h.of_agree fun i hi => he _ (LocalJob.inRange_add (by omega) (by decide))

/-- The borrowed scratch where its cell agrees and its lines are data memory. -/
theorem scratchF_congr (h : ScratchF d cell line f len)
    (he : ∀ q, InRange cell scratchCellBytes q → d'.get? q = d.get? q) (hm : Mapped d' line.1 (lineBytes * line.2)) :
    ScratchF d' cell line f len := by
  obtain ⟨h0, h8, h16, ⟨h24, hl⟩, ⟨s, h32, hs⟩, hal, hnw, -, hcm, hcn⟩ := h
  refine ⟨h0.of_agree fun i hi => he _ (LocalJob.inRange_add0 (by unfold scratchCellBytes; omega) (by decide)),
    cell_word (o := 8) h8 he (by decide), cell_word (o := 16) h16 he (by decide),
    ⟨cell_word (o := 24) h24 he (by decide), hl⟩, ⟨s, cell_word (o := 32) h32 he (by decide), hs⟩, hal, hnw, hm,
    fun i hi => ?_, hcn⟩
  rw [he _ (LocalJob.inRange_add0 hi (by decide))]
  exact hcm i hi

theorem Bare.congr (h : Bare d cell len) (he : ∀ q, InRange cell scratchCellBytes q → d'.get? q = d.get? q) :
    Bare d' cell len := by
  obtain ⟨h0, h24, ⟨s, h32, hs⟩, hcm, hcn⟩ := h
  refine ⟨h0.of_agree fun i hi => he _ (LocalJob.inRange_add0 (by unfold scratchCellBytes; omega) (by decide)),
    cell_word (o := 24) h24 he (by decide), ⟨s, cell_word (o := 32) h32 he (by decide), hs⟩, fun i hi => ?_, hcn⟩
  rw [he _ (LocalJob.inRange_add0 hi (by decide))]
  exact hcm i hi

theorem Bare.of_scratchF (h : ScratchF d cell line (2 ^ 64 - 1) len) : Bare d cell len :=
  ⟨h.1, h.2.2.2.1.1, h.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2⟩

/-- **The new lines in the cell**: its capacity and pointer written, the rest kept. -/
theorem Bare.fill (h : Bare d cell len) (hk : Kept d d')
    (hs : ∀ o < scratchCellBytes, (o < 8 ∨ 24 ≤ o) →
      d'.get? (cell + BitVec.ofNat 64 o) = d.get? (cell + BitVec.ofNat 64 o))
    (hc : WordAt d' (cell + 8#64) 8 line.2) (hp : WordAt d' (cell + 16#64) 8 line.1.toNat) (hl : len ≤ line.2)
    (hal : line.1.toNat % lineBytes = 0) (hnw : NoWrap line.1 (lineBytes * line.2))
    (hm : Mapped d' line.1 (lineBytes * line.2)) : ScratchF d' cell line (2 ^ 64 - 1) len := by
  obtain ⟨h0, h24, ⟨s, h32, hs'⟩, hcm, hcn⟩ := h
  have w : ∀ (o n v : Nat), o + n ≤ scratchCellBytes → 24 ≤ o → WordAt d (cell + BitVec.ofNat 64 o) n v →
      WordAt d' (cell + BitVec.ofNat 64 o) n v := fun o n v h1 h2 hw => hw.of_agree fun i hi => by
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact hs _ (by omega) (by omega)
  exact ⟨h0.of_agree fun i hi => hs i (by unfold scratchCellBytes; omega) (by omega), hc, hp,
    ⟨w 24 8 _ (by decide) (by decide) h24, hl⟩, ⟨s, w 32 1 _ (by decide) (by decide) h32, hs'⟩, hal, hnw, hm,
    fun i hi => hk _ (hcm i hi), hcn⟩

end

/-! ## Stability -/

section
variable [Kraken.Labels] {D : Disp} {κ : SrcKind} {y : GJob κ} {c : Claim} {m0 : MachineData}

/-- What is still, stays so where the claim's bytes and its frame agree. -/
theorem Still.move {d d' : DataMem} (h : Still D y c m0 d) (hs : ∀ q, y.R q ∨ y.W c q → d'.get? q = d.get? q)
    (hf : ∀ o, 32 ≤ o → o < 520 → d'.get? (fr m0 o) = d.get? (fr m0 o)) : Still D y c m0 d' :=
  ⟨h.pre, h.stk, fun q hq => (hs q hq).trans (h.mem q hq), h.frame.move hf⟩

end

section
variable [Host] {k ka kf : Nat} {D : Disp} {κ : SrcKind} {y : GJob κ} {c : Claim} {m0 : MachineData}

/-- The lines ready, where the frame and the cell agree and the lines are data memory. -/
theorem Ready.stable {cell : BitVec 64} {line : BitVec 64 × Nat} {len : Nat} {st : MachineState} {M : DataMem}
    (h : Ready k y m0 cell line len st) (hf : ∀ o, 32 ≤ o → o < 520 → M.get? (fr m0 o) = st.data.dmem.get? (fr m0 o))
    (hc : ∀ q, InRange cell scratchCellBytes q → M.get? q = st.data.dmem.get? q)
    (hm : Mapped M line.1 (lineBytes * line.2)) :
    Ready k y m0 cell line len ⟨{ st.data with dmem := M }, st.pc⟩ :=
  ⟨h.rsp, h.df, h.frame.move hf, scratchF_congr h.scr hc hm, h.place⟩

/-- The registers and the frames of `finish_grow`, where the frames' bytes agree. -/
theorem mid_stable {x : ReservePcsSeg.Res} {nc bp v : BitVec 64} {m : MachineData} {M : DataMem}
    (h : ReservePcsSeg.Mid x ka nc bp v m) (hb : ∀ o, 32 ≤ o → o < 136 →
      M.get? (x.base + BitVec.ofNat 64 o) = m.dmem.get? (x.base + BitVec.ofNat 64 o)) :
    ReservePcsSeg.Mid x ka nc bp v { m with dmem := M } :=
  h.move (fun _ _ => rfl) h.df hb

omit [Host] in
/-- The lines of a token are data memory where its blocks are. -/
theorem lines_mapped {M : DataMem} {line : BitVec 64 × Nat} (h : ∀ b ∈ lineTok line, Mapped M b.1 b.2) :
    Mapped M line.1 (lineBytes * line.2) := fun i hi => by
  have hp : 0 < line.2 := Nat.pos_of_ne_zero fun h0 => by
    rw [h0] at hi
    exact Nat.not_lt_zero _ hi
  refine h (lineBlock line) ?_ i hi
  unfold lineTok
  rw [ite_eq_left hp]
  exact List.mem_singleton_self _

variable {tk : List (BitVec 64 × Nat)} {st : MachineState} {M : DataMem}

/-- **Boundary 3 is stable.** -/
theorem Rest3.stable (hN : 640 ≤ D.S) (hco : ClaimOf D.T D.job.tasks c) (h : Rest3 k ka kf D y c m0 tk st)
    (hm : ∀ b ∈ tk, Mapped M b.1 b.2)
    (hag : ∀ q, D.Local q ∨ y.R q ∨ y.W c q ∨ Scr D.tbs D.off c.worker tk q → M.get? q = st.data.dmem.get? q) :
    Rest3 k ka kf D y c m0 tk ⟨{ st.data with dmem := M }, st.pc⟩ := by
  obtain ⟨S, line, len, h⟩ := h
  have hs0 : StackOk m0 D.S := S.pre.2.2.2.1
  have hst : ∀ o, o < 648 → M.get? (gbase m0 + BitVec.ofNat 64 o) =
      st.data.dmem.get? (gbase m0 + BitVec.ofNat 64 o) := fun o ho =>
    hag _ (.inl (LocalJob.scratch_local S.stk hco (gbase_stk hs0 hN ho)))
  have hf : ∀ o, 32 ≤ o → o < 520 → M.get? (fr m0 o) = st.data.dmem.get? (fr m0 o) := fun o _ ho => by
    rw [← gbase_fr]
    exact hst _ (by omega)
  have hc : ∀ q, InRange (cellOf D c) scratchCellBytes q → M.get? q = st.data.dmem.get? q := fun q hq =>
    hag q (.inr (.inr (.inr (.inl hq))))
  refine ⟨S.move (fun q hq => hag q (.inr (hq.imp_right .inl))) hf, line, len, ?_⟩
  rcases h with ⟨ht, R⟩ | ⟨sv, nc, A, h⟩
  · exact .inl ⟨ht, R.stable hf hc (lines_mapped fun b hb => hm b (by rwa [ht]))⟩
  · have hln : Mapped M line.1 (lineBytes * line.2) := lines_mapped fun b hb => hm b (by
      rcases h with ⟨ht, -⟩ | ⟨q, ht, -⟩
      · rwa [ht]
      · rw [ht]
        exact List.mem_cons_of_mem _ hb)
    have w8 : ∀ (o : Nat) (v : BitVec 64), o + 8 ≤ 648 →
        ReservePcsSeg.W8 st.data.dmem (gbase m0 + BitVec.ofNat 64 o) v →
        ReservePcsSeg.W8 M (gbase m0 + BitVec.ofNat 64 o) v := fun o v ho hw => hw.move fun i hi => by
      rw [ProverAsm.Runtime.add_ofNat_add]
      exact hst _ (by omega)
    refine .inr ⟨sv, nc, ⟨A.rsp, scratchF_congr A.scr hc hln, A.nums, ?_⟩, ?_⟩
    · rcases A.place with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩
      · exact .inl ⟨h1, h2, mid_stable h3 fun o _ ho => hst o (by omega)⟩
      · exact .inr ⟨h1, h2, mid_stable h3 fun o _ ho => hst o (by omega), w8 24 _ (by decide) h4⟩
    · exact h.imp id fun ⟨q, h1, h2, h3, h4⟩ => ⟨q, h1, h2, w8 16 _ (by decide) h3, h4⟩

/-- **Boundary 4 is stable.** -/
theorem Rest4.stable (hN : 640 ≤ D.S) (hco : ClaimOf D.T D.job.tasks c) (h : Rest4 k ka kf D y c m0 tk st)
    (hm : ∀ b ∈ tk, Mapped M b.1 b.2)
    (hag : ∀ q, D.Local q ∨ y.R q ∨ y.W c q ∨ Scr D.tbs D.off c.worker tk q → M.get? q = st.data.dmem.get? q) :
    Rest4 k ka kf D y c m0 tk ⟨{ st.data with dmem := M }, st.pc⟩ := by
  obtain ⟨S, h⟩ := h
  have hs0 : StackOk m0 D.S := S.pre.2.2.2.1
  have hst : ∀ o, o < 648 → M.get? (gbase m0 + BitVec.ofNat 64 o) =
      st.data.dmem.get? (gbase m0 + BitVec.ofNat 64 o) := fun o ho =>
    hag _ (.inl (LocalJob.scratch_local S.stk hco (gbase_stk hs0 hN ho)))
  have hf : ∀ o, 32 ≤ o → o < 520 → M.get? (fr m0 o) = st.data.dmem.get? (fr m0 o) := fun o _ ho => by
    rw [← gbase_fr]
    exact hst _ (by omega)
  have hc : ∀ q, InRange (cellOf D c) scratchCellBytes q → M.get? q = st.data.dmem.get? q := fun q hq =>
    hag q (.inr (.inr (.inr (.inl hq))))
  refine ⟨S.move (fun q hq => hag q (.inr (hq.imp_right .inl))) hf, ?_⟩
  rcases h with ⟨line, len, ht, R⟩ | ⟨line, len, sv, nc, q, ht, F⟩
  · exact .inl ⟨line, len, ht, R.stable hf hc (lines_mapped fun b hb => hm b (by rwa [ht]))⟩
  · exact .inr ⟨line, len, sv, nc, q, ht, F.pc, F.rsp, F.bare.congr hc, F.nums,
      mid_stable F.mid fun o _ ho => hst o (by omega), F.align⟩

end

/-! ## The premises of `ReservePcsSeg` -/

section
variable [Host] {k : Nat} {D : Disp} {κ : SrcKind} {y : GJob κ} {c : Claim} {m0 : MachineData}
  {γ : Ghost} {cell : BitVec 64}
  {line : BitVec 64 × Nat} {sv : Reg64 → BitVec 64}

/-- **The frames, the cell and the GOT slots** of a growth, in a memory `d` with the runtime's slots. -/
theorem room_of {d : DataMem} {σ : RtState} {N : Nat} (hgot : GotSlots σ d) (h0 : StackOk m0 N) (hN : 640 ≤ N)
    (hst : ∀ q, scratchRet m0 N q → (d.get? q).isSome ∧ GotApart q 1) (hcm : Mapped d cell scratchCellBytes)
    (hcn : NoWrap cell scratchCellBytes) (hap : ∀ q, InRange cell scratchCellBytes q → ¬ scratchRet m0 N q) :
    ReservePcsSeg.Room (resOf k m0 cell line sv) d := by
  have hb := gbase_toNat h0 hN
  have h1 := h0.1
  have h2 := h0.2.1
  have hc40 : cell.toNat + 40 ≤ 2 ^ 64 := hcn
  have stk : ∀ i < 136, scratchRet m0 N (gbase m0 + BitVec.ofNat 64 i) := fun i hi => gbase_stk h0 hN (by omega)
  refine ⟨fun i hi => (hst _ (stk i hi)).1, ?_, fun i hi => ?_, ?_, ?_, fun l hl => ?_⟩
  · show (gbase m0).toNat + 136 ≤ 2 ^ 64
    omega
  · show (d.get? (cell + 8#64 + BitVec.ofNat 64 i)).isSome
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact hcm _ (by unfold scratchCellBytes; omega)
  · show (cell + BitVec.ofNat 64 8).toNat + 16 ≤ 2 ^ 64
    rw [toNat_add_ofNat _ 8 (by omega)]
    omega
  · refine ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun i hi hin => ?_
    exact hap _ (BarFix.sub (k := 8) hin (by decide) (by decide)) (stk i hi)
  · have hl' : l ∈ runtimeSyms := by
      simp only [ReservePcsSeg.got3, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl | rfl <;> decide
    obtain ⟨g1, g2, -⟩ := hgot.1 l hl'
    have hw := ReservePcsSeg.W8.of_wordAt g1
    rw [ProverX64V3Clmul.Trace.ofNat_toNat'] at hw
    refine ⟨hw, g2, ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun i hi hin => ?_⟩
    refine (hst _ (stk i hi)).2 l hl' _ hin ?_
    rw [BarFix.at_off]
    exact BarFix.self _

/-- **A claim's steps have the growth's own bytes.** -/
theorem acc_of (h0 : StackOk m0 D.S) (hN : 640 ≤ D.S) (h16 : (rspOf m0).toNat % 16 = 8) :
    ReservePcsSeg.Acc (X64.Conf.claim D.rt (jRd D True (fun _ => y.R) y.W c m0 γ) (jWr D True y.W c m0 γ))
      (resOf k m0 (cellOf D c) line sv) where
  al := by
    show (gbase m0).toNat % 16 = 8
    rw [gbase_toNat h0 hN]
    have := h0.1
    omega
  frame i hi := by
    have h : jWr D True y.W c m0 γ (gbase m0 + BitVec.ofNat 64 i) := .inr (.inl (gbase_stk h0 hN (by omega)))
    exact ⟨.inr (.inr h), h⟩
  cell i hi := by
    have h : jWr D True y.W c m0 γ (cellOf D c + BitVec.ofNat 64 8 + BitVec.ofNat 64 i) :=
      .inr (.inr (.inl ⟨trivial, LocalJob.inRange_add (by unfold scratchCellBytes; omega) (by decide)⟩))
    exact ⟨.inr (.inr h), h⟩
  got l hl i hi := by
    refine .inl (.inr ⟨l, ?_, ProverAsm.Runtime.inRange_ofLt hi⟩)
    simp only [ReservePcsSeg.got3, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> decide

end

/-! ## What a call of the allocator leaves as it was -/

section
variable [Host] {D : Disp} {κ : SrcKind} {y : GJob κ} {c : Claim} {m0 : MachineData} {γ : Ghost} {d : DataMem} {S : Nat}
  {m m' : MachineData} {σ' : RtState} {G Rel : BitVec 64 → Prop}

/-- **The frames above the allocator's**, from offset 32 on, for a call that takes the frames' first 32 bytes or memory
that the runtime could hand out. -/
theorem base_call (h : Site D y) (hco : ClaimOf D.T D.job.tasks c) (hstk : rspOf m0 = D.stk c.worker)
    (h0 : StackOk m0 D.S) (hS : S + 640 ≤ D.S) (hc : SegCall D True y.W c m0 γ d S m)
    (hp : RtPostRel D.rt S γ.rt σ' G Rel m m') (hr : rspOf m = gbase m0)
    (hG : ∀ q, G q → InRange (gbase m0 + 16#64) 8 q ∨ RtMem D.σ D.T D.lines D.mem q) {o : Nat} (h8 : 8 ≤ o)
    (hx : o < 16 ∨ 24 ≤ o) (ho : o < 648) :
    m'.dmem.get? (gbase m0 + BitVec.ofNat 64 o) = m.dmem.get? (gbase m0 + BitVec.ofNat 64 o) := by
  have hs := gbase_stk h0 (by omega) ho
  have hf := hc.foot _ (.inr (.inl hs))
  refine post_keep hp (hc.kept _ hf.2.1) hf.2.2.1 (gbase_above h0 hS hr ho) fun hg => ?_
  rcases hG _ hg with h' | h'
  · unfold InRange at h'
    bv_omega
  · exact h.ok.loc_src (LocalJob.scratch_local hstk hco hs) (src_iff.2 h')

/-- **The worker's cell**, for such a call. -/
theorem cell_call (h : Site D y) (hco : ClaimOf D.T D.job.tasks c) (hstk : rspOf m0 = D.stk c.worker)
    (h0 : StackOk m0 D.S) (hS : S + 640 ≤ D.S) (hc : SegCall D True y.W c m0 γ d S m)
    (hp : RtPostRel D.rt S γ.rt σ' G Rel m m')
    (hG : ∀ q, G q → InRange (gbase m0 + 16#64) 8 q ∨ RtMem D.σ D.T D.lines D.mem q) {q : BitVec 64}
    (hq : InRange (cellOf D c) scratchCellBytes q) : m'.dmem.get? q = m.dmem.get? q := by
  have hf := hc.foot q (.inr (.inr (.inl ⟨trivial, hq⟩)))
  have hl := h.ok.cell_loc hco.2.2 hq
  refine post_keep hp (hc.kept _ hf.2.1) hf.2.2.1
    (fun hs => hl (LocalJob.scratch_local hstk hco (hc.sub q (BarFix.toRet hs)))) fun hg => ?_
  rcases hG q hg with h' | h'
  · refine hl (LocalJob.scratch_local hstk hco ?_)
    rw [← BarFix.at_off (gbase m0 + 16#64) q, ProverAsm.Runtime.add_ofNat_add]
    exact gbase_stk h0 (by omega) (by
      have : (q - (gbase m0 + BitVec.ofNat 64 16)).toNat < 8 := h'
      omega)
  · exact h.ok.cell_src hco.2.2 hq (src_iff.2 h')

/-- **The claim's bytes and its frame**, for such a call. -/
theorem Still.call (h : Site D y) (hco : ClaimOf D.T D.job.tasks c) (hS : S + 640 ≤ D.S) (hpl : Solid D γ d)
    (hc : SegCall D True y.W c m0 γ d S m) (hp : RtPostRel D.rt S γ.rt σ' G Rel m m') (hr : rspOf m = gbase m0)
    (hG : ∀ q, G q → InRange (gbase m0 + 16#64) 8 q ∨ RtMem D.σ D.T D.lines D.mem q)
    (hm : Still D y c m0 m.dmem) : Still D y c m0 m'.dmem := by
  have h0 : StackOk m0 D.S := hm.pre.2.2.2.1
  refine hm.move (fun q hq => ?_) fun o h32 ho => ?_
  · obtain ⟨u1, u2, u3, -⟩ := h.use hq
    obtain ⟨p1, p2, -⟩ := hpl q u2 u3
    refine post_keep hp (hc.kept _ p1) p2
      (fun hs => u1 (LocalJob.scratch_local hm.stk hco (hc.sub q (BarFix.toRet hs)))) fun hg => ?_
    rcases hG q hg with h' | h'
    · refine u1 (LocalJob.scratch_local hm.stk hco ?_)
      rw [← BarFix.at_off (gbase m0 + 16#64) q, ProverAsm.Runtime.add_ofNat_add]
      exact gbase_stk h0 (by omega) (by
        have : (q - (gbase m0 + BitVec.ofNat 64 16)).toNat < 8 := h'
        omega)
    · exact u3 h'
  · rw [← gbase_fr]
    exact base_call h hco hm.stk h0 hS hc hp hr hG (by omega) (by omega) (by omega)

end

end

#guard_axioms Rest3.stable
#guard_axioms Rest4.stable
#guard_axioms Still.call

end ProverX64V3Clmul.Ntt.GatheredRun
