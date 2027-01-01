module

public import ProverX64V3Clmul.Ntt.Transpose.JobReg
public import ProverX64V3Clmul.Ntt.GatheredRun.GrowStates
import ProverAsm.Heavy

/-!
# `transpose_lane_major`'s job: the boundaries inside the growth of a worker's lines

`do_reserve_and_handle` calls the allocator, so a claim's segments end inside it. There the closure waits for its
return. `Caller` is the closure seen from inside: the cut at the return, for each state with the callee-saved registers
and the frame. `ReservePcsSeg.Mid` is the state of the allocator's own frames. They start 304 bytes below the claim's
entry (`gb`).

- `Asked`: at the return of `posix_memalign`, with the new block or without one.
- `Grown`: at the return of `free`, or of `posix_memalign` for the old capacity 0: the new block alone is in the
  worker's hands.
- `Bd2`, `Bd3`: these boundaries, or the next tile (`Nx`) for a tile whose lines were enough.
- `call_keep`: what a call of the allocator leaves as it was.

**No bound on a tile's size** is a premise. The tile is in the output, which does not wrap around (`Site.chunk_le`). For
new lines that do not fit in `2 ^ 63` bytes the run is at `handle_error`, a stop.
-/

namespace ProverX64V3Clmul.Ntt.Transpose

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Runtime.X64
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegQuiet ProverX64V3Clmul.Runtime.SegAlloc
open ProverX64V3Clmul.Ntt.GatheredRun (Bare scratchF_congr lines_mapped)

set_option Elab.async false

@[expose] public section

/-- The RSP at the entries of the allocator's functions. -/
def gb (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 304

/-- The lines that a tile needs. -/
def TCapture.need (t : TCapture) : Nat := (t.chunk + 7) / 8

/-- The worker's `SCRATCH` cell. -/
abbrev cellAt (D : Disp) (c : Claim) : BitVec 64 := scratchCell (D.tbs c.worker) D.off

/-- **What holds of claim `c` in tile `u`** at each boundary, whatever its scratch. -/
structure Still [Kraken.Labels] (D : Disp) (t : TCapture) (c : Claim) (m0 : MachineData) (u : Nat) (d : DataMem) :
    Prop where
  pre : ClaimPre D.S D.job D.cell (fun _ => True) (fun _ => False) (fun _ _ => True) c m0
  stk : rspOf m0 = D.stk c.worker
  mem : ∀ q, Shared t D.job.data q → d.get? q = D.mem.get? q
  lo : c.start ≤ u
  hi : u < c.stop
  done : ∀ i, c.start ≤ i → i < u → ∀ j < t.chunk, BytesAt d (t.outAddr i j) (t.tileBytes D.mem i j)

/-- **The closure's call of `do_reserve_and_handle`**, for the lines `line`, with the callee-saved registers `sv`. -/
def resOf [Host] (k : Nat) (m0 : MachineData) (cell : BitVec 64) (line : BitVec 64 × Nat) (sv : Reg64 → BitVec 64) :
    ReservePcsSeg.Res where
  base := gb m0
  cell := cell + 8#64
  ret := (Host.addrOf (k + 379)).toBitVec
  cap := BitVec.ofNat 64 line.2
  ptr := line.1
  sv := sv

/-- **The closure while it waits for `do_reserve_and_handle`**, called with the length `len` in the memory `d`: at each
return with the callee-saved registers `sv` and the frame and the shared bytes as in `d`, it is at `c379`. -/
def Caller [Host] (k : Nat) (D : Disp) (t : TCapture) (c : Claim) (m0 : MachineData) (u len : Nat)
    (sv : Reg64 → BitVec 64) (d : DataMem) : Prop :=
  ∃ g, HG (gx D t c m0 u) g ∧ VG (gx D t c m0 u) g ∧ g 69 = BitVec.ofNat 64 len ∧
    g 70 = BitVec.ofNat 64 (t.need - len) ∧
    ∀ s : MachineData, (∀ r, calleeSaved r = true → s.regs.get64 r = sv r) →
      rspOf s = rspOf m0 - 176#64 + 8#64 →
      (∀ q, Own D t c m0 q → ¬ InRange (cellAt D c) scratchCellBytes q → s.dmem.get? q = d.get? q) →
      Mapped s.dmem (cellAt D c) scratchCellBytes → Anch k m0 (r16 m0) c379 g ⟨s, Host.addrOf (k + 379)⟩

/-- **The numbers of a growth**: the tile needs more words than the lines have, more lines than the capacity, and the
new capacity `nc` is enough. -/
structure Nums (t : TCapture) (line : BitVec 64 × Nat) (len : Nat) (nc : BitVec 64) : Prop where
  short : len * 8 < t.chunk
  few : line.2 < t.need
  le : len ≤ line.2
  enough : t.need ≤ nc.toNat
  small : 64 * nc.toNat + 64 ≤ 2 ^ 63

/-- **At the return of `posix_memalign`** in `finish_grow` (placed at `kf`), for the old capacity 0 (98) or not (66).
`do_reserve_and_handle` is placed at `ka`. -/
structure Asked [Host] (k ka kf : Nat) (t : TCapture) (m0 : MachineData) (cell : BitVec 64) (line : BitVec 64 × Nat)
    (len : Nat) (sv : Reg64 → BitVec 64) (nc : BitVec 64) (st : MachineState) : Prop where
  rsp : rspOf st.data = gb m0 + 8#64
  scr : ScratchF st.data.dmem cell line (2 ^ 64 - 1) len
  nums : Nums t line len nc
  place : (line.2 = 0 ∧ st.pc = Host.addrOf (kf + 98) ∧
      ReservePcsSeg.Mid (resOf k m0 cell line sv) ka nc 64#64 (sv .r12) st.data) ∨
    (line.2 ≠ 0 ∧ st.pc = Host.addrOf (kf + 66) ∧
      ReservePcsSeg.Mid (resOf k m0 cell line sv) ka nc 64#64 64#64 st.data ∧
      ReservePcsSeg.W8 st.data.dmem (gb m0 + 24#64) (BitVec.ofNat 64 line.2))

/-- **The new block `q` alone is in the worker's hands**: at the return of `free` of the old lines (80), or of
`posix_memalign` for the old capacity 0 (98). -/
structure Grown [Host] (k ka kf : Nat) (t : TCapture) (m0 : MachineData) (cell : BitVec 64) (line : BitVec 64 × Nat)
    (len : Nat) (sv : Reg64 → BitVec 64) (nc q : BitVec 64) (st : MachineState) : Prop where
  rsp : rspOf st.data = gb m0 + 8#64
  bare : Bare st.data.dmem cell len
  nums : Nums t line len nc
  align : q.toNat % 64 = 0
  place : (st.pc = Host.addrOf (kf + 80) ∧ ReservePcsSeg.Mid (resOf k m0 cell line sv) ka nc 64#64 q st.data) ∨
    (st.pc = Host.addrOf (kf + 98) ∧ ReservePcsSeg.Mid (resOf k m0 cell line sv) ka nc 64#64 (sv .r12) st.data ∧
      ReservePcsSeg.W8 st.data.dmem (gb m0 + 16#64) q ∧ (reg st.data .rax).setWidth 32 = 0#32)

/-- **After the segment from tile `u`'s start**: the tile is done, or `posix_memalign` returned, with the block
`(q, 64 * nc)` or with none. -/
def Bd2 [Host] (k ka kf : Nat) (D : Disp) (t : TCapture) (c : Claim) (m0 : MachineData) (u : Nat)
    (tk : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  Nx k D t c m0 (u + 1) tk st ∨ (Still D t c m0 u st.data.dmem ∧ ∃ line len sv nc,
    Caller k D t c m0 u len sv st.data.dmem ∧ Asked k ka kf t m0 (cellAt D c) line len sv nc st ∧
      ((tk = lineTok line ∧ (reg st.data .rax).setWidth 32 ≠ 0#32) ∨
        ∃ q, tk = (q, 64 * nc.toNat) :: lineTok line ∧ (reg st.data .rax).setWidth 32 = 0#32 ∧
          ReservePcsSeg.W8 st.data.dmem (gb m0 + 16#64) q ∧ q.toNat % 64 = 0))

/-- **`Bd2` where the allocation did not fail**: the tile is done, or `posix_memalign` returned with the block
`(q, 64 * nc)`. -/
def Bd2Ok [Host] (k ka kf : Nat) (D : Disp) (t : TCapture) (c : Claim) (m0 : MachineData) (u : Nat)
    (tk : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  Nx k D t c m0 (u + 1) tk st ∨ (Still D t c m0 u st.data.dmem ∧ ∃ line len sv nc,
    Caller k D t c m0 u len sv st.data.dmem ∧ Asked k ka kf t m0 (cellAt D c) line len sv nc st ∧
      ∃ q, tk = (q, 64 * nc.toNat) :: lineTok line ∧ (reg st.data .rax).setWidth 32 = 0#32 ∧
        ReservePcsSeg.W8 st.data.dmem (gb m0 + 16#64) q ∧ q.toNat % 64 = 0)

/-- **After the next segment**: the tile is done, or the worker holds the new block only. -/
def Bd3 [Host] (k ka kf : Nat) (D : Disp) (t : TCapture) (c : Claim) (m0 : MachineData) (u : Nat)
    (tk : List (BitVec 64 × Nat)) (st : MachineState) : Prop :=
  Nx k D t c m0 (u + 1) tk st ∨ (Still D t c m0 u st.data.dmem ∧ ∃ line len sv nc q,
    Caller k D t c m0 u len sv st.data.dmem ∧ tk = [(q, 64 * nc.toNat)] ∧
      Grown k ka kf t m0 (cellAt D c) line len sv nc q st)

end

public section

/-- **A tile's words** are in the output, so their bytes do not wrap around. -/
theorem Site.chunk_le [Kraken.Labels] {D : Disp} {t : TCapture} {c : Claim} (h : Site D t)
    (hco : ClaimOf D.T D.job.tasks c) : 8 * t.chunk ≤ 2 ^ 64 := by
  obtain ⟨-, -, -, hch, hol, -⟩ := h.geom
  have hnw : NoWrap t.out (8 * t.outLen) := h.nw (t.out, 8 * t.outLen) List.mem_cons_self
  have hrow : t.tileRows ≤ t.rows := by
    refine Nat.le_of_not_lt fun hlt => ?_
    have h0 : t.tiles = 0 := Nat.div_eq_of_lt hlt
    have h1 := hco.1
    have h2 := hco.2.1
    have h3 := h.tasks
    omega
  have hle : t.chunk ≤ t.outLen := by
    rw [hch, hol, Nat.mul_comm t.rowWords]
    exact Nat.mul_le_mul_right _ hrow
  unfold NoWrap at hnw
  omega

/-! ## The bytes below the closure's frame -/

section
variable {m0 : MachineData} {N : Nat}

theorem gb_toNat (h0 : StackOk m0 N) (hN : 304 ≤ N) : (gb m0).toNat = (rspOf m0).toNat - 304 :=
  ProverAsm.Commit.X64.toNat_sub_ofNat (Nat.le_trans hN h0.1)

/-- The closure's frame starts 128 bytes above. -/
theorem gb_fr (m0 : MachineData) (o : Nat) :
    gb m0 + BitVec.ofNat 64 (128 + o) = rspOf m0 - 176#64 + BitVec.ofNat 64 o := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  congr 1
  unfold gb
  bv_omega

/-- **The bytes from `S` below `gb` up to the claim's return address** are on the claim's stack. -/
theorem low_stk (h0 : StackOk m0 N) {S : Nat} (hS : S + 304 ≤ N) {i : Nat} (hi : i < S + 312) :
    scratchRet m0 N (gb m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 i) := by
  have hb := gb_toNat h0 (by omega)
  obtain ⟨h1, h2, -⟩ := h0
  have e0 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := rspOf m0) (n := N) h1
  have e1 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := gb m0) (n := S) (by omega)
  have e2 : (gb m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 i).toNat = (rspOf m0).toNat - 304 - S + i := by
    rw [BitVec.toNat_add, e1, hb, BitVec.toNat_ofNat]
    omega
  unfold scratchRet
  rw [NativeRustcX64.Sym.inRange_iff (by rw [e0]; omega), e0, e2]
  omega

/-- The frames' bytes are on the claim's stack. -/
theorem gb_stk (h0 : StackOk m0 N) (hN : 304 ≤ N) {o : Nat} (ho : o < 312) :
    scratchRet m0 N (gb m0 + BitVec.ofNat 64 o) := by
  have h := low_stk h0 (S := 0) (by omega) (i := o) (by omega)
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero] at h

/-- The frames' bytes from `gb` on are above the stack of a callee entered there. -/
theorem gb_above (h0 : StackOk m0 N) {S : Nat} (hS : S + 304 ≤ N) {m : MachineData} (hr : rspOf m = gb m0)
    {o : Nat} (ho : o < 312) : ¬ scratch m S (gb m0 + BitVec.ofNat 64 o) := by
  have hb := gb_toNat h0 (by omega)
  have h1 := h0.1
  have h2 := h0.2.1
  unfold scratch
  rw [hr]
  refine ReservePcsSeg.above_stack (n := 312) (by omega) ?_ ho
  unfold NoWrap
  omega

/-- From offset 8 on, they are off its return address too. -/
theorem gb_off_ret (h0 : StackOk m0 N) {S : Nat} (hS : S + 304 ≤ N) {m : MachineData} (hr : rspOf m = gb m0)
    {o : Nat} (h8 : 8 ≤ o) (ho : o < 312) : ¬ scratchRet m S (gb m0 + BitVec.ofNat 64 o) := by
  have hb := gb_toNat h0 (by omega)
  obtain ⟨h1, h2, -⟩ := h0
  have e1 := ProverAsm.Commit.X64.toNat_sub_ofNat (x := gb m0) (n := S) (by omega)
  have e2 : (gb m0 + BitVec.ofNat 64 o).toNat = (rspOf m0).toNat - 304 + o := by
    rw [BitVec.toNat_add, hb, BitVec.toNat_ofNat]
    omega
  unfold scratchRet
  rw [hr, NativeRustcX64.Sym.inRange_iff (by rw [e1]; omega), e1, e2]
  omega

end

/-! ## What stays -/

section
variable [Kraken.Labels] {D : Disp} {t : TCapture} {c : Claim} {m0 : MachineData} {u : Nat}

theorem Still.move {d d' : DataMem} (s : Still D t c m0 u d) (hsh : ∀ q, Shared t D.job.data q → d'.get? q = d.get? q)
    (hw : ∀ q, t.ClaimW c q → d'.get? q = d.get? q) : Still D t c m0 u d' :=
  ⟨s.pre, s.stk, fun q hq => (hsh q hq).trans (s.mem q hq), s.lo, s.hi, fun i h1 h2 j hj n hn => by
    have hn8 : n < 8 := by rwa [TCapture.length_tileBytes] at hn
    exact (hw _ ⟨i, h1, Nat.lt_trans h2 s.hi, TCapture.word_tile hj hn8⟩).trans (s.done i h1 h2 j hj n hn)⟩

theorem Base.still {tk : List (BitVec 64 × Nat)} {st : MachineState} (b : Base D t c m0 u tk st) (hu : u < c.stop) :
    Still D t c m0 u st.data.dmem := ⟨b.pre, b.stk, b.mem, b.lo, hu, b.done⟩

theorem Still.base {tk : List (BitVec 64 × Nat)} {st : MachineState} (s : Still D t c m0 u st.data.dmem)
    (hdf : st.data.df = false)
    (hl : ∃ line, ScratchAt st.data.dmem (scratchCell (D.tbs c.worker) D.off) line ∧ tk = lineTok line) :
    Base D t c m0 u tk st := ⟨s.pre, s.stk, s.mem, s.lo, s.done, hdf, hl⟩

end

section
variable [Host] {k ka kf : Nat} {D : Disp} {t : TCapture} {c : Claim} {m0 : MachineData} {γ : Ghost} {u : Nat}
  {line : BitVec 64 × Nat} {len : Nat} {sv : Reg64 → BitVec 64} {nc : BitVec 64}

theorem Caller.move {d d' : DataMem} (h : Caller k D t c m0 u len sv d)
    (hag : ∀ q, Own D t c m0 q → ¬ InRange (cellAt D c) scratchCellBytes q → d'.get? q = d.get? q) :
    Caller k D t c m0 u len sv d' := by
  obtain ⟨g, h1, h2, h3, h4, h5⟩ := h
  exact ⟨g, h1, h2, h3, h4, fun s a1 a2 a3 a4 => h5 s a1 a2 (fun q hq hc => (a3 q hq hc).trans (hag q hq hc)) a4⟩

/-- With `0` in EAX the allocation did not fail. -/
theorem Bd2.ok {tk : List (BitVec 64 × Nat)} {st : MachineState} (h : Bd2 k ka kf D t c m0 u tk st)
    (h0 : (reg st.data .rax).setWidth 32 = 0) : Bd2Ok k ka kf D t c m0 u tk st :=
  h.imp_right fun ⟨S, line, len, sv, nc, hc, A, h⟩ =>
    ⟨S, line, len, sv, nc, hc, A, h.resolve_left fun h => h.2 h0⟩

/-- A boundary inside the growth stays when other workers write. -/
theorem Bd2.stay {tk : List (BitVec 64 × Nat)} {st : MachineState} (h : Bd2 k ka kf D t c m0 u tk st) (hs : Site D t)
    (hco : ClaimOf D.T D.job.tasks c) {M : DataMem} (hm : ∀ b ∈ tk, Mapped M b.1 b.2)
    (hag : ∀ q, D.Local q ∨ Shared t D.job.data q ∨ t.ClaimW c q ∨ Scr D.tbs D.off c.worker tk q →
      M.get? q = st.data.dmem.get? q) : Bd2 k ka kf D t c m0 u tk ⟨{ st.data with dmem := M }, st.pc⟩ := by
  have hroom := hs.room
  rcases h with h | ⟨S, line, len, sv, nc, hc, A, h⟩
  · exact .inl (h.stay hs hco hm hag)
  have h0 : StackOk m0 D.S := S.pre.2.2.2.1
  have hbase : ∀ o < 312, M.get? (gb m0 + BitVec.ofNat 64 o) = st.data.dmem.get? (gb m0 + BitVec.ofNat 64 o) :=
    fun o ho => hag _ (.inl (LocalJob.scratch_local S.stk hco (gb_stk h0 (by omega) ho)))
  have w8 : ∀ {o : Nat} {v : BitVec 64}, o + 8 ≤ 312 → ReservePcsSeg.W8 st.data.dmem (gb m0 + BitVec.ofNat 64 o) v →
      ReservePcsSeg.W8 M (gb m0 + BitVec.ofNat 64 o) v := fun ho hw => hw.move fun i hi => by
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact hbase _ (by omega)
  have hlin : ∀ b ∈ lineTok line, Mapped M b.1 b.2 := by
    rcases h with ⟨rfl, -⟩ | ⟨q, rfl, -⟩
    · exact hm
    · exact fun b hb => hm b (List.mem_cons_of_mem _ hb)
  have mid : ∀ {v : BitVec 64}, ReservePcsSeg.Mid (resOf k m0 (cellAt D c) line sv) ka nc 64#64 v st.data →
      ReservePcsSeg.Mid (resOf k m0 (cellAt D c) line sv) ka nc 64#64 v { st.data with dmem := M } := fun h =>
    h.move (fun _ _ => rfl) h.df fun o _ ho => hbase o (by omega)
  refine .inr ⟨S.move (fun q hq => hag q (.inr (.inl hq))) fun q hq => hag q (.inr (.inr (.inl hq))),
    line, len, sv, nc, hc.move fun q hq _ => own_agree hs h0 S.stk hco hag q hq,
    ⟨A.rsp, scratchF_congr A.scr (fun q hq => hag q (.inr (.inr (.inr (.inl hq))))) (lines_mapped hlin), A.nums,
      A.place.imp (fun h => ⟨h.1, h.2.1, mid h.2.2⟩) fun h => ⟨h.1, h.2.1, mid h.2.2.1, w8 (by decide) h.2.2.2⟩⟩, ?_⟩
  exact h.imp id fun ⟨q, h1, h2, h3, h4⟩ => ⟨q, h1, h2, w8 (by decide) h3, h4⟩

/-- A boundary at the end of the growth stays when other workers write. -/
theorem Bd3.stay {tk : List (BitVec 64 × Nat)} {st : MachineState} (h : Bd3 k ka kf D t c m0 u tk st) (hs : Site D t)
    (hco : ClaimOf D.T D.job.tasks c) {M : DataMem} (hm : ∀ b ∈ tk, Mapped M b.1 b.2)
    (hag : ∀ q, D.Local q ∨ Shared t D.job.data q ∨ t.ClaimW c q ∨ Scr D.tbs D.off c.worker tk q →
      M.get? q = st.data.dmem.get? q) : Bd3 k ka kf D t c m0 u tk ⟨{ st.data with dmem := M }, st.pc⟩ := by
  have hroom := hs.room
  rcases h with h | ⟨S, line, len, sv, nc, q, hc, ht, G⟩
  · exact .inl (h.stay hs hco hm hag)
  have h0 : StackOk m0 D.S := S.pre.2.2.2.1
  have hbase : ∀ o < 312, M.get? (gb m0 + BitVec.ofNat 64 o) = st.data.dmem.get? (gb m0 + BitVec.ofNat 64 o) :=
    fun o ho => hag _ (.inl (LocalJob.scratch_local S.stk hco (gb_stk h0 (by omega) ho)))
  have mid : ∀ {v : BitVec 64}, ReservePcsSeg.Mid (resOf k m0 (cellAt D c) line sv) ka nc 64#64 v st.data →
      ReservePcsSeg.Mid (resOf k m0 (cellAt D c) line sv) ka nc 64#64 v { st.data with dmem := M } := fun h =>
    h.move (fun _ _ => rfl) h.df fun o _ ho => hbase o (by omega)
  refine .inr ⟨S.move (fun q hq => hag q (.inr (.inl hq))) fun q hq => hag q (.inr (.inr (.inl hq))),
    line, len, sv, nc, q, hc.move fun q hq _ => own_agree hs h0 S.stk hco hag q hq, ht,
    ⟨G.rsp, G.bare.congr fun q hq => hag q (.inr (.inr (.inr (.inl hq)))), G.nums, G.align,
      G.place.imp (fun h => ⟨h.1, mid h.2⟩) fun h => ⟨h.1, mid h.2.1, h.2.2.1.move fun i hi => ?_, h.2.2.2⟩⟩⟩
  rw [ProverAsm.Runtime.add_ofNat_add (a := gb m0) 16 i]
  exact hbase _ (by omega)

/-! ## The bytes of the growth's code -/

/-- **The bytes that the growth uses** are in memory and apart, at each state of the claim. -/
theorem room_of {d : DataMem} {σ : RtState} {cell : BitVec 64} {N : Nat} (hgot : GotSlots σ d) (h0 : StackOk m0 N)
    (hN : 304 ≤ N) (hst : ∀ q, scratchRet m0 N q → (d.get? q).isSome ∧ GotApart q 1)
    (hcm : Mapped d cell scratchCellBytes) (hcn : NoWrap cell scratchCellBytes)
    (hap : ∀ q, InRange cell scratchCellBytes q → ¬ scratchRet m0 N q) :
    ReservePcsSeg.Room (resOf k m0 cell line sv) d := by
  have hb := gb_toNat h0 hN
  have h1 := h0.1
  have h2 := h0.2.1
  have hc40 : cell.toNat + 40 ≤ 2 ^ 64 := hcn
  have stk : ∀ i < 136, scratchRet m0 N (gb m0 + BitVec.ofNat 64 i) := fun i hi => gb_stk h0 hN (by omega)
  refine ⟨fun i hi => (hst _ (stk i hi)).1, ?_, fun i hi => ?_, ?_, ?_, fun l hl => ?_⟩
  · show (gb m0).toNat + 136 ≤ 2 ^ 64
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

/-- **The growth's bytes are the claim's.** -/
theorem acc_of (h : Site D t) (h0 : StackOk m0 D.S) (h16 : (rspOf m0).toNat % 16 = 8) :
    ReservePcsSeg.Acc (jConf D t c m0 γ) (resOf k m0 (cellAt D c) line sv) where
  al := by
    have := h.room
    show (gb m0).toNat % 16 = 8
    rw [gb_toNat h0 (by omega)]
    have := h0.1
    omega
  frame i hi := by
    have hr := h.room
    have hw : (jConf D t c m0 γ).Wr (gb m0 + BitVec.ofNat 64 i) :=
      jConf_wr (.inr (.inl (gb_stk h0 (by omega) (by omega))))
    exact ⟨jConf_rd hw, hw⟩
  cell i hi := by
    have hw : (jConf D t c m0 γ).Wr (cellAt D c + BitVec.ofNat 64 8 + BitVec.ofNat 64 i) := jConf_wr
      (.inr (.inr (.inl ⟨trivial, LocalJob.inRange_add (by unfold scratchCellBytes; omega) (by decide)⟩)))
    exact ⟨jConf_rd hw, hw⟩
  got l hl i hi := by
    refine jConf_shared (.inr ⟨l, ?_, inRange_self hi⟩)
    simp only [ReservePcsSeg.got3, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> decide

/-- **`Room` at a state of a segment** that wrote only the claim's footprint. -/
theorem Here.room {d d' : DataMem} (w : Here D c γ d) (h : Site D t) (h0 : StackOk m0 D.S)
    (hstk : rspOf m0 = D.stk c.worker) (hk : Kept d d') (hs : SameOutside d d' (jWr D True t.ClaimW c m0 γ))
    (hcn : NoWrap (cellAt D c) scratchCellBytes) :
    ReservePcsSeg.Room (resOf k m0 (cellAt D c) line sv) d' := by
  have hr := h.room
  have hf := fun q (hq : jWr D True t.ClaimW c m0 γ q) => w.foot h hstk hq
  have hg : GhostOk D.rt D.T γ d' := LocalJob.ghostOk_congr w.ghost (fun q hq => hs q fun h => (hf q h).2.2.1 hq) hk
    fun l hl i hi => hs _ fun h => (hf _ h).2.2.2 l hl i hi (BarFix.self _)
  refine room_of hg.1.2.2 h0 (by omega) (fun q hq => ?_) (fun i hi => ?_) hcn
    fun q hq hq' => h.ok.cell_loc w.claim.2.2 hq (LocalJob.scratch_local hstk w.claim hq')
  · have hj := hf q (.inr (.inl hq))
    exact ⟨hk q hj.2.1, hj.2.2.2⟩
  · exact hk _ (hf _ (.inr (.inr (.inl ⟨trivial, inRange_self (n := scratchCellBytes) hi⟩)))).2.1

/-! ## What a call of the allocator leaves as it was -/

/-- A byte of the claims' stacks, of a cell, or shared, is data memory at the dispatch, and the runtime cannot hand it
out. -/
theorem own_good (h : Site D t) (hco : ClaimOf D.T D.job.tasks c) {q : BitVec 64}
    (hq : D.Local q ∨ InRange (cellAt D c) scratchCellBytes q ∨ Shared t D.job.data q ∨ t.ClaimW c q) :
    (D.mem.get? q).isSome ∧ ¬ RtMem D.σ D.T D.lines D.mem q := by
  rcases hq with hq | hq | hq | hq
  · exact ⟨(h.ok.loc q hq).2, fun h' => h.ok.loc_src hq (src_iff.2 h')⟩
  · exact ⟨h.ok.cell_mapped hco.2.2 hq, fun h' => h.ok.cell_src hco.2.2 hq (src_iff.2 h')⟩
  · obtain ⟨-, b2, b3, -⟩ := h.bytes q (.inl hq)
    exact ⟨b2, b3⟩
  · obtain ⟨-, b2, b3, -⟩ := h.bytes q (.inr (h.out hco hq))
    exact ⟨b2, b3⟩

/-- **Such a byte stays across a call of the allocator** from `gb`, off the callee's stack and the out word. -/
theorem call_keep (h : Site D t) (hco : ClaimOf D.T D.job.tasks c) {d : DataMem} (hpl : Solid D γ d) {S : Nat}
    {m m' : MachineData} (hc : SegCall D True t.ClaimW c m0 γ d S m) {σ' : RtState} {G Rel : BitVec 64 → Prop}
    (hp : RtPostRel D.rt S γ.rt σ' G Rel m m')
    (hG : ∀ q, G q → InRange (gb m0 + 16#64) 8 q ∨ RtMem D.σ D.T D.lines D.mem q) {q : BitVec 64}
    (hq : D.Local q ∨ InRange (cellAt D c) scratchCellBytes q ∨ Shared t D.job.data q ∨ t.ClaimW c q)
    (hs : ¬ scratch m S q) (ho : ¬ InRange (gb m0 + 16#64) 8 q) : m'.dmem.get? q = m.dmem.get? q := by
  obtain ⟨g1, g2⟩ := own_good h hco hq
  obtain ⟨p1, p2, -⟩ := hpl q g1 g2
  exact post_keep hp (hc.kept _ p1) p2 hs fun hg => (hG q hg).elim ho g2

/-- **What the boundary's other facts speak of stays**: the frames from offset 8 on but the out word, the cell, the
shared bytes and the claim's tiles. -/
theorem call_same (h : Site D t) (hco : ClaimOf D.T D.job.tasks c) (hstk : rspOf m0 = D.stk c.worker)
    (h0 : StackOk m0 D.S) {d : DataMem} (hpl : Solid D γ d) {S : Nat} (hS : S + 304 ≤ D.S) {m m' : MachineData}
    (hc : SegCall D True t.ClaimW c m0 γ d S m) {σ' : RtState} {G Rel : BitVec 64 → Prop}
    (hp : RtPostRel D.rt S γ.rt σ' G Rel m m') (hr : rspOf m = gb m0)
    (hG : ∀ q, G q → InRange (gb m0 + 16#64) 8 q ∨ RtMem D.σ D.T D.lines D.mem q) :
    (∀ o, 8 ≤ o → o < 312 → ¬ (16 ≤ o ∧ o < 24) →
      m'.dmem.get? (gb m0 + BitVec.ofNat 64 o) = m.dmem.get? (gb m0 + BitVec.ofNat 64 o)) ∧
    ∀ q, InRange (cellAt D c) scratchCellBytes q ∨ Shared t D.job.data q ∨ t.ClaimW c q →
      m'.dmem.get? q = m.dmem.get? q := by
  have loc : ∀ {q}, scratchRet m0 D.S q → D.Local q := fun hq => LocalJob.scratch_local hstk hco hq
  have hb := gb_toNat h0 (by omega)
  have h1 := h0.1
  have h2 := h0.2.1
  -- the out word is on the claim's stack
  have hout : ∀ q, InRange (gb m0 + 16#64) 8 q → ∃ o, 16 ≤ o ∧ o < 24 ∧ q = gb m0 + BitVec.ofNat 64 o := fun q hq =>
    ⟨16 + (q - (gb m0 + 16#64)).toNat, by omega, by
      have : (q - (gb m0 + 16#64)).toNat < 8 := hq
      omega, by
      rw [← ProverAsm.Runtime.add_ofNat_add]
      exact (BarFix.at_off _ q).symm⟩
  refine ⟨fun o h8 ho hx => ?_, fun q hq => ?_⟩
  · refine call_keep h hco hpl hc hp hG (.inl (loc (gb_stk h0 (by omega) ho))) (gb_above h0 hS hr ho) fun h' => ?_
    obtain ⟨o', h3, h4, e⟩ := hout _ h'
    have := ReservePcsSeg.off_inj (by omega) (by omega) e
    omega
  · have hl : ¬ D.Local q := by
      rcases hq with hq | hq | hq
      · exact h.ok.cell_loc hco.2.2 hq
      · exact (h.bytes q (.inl hq)).1
      · exact (h.bytes q (.inr (h.out hco hq))).1
    refine call_keep h hco hpl hc hp hG (.inr hq) (fun h' => hl (loc (hc.sub q (BarFix.toRet h')))) fun h' => ?_
    obtain ⟨o, -, h4, rfl⟩ := hout q h'
    exact hl (loc (gb_stk h0 (by omega) (by omega)))

/-- The closure's frame, as offsets from `gb`, and the rest of what the caller's cut speaks of. -/
theorem own_from {d d' : DataMem} (hf : ∀ o, 128 ≤ o → o < 312 →
      d'.get? (gb m0 + BitVec.ofNat 64 o) = d.get? (gb m0 + BitVec.ofNat 64 o))
    (hsh : ∀ q, Shared t D.job.data q → d'.get? q = d.get? q) (q : BitVec 64) (hq : Own D t c m0 q)
    (hc : ¬ InRange (cellAt D c) scratchCellBytes q) : d'.get? q = d.get? q := by
  rcases hq with ⟨i, hi, rfl⟩ | hq | hq
  · rw [← gb_fr]
    exact hf _ (by omega) (by omega)
  · exact absurd hq hc
  · exact hsh q hq

end

end

#guard_axioms Site.chunk_le
#guard_axioms Bd2.stay
#guard_axioms Bd3.stay
#guard_axioms call_same
#guard_axioms Here.room

end ProverX64V3Clmul.Ntt.Transpose
