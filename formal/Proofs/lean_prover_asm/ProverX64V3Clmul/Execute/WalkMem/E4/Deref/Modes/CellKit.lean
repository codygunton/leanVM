module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.Link
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.Post
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.Eval
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.CellWalks
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.CellModel
public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.Look
public import ProverX64V3Clmul.Execute.WalkMem.ErrCall

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): the `Cell` mode's kit

At a cut of the modes (`ModeRun`):

- `ModeRun.cellMatch`: the cell `a`'s walk regions (`E3.cellEx`) matched for `sRead` and `sPut`,
  the frame's aligned spills (`align_ok`).
- `ModeRun.store`: a store leaf (`storeLeaf`) keeps the cut, the `Mem` with the cell stored.
- `ModeRun.tail`'s use at the bumps from a `tailLeaf`.
- `ModeRun.errCall`: a call of `Mem::conflict` or `Mem::spread` (`wC<i>`), its `ErrArgs` from the
  cut's registers.
- `errExit`: an `errLeaf` after a call that left an error at `144(%rsp)`: `ModeErr`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegRun (CellAt cellAddr pageCells cellBytes stateCode ErrAt walkResBytes)
open ProverX64V3Clmul.Execute.SegWalk (NewErrAt errBytes u32Arg WordE)
open ProverX64V3Clmul.Hints (GPowHdr inRange_off0)
open ProverAsm.Model.Execute (maxCells Cell CellState)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (E K)

@[expose] public section

/-! ## The frame's alignment -/

/-- **A spill aligned to 16**: region `0` at `R - 8`, `R` 16-aligned, its offset `o ≡ 8 (16)`. -/
theorem align_ok [Kraken.Labels] {env : Env} {R : BitVec 64} {n : Nat}
    (h0 : env.regions[0]? = some (R - 8#64, n)) (hR : R.toNat % 16 = 0) {o : Nat}
    (ho : o % 16 = 8) : ((alignFactAt 0 o 16).1.eval env).toNat < (alignFactAt 0 o 16).2 := by
  have hb : env.base 0 = R - 8#64 := Env.base_eq h0
  show (BinOp.apply .and .W64 (env.base 0 + BitVec.ofInt 64 (o : Int)) (BitVec.ofNat 64 15)).toNat < 1
  rw [hb, BitVec.ofInt_natCast]
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq, BitVec.toNat_and]
  rw [show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have h1 : (R - 8#64 + BitVec.ofNat 64 o).toNat % 16 = (R.toNat + o + (2 ^ 64 - 8)) % 16 := by
    rw [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  omega

variable [Host] {c : Ctx} {s0 s : LS} {L : Nat} {m0 m m' : MachineData} {o1 a2 a3 : Nat}

/-! ## A cell's regions -/

section
variable [Kraken.Labels] {env : Env} {a : Nat}

omit [Host] in
/-- `addq` with its operands swapped. -/
theorem add_comm_eval (x y : Sym) :
    (Sym.bin .add .W64 x y).eval env = (Sym.bin .add .W64 y x).eval env := by
  show BinOp.apply .add .W64 (x.eval env) (y.eval env) = BinOp.apply .add .W64 (y.eval env) (x.eval env)
  simp only [BinOp.apply, BitVec.add_comm]

omit [Host] in
/-- **The page's bound**: `a >> 16` (register `r`) below the page table's length. -/
theorem pageC_eval {r : Reg64} (h : env.regs r = BitVec.ofNat 64 a) (ha : a < 2 ^ 32) {n : Nat}
    (hn : env.load 2 16 8 = BitVec.ofNat 64 n) (hn64 : n < 2 ^ 64) :
    (SBool.cmp .ult .W64 (.bin .shr .W32 (.un .trunc .W32 (.reg r)) (.lit 16))
      (.load 2 16 8)).eval env = decide (a / pageCells < n) := by
  show CmpOp.apply .ult .W64 (Sym.eval env (.bin .shr .W32 (.un .trunc .W32 (.reg r)) (.lit 16)))
    (env.load 2 16 8) = _
  rw [E3.pageS_eval h ha, hn]
  have hp : a / pageCells < 2 ^ 64 := by unfold pageCells; omega
  simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq, BitVec.ult,
    E1.toNat_ofNat_lt hp, E1.toNat_ofNat_lt hn64]

omit [Host] in
/-- A cell's lane against the word's lane at a frame slot. -/
theorem lane2_eval {off o w w' : Nat} (h : env.load 6 off 8 = BitVec.ofNat 64 w)
    (h' : env.load 0 o 8 = BitVec.ofNat 64 w') (hw : w < 2 ^ 64) (hw' : w' < 2 ^ 64) :
    (SBool.cmp .eq .W64 (.load 6 off 8) (.load 0 o 8)).eval env = decide (w = w') := by
  show CmpOp.apply .eq .W64 (env.load 6 off 8) (env.load 0 o 8) = _
  rw [h, h']
  simp only [CmpOp.apply, low, Width.bits, BitVec.setWidth_eq]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro he
    have := congrArg BitVec.toNat he
    rwa [E1.toNat_ofNat_lt hw, E1.toNat_ofNat_lt hw'] at this
  · intro he; rw [he]

end

/-- **A cell's environment**: the cell `a` below `used`, the cut's region `5` its page's entry,
`6` the cell; well formed; the cell's words as the walk loads them. -/
structure CellEnv (c : Ctx) (s : LS) (a : Nat) (m : MachineData) (ret : BitVec 64) : Prop where
  wf : (c.env m (E3.cellEx s.hm a) [5] ret).WFRo
  pg : a < pageCells * s.mem.pages
  state : (c.env m (E3.cellEx s.hm a) [5] ret).load 6 28 1 =
    BitVec.ofNat 64 (stateCode (s.mem.cells a).state)
  l0 : (c.env m (E3.cellEx s.hm a) [5] ret).load 6 0 8 =
    BitVec.ofNat 64 (s.mem.cells a).word.c0.lane.toNat
  l8 : (c.env m (E3.cellEx s.hm a) [5] ret).load 6 8 8 =
    BitVec.ofNat 64 (s.mem.cells a).word.c1.lane.toNat
  l16 : (c.env m (E3.cellEx s.hm a) [5] ret).load 6 16 8 =
    BitVec.ofNat 64 (s.mem.cells a).word.c2.lane.toNat
  pages : (c.env m (E3.cellEx s.hm a) [5] ret).load 2 16 8 = BitVec.ofNat 64 s.mem.pages
  pages64 : s.mem.pages < 2 ^ 64
  base5 : (c.env m (E3.cellEx s.hm a) [5] ret).base 5 =
    s.hm.pt.ptr + BitVec.ofNat 64 (8 * (a / pageCells))
  base6 : (c.env m (E3.cellEx s.hm a) [5] ret).base 6 = cellAddr s.hm.pg a
  pgp : (c.env m (E3.cellEx s.hm a) [5] ret).load 5 0 8 = s.hm.pg (a / pageCells)
  ptr : (c.env m (E3.cellEx s.hm a) [5] ret).load 2 8 8 = s.hm.pt.ptr

/-- The cell's environment of a covered cell. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.cellEnv (h : On c s L m) {a : Nat} (hlt : a < s.mem.used) (ret : BitVec 64) :
    CellEnv c s a m ret := by
  have H := h.held
  have hpg : a < pageCells * s.mem.pages := Nat.lt_of_lt_of_le hlt H.mem.mem.usedLe
  have hpgi : a / pageCells < s.mem.pages := by
    rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hpg
  have hb5 := E3.cellEx_base5 (c := c) (s := s) m a [5] ret
  have hb6 := E3.cellEx_base6 (c := c) (s := s) m a [5] ret
  have hcell := H.mem.mem.pages.cell a hpg
  have hlane : ∀ {off w : Nat}, WordAt m.dmem (cellAddr s.hm.pg a + BitVec.ofNat 64 off) 8 w →
      (c.env m (E3.cellEx s.hm a) [5] ret).load 6 off 8 = BitVec.ofNat 64 w := fun hw ↦ by
    apply E1.load_of_wordAt; rw [hb6]; exact hw
  refine ⟨E3.On.cell_wf h hpg ret, hpg, ?_, hlane (off := 0) ?_, hlane hcell.c1, hlane hcell.c2,
    E3.mem_load (o := 16) H.mem.mem.pages.len, ?_, hb5, hb6, ?_, ?_⟩
  · apply E1.load_of_wordAt; rw [hb6]; exact hcell.state
  · rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hcell.c0
  · have := E1.wordAt_lt H.mem.mem.pages.len; simpa using this
  · refine (E1.load_of_wordAt ?_).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
    rw [hb5, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact H.mem.mem.pages.ptr _ hpgi
  · exact (E3.mem_load (o := 8) H.mem.mem.pages.hdr.2).trans
      (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])

/-- **At a cell's read** (`sRead r`), register `r` the cell `a`, R11 the `Mem`. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.readMatch (h : On c s L m) {a : Nat} (hlt : a < s.mem.used) (ha : a < 2 ^ 32)
    {r : Reg64} (hr : reg m r = BitVec.ofNat 64 a) (h11 : reg m .r11 = c.ma) :
    Match (c.env m (E3.cellEx s.hm a) [5] 0) (sRead r) m := by
  have E := h.cellEnv hlt 0
  have hz : ∀ b : BitVec 64, b + BitVec.ofInt 64 0 = b := fun b ↦ BitVec.add_zero b
  have hb0 : (c.env m (E3.cellEx s.hm a) [5] 0).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hr' : (c.env m (E3.cellEx s.hm a) [5] 0).regs r = BitVec.ofNat 64 a := hr
  have hcell : (cellOf 5 (.reg r)).eval (c.env m (E3.cellEx s.hm a) [5] 0) =
      (c.env m (E3.cellEx s.hm a) [5] 0).base 6 + BitVec.ofInt 64 0 := by
    rw [E.base6, hz]
    exact E3.cell_eval E.pgp (E3.low16_eval hr') (Nat.mod_lt _ (by decide))
  refine h.handler_match (by simp) (fun q hq ↦ ?_) (fun p hp ↦ ?_) (by simp) (fun p hp ↦ ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl
    · exact align_ok hb0 h.align (by decide)
    · exact align_ok hb0 h.align (by decide)
  · simp only [List.mem_singleton] at hp
    subst hp
    exact h11.trans (ptr2_eval _ _ _ _).symm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · show (entryOf _).eval _ = _ + _
      rw [E.base5, hz]
      exact E3.entry_eval E.ptr (E3.pageS_eval hr' ha)
    · exact hcell
    · show (cellOf' 5 (.reg r)).eval _ = _
      rw [show cellOf' 5 (.reg r) = .bin .add .W64 _ (.load 5 0 8) from rfl, add_comm_eval]
      exact hcell

/-- **At a put** (`sPut r`), register `r` the cell `a`, R12 its page, R11 the `Mem`. -/
theorem _root_.ProverX64V3Clmul.Execute.WalkMem.On.putMatch (h : On c s L m) {a : Nat} (hlt : a < s.mem.used)
    {r : Reg64} (hr : reg m r = BitVec.ofNat 64 a) (h11 : reg m .r11 = c.ma)
    (h12 : reg m .r12 = BitVec.ofNat 64 (a / pageCells)) :
    Match (c.env m (E3.cellEx s.hm a) [5] 0) (sPut r) m := by
  have E := h.cellEnv hlt 0
  have hz : ∀ b : BitVec 64, b + BitVec.ofInt 64 0 = b := fun b ↦ BitVec.add_zero b
  have hb0 : (c.env m (E3.cellEx s.hm a) [5] 0).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hr' : (c.env m (E3.cellEx s.hm a) [5] 0).regs r = BitVec.ofNat 64 a := hr
  refine h.handler_match (by simp) (fun q hq ↦ ?_) (fun p hp ↦ ?_) (by simp) (fun p hp ↦ ?_)
  · simp only [List.mem_singleton] at hq
    subst hq
    exact align_ok hb0 h.align (by decide)
  · simp only [List.mem_singleton] at hp
    subst hp
    exact h11.trans (ptr2_eval _ _ _ _).symm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · show entryR12.eval _ = _ + _
      rw [E.base5, hz]
      exact E3.entry_eval E.ptr h12
    · show (cellOf 5 (.reg r)).eval _ = _ + _
      rw [E.base6, hz]
      exact E3.cell_eval E.pgp (E3.low16_eval hr') (Nat.mod_lt _ (by decide))

/-! ## A store -/

/-- `144(%rsp)`'s and the spills' frame words, from region `0`. -/
theorem slot_word {ex : List Region} {ro : List Nat} {ret : BitVec 64} {o v : Nat}
    (h : WordAt m.dmem (c.slot o) 8 v) :
    WordAt (c.env m ex ro ret).mem0 ((c.env m ex ro ret).base 0 + BitVec.ofNat 64 (o + 8)) 8 v := by
  rw [E1.env_base0, show c.R - 8#64 + BitVec.ofNat 64 (o + 8) = c.slot o by
    simpa using (c.slot_add o 0).symm]
  exact h

omit [Host] in
/-- A word's lanes at a slot and the next two. -/
theorem wordE_lanes {d : DataMem} {o : Nat} {v : E} (h : WordE d (c.slot o) v) :
    WordAt d (c.slot o) 8 v.c0.lane.toNat ∧ WordAt d (c.slot (o + 8)) 8 v.c1.lane.toNat ∧
      WordAt d (c.slot (o + 16)) 8 v.c2.lane.toNat := by
  obtain ⟨h0, h8, h16⟩ := h
  rw [c.slot_shift o 8, c.slot_shift o 16]
  exact ⟨h0, h8, h16⟩

/-- **A store leaf keeps the cut**: the cell `a` (below `used`) stored with the word at
`1024(%rsp)`. -/
theorem ModeRun.store (h0 : On c s0 L m0) (h : ModeRun c s0 L m0 o1 a2 a3 s m) {a : Nat}
    (hlt : a < s.mem.used) {S : SState} (hm : Match (c.env m (E3.cellEx s.hm a) [5] 0) S m')
    (hS : storeLeaf S) {v : E} (hv : WordE m.dmem (c.slot 1024) v) :
    ModeRun c s0 L m0 o1 a2 a3 { s with mem := stored s.mem a v } m' := by
  obtain ⟨hrsp, hww, hw0, hw8, hw16, hcnt, hst⟩ := hS
  obtain ⟨v0, v8, v16⟩ := wordE_lanes hv
  obtain ⟨hon, hstep, kl⟩ := h.run.on.store_leaf hlt hm hrsp hww (q0 := 1024) (q8 := 1032)
    (q16 := 1040) hw0 hw8 hw16 hcnt hst v0 v8 v16
  have E := h.run.on.cellEnv hlt 0
  have hmiss : ∀ o n, o + 8 + n ≤ frameBytes →
      ([(6, 0, 24), (6, 28, 29)] : List (Nat × Nat × Nat)).all (fun q ↦
        if q.1 = 0 then decide (q.2.2 ≤ o + 8) || decide (o + 8 + n ≤ q.2.1)
        else decide (q.2.2 ≤ ((fixedSizes ++ (E3.cellEx s.hm a).map (·.2))[q.1]?).getD 0)) = true :=
    fun _ _ _ ↦ by simp only [E3.cellEx, List.map]; decide
  exact ⟨⟨hon, Step.trans h0 h.run.on h.run.step hstep,
    fun p hp ↦ (kl p (.inl hp)).trans (h.run.keeps p hp),
    h.run.iter.of_keep fun p hp ↦ kl p (.inr (.inl hp)),
    h.run.on.slot_kept E.wf hm hww (by simp) (by decide) (by decide) (hmiss 1264 8 (by decide))
      h.run.count⟩,
    h.lt2, h.lt3, h.same,
    h.run.on.slot_kept E.wf hm hww (by simp) (by decide) (by decide) (hmiss 720 8 (by decide)) h.r1⟩

/-! ## The bumps -/

/-- **A tail leaf** from the cut, R13 `a2`, R15 `a3`: at the bumps in `AtTail`. -/
theorem ModeRun.tailLeaf (h : ModeRun c s0 L m0 o1 a2 a3 s m) {ret : BitVec 64}
    {S : SState} (hm : Match (c.env m [] [] ret) S m') (hS : tailLeaf S)
    (h13 : reg m .r13 = BitVec.ofNat 64 a2) (h15 : reg m .r15 = BitVec.ofNat 64 a3) :
    AtTail c s0 L m0 o1 a2 a3 s m' := by
  obtain ⟨⟨hrsp, hww, hff, hcnt, h720⟩, hrsi, hk⟩ := hS
  obtain ⟨hwf, -⟩ := h.run.on.none_match ret
  have H := h.leaf hwf hm hrsp hww hff (by simp) hcnt h720
  refine H.tail ((hm.regs .rsi _ hrsi).trans (ptr2_eval _ _ _ _)) ?_ ?_
  · exact (hm.regs .r13 _ (hk .r13 (by simp))).trans h13
  · exact (hm.regs .r15 _ (hk .r15 (by simp))).trans h15

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes
