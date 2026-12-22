module

public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.Entry
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.ReadMem
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Prefix.WalkRead
public import ProverX64V3Clmul.Execute.WalkMem.E3.Cell
public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.Look
public import ProverX64V3Clmul.Execute.WalkMem.MemOps

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): `read(a1)`, its stores

From `AtRead` at 3410, R15 `a1`, the walk `pRead` reads the cell's page entry and the cell
(`cellEx`, regions `5`, `6`) and stores the count one more, the state `written` and `counts` their
maximum (`ReadLeaf`), spilling the old count to `720(%rsp)` and the word's second lane to
`96(%rsp)`; RBP and R15 the word's first and third lanes. `read_store`: at the leaf, the loop in the
state with the `Mem` `readMid`.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.SegRun (CellAt cellAddr pageCells cellBytes stateCode)
open ProverX64V3Clmul.Execute.SegWalk (AgreeAt AgreeAt.of_inRange)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart')
open LeanVM.Semantics (DerefMode)
open ProverAsm.Model.Execute (maxCells Cell CellState)
open ProverAsm.Model.Hints (GPow)
open ProverX64V3Clmul.Execute.WalkMem.E3 (cellEx cellEx_base5 cellEx_base6 pageS_eval low16_eval
  entry_eval cell_eval page_block)
open ProverX64V3Clmul.Execute.WalkMem.E3.Set (spill_word)

@[expose] public section

/-! ## The stores' terms -/

/-- The count one more, as the code computes it (`incl %esi`). -/
def cntS : Sym := .bin .add .W32 (.load 6 24 4) (.lit 1)

/-- `counts`' new value (`cmova`): the count one more where it is above. -/
def maxS : Sym :=
  .un .trunc .W32 (.ite ((SBool.cmp .ult .W32 cntS (.load 2 760 4)).not.and
    (SBool.cmp .eq .W32 cntS (.load 2 760 4)).not) cntS (.load 2 760 4))

/-- The read's writes: the spills (`96(%rsp)`, `720(%rsp)`), `counts`, the cell's count and state. -/
def readLim : List (Nat × Nat × Nat) := [(0, 104, 112), (0, 728, 736), (2, 760, 764), (6, 24, 29)]

/-- **The read's store leaves** (`pRead`'s `S1` and `S2`): the writes and the registers. -/
structure ReadLeaf (S : SState) : Prop where
  within : writesWithin S readLim = true
  free : frameFree false [] [(0, 104, 112), (0, 728, 736)] = true
  miss : pstMiss readLim [8, 32] = true
  w96 : ∀ i < 8, findWrite 0 (104 + i) S.mem = some (.load 6 8 8, i)
  w720 : ∀ i < 8, findWrite 0 (728 + i) S.mem = some (.load 6 24 4, i)
  wcnt : ∀ i < 4, findWrite 6 (24 + i) S.mem = some (cntS, i)
  wst : findWrite 6 28 S.mem = some (.lit 2, 0)
  wmax : ∀ i < 4, findWrite 2 (760 + i) S.mem = some (maxS, i)
  lanes : ∀ i < 24, findWrite 6 i S.mem = none
  rsp : S.reg .rsp = some (.ptr 0 8)
  rbp : S.reg .rbp = some (.load 6 0 8)
  r15 : S.reg .r15 = some (.load 6 16 8)
  keep : ∀ r ∈ [Reg64.rbx, .r13, .r14], S.reg r = some (.reg r)

public theorem read_leaves : ReadLeaf pRead.S1 ∧ ReadLeaf pRead.S2 ∧
    pRead.S2.reg .r12 = some (.load 2 40 8) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩ <;> decide +kernel


/-! ## The stores' values -/

section
variable [Kraken.Labels] {env : Env}

/-- The count one more, below `2^32`. -/
theorem cntS_eval {n : Nat} (h : env.load 6 24 4 = BitVec.ofNat 64 n) (hn : n + 1 < 2 ^ 32) :
    cntS.eval env = BitVec.ofNat 64 (n + 1) := by
  apply BitVec.eq_of_toNat_eq
  show (BinOp.apply .add .W32 (env.load 6 24 4) (BitVec.ofNat 64 1)).toNat = _
  rw [h]
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  omega

/-- `counts`' new value: the maximum. -/
theorem maxS_eval {n t : Nat} (h : env.load 6 24 4 = BitVec.ofNat 64 n) (hn : n + 1 < 2 ^ 32)
    (ht : env.load 2 760 4 = BitVec.ofNat 64 t) (ht32 : t < 2 ^ 32) :
    maxS.eval env = BitVec.ofNat 64 (max t (n + 1)) := by
  have hc := cntS_eval h hn
  have e1 : CmpOp.apply .ult .W32 (BitVec.ofNat 64 (n + 1)) (BitVec.ofNat 64 t) = decide (n + 1 < t) := by
    simp only [CmpOp.apply, low, Width.bits, BitVec.ult, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (a := n + 1) (by omega), Nat.mod_eq_of_lt (a := t) (by omega),
      Nat.mod_eq_of_lt (a := n + 1) (by omega), Nat.mod_eq_of_lt (a := t) (by omega)]
  have e2 : CmpOp.apply .eq .W32 (BitVec.ofNat 64 (n + 1)) (BitVec.ofNat 64 t) = decide (n + 1 = t) := by
    simp only [CmpOp.apply, low, Width.bits]
    rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_setWidth,
      BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (a := n + 1) (by omega), Nat.mod_eq_of_lt (a := t) (by omega),
      Nat.mod_eq_of_lt (a := n + 1) (by omega), Nat.mod_eq_of_lt (a := t) (by omega)]
  apply BitVec.eq_of_toNat_eq
  show (UnOp.apply .trunc .W32 (if (!(CmpOp.apply .ult .W32 (cntS.eval env) (env.load 2 760 4)) &&
    !(CmpOp.apply .eq .W32 (cntS.eval env) (env.load 2 760 4))) = true then cntS.eval env
    else env.load 2 760 4)).toNat = _
  rw [hc, ht, e1, e2]
  by_cases hlt : t < n + 1
  · rw [ite_eq_left (by simp; omega), Nat.max_eq_right (by omega)]
    simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  · rw [ite_eq_right (by simp; omega), Nat.max_eq_left (by omega)]
    simp only [UnOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega

end

/-- A word of a region the leaf did not write is the one before. -/
theorem wordAt_none [Kraken.Labels] {env : Env} {S : SState} {d' : MachineData} (hm : Match env S d')
    {r : Nat} {b : BitVec 64} {sz : Nat} (hb : env.regions[r]? = some (b, sz)) {o n v : Nat}
    (hon : o + n ≤ sz) (hu : ∀ i < n, findWrite r (o + i) S.mem = none)
    (hw : WordAt env.mem0 (b + BitVec.ofNat 64 o) n v) :
    WordAt d'.dmem (b + BitVec.ofNat 64 o) n v :=
  hw.of_agree fun i hi ↦ by
    have := hm.mem r b sz hb (o + i) (by omega)
    unfold memByte at this
    rw [hu i hi, BitVec.add_assoc, ← BitVec.ofNat_add] at *
    exact this

variable [Host] {k : Nat} {c : Ctx} {s0 : LS} {L : Nat} {m0 : MachineData} {o1 o3 : Nat}
  {mode : DerefMode}

/-- **After the read's stores**: the loop with the `Mem` `readMid`; the word's lanes in RBP,
`96(%rsp)` and R15, the old count at `720(%rsp)`; RBX, R13, R14 as before. -/
theorem read_store {s : LS} {m : MachineData} (h : AtRead c s0 L m0 o1 o3 mode s m)
    (hcnt : (s.mem.cells (a1Of s0 o1)).count + 1 < 2 ^ 32) {S : SState} (hL : ReadLeaf S)
    {m' : MachineData} (hm' : Match (c.env m (cellEx s.hm (a1Of s0 o1)) [5] 0) S m') :
    PSt c s0 L m0 o3 mode { s with mem := readMid s.mem (a1Of s0 o1) } m' ∧
      WordAt m'.dmem (c.slot 96) 8 (s.mem.cells (a1Of s0 o1)).word.c1.lane.toNat ∧
      WordAt m'.dmem (c.slot 720) 8 (s.mem.cells (a1Of s0 o1)).count ∧
      reg m' .rbp = BitVec.ofNat 64 (s.mem.cells (a1Of s0 o1)).word.c0.lane.toNat ∧
      reg m' .r15 = BitVec.ofNat 64 (s.mem.cells (a1Of s0 o1)).word.c2.lane.toNat ∧
      (∀ r ∈ [Reg64.rbx, .r13, .r14], reg m' r = reg m r) := by
  set a := a1Of s0 o1 with ha
  set x := s.mem with hx
  have hon := h.pst.on
  have H := hon.held
  have hpg : a < pageCells * x.pages := Nat.lt_of_lt_of_le h.used H.mem.mem.usedLe
  set env := c.env m (cellEx s.hm a) [5] 0 with henv
  have hwf : env.WFRo := E3.On.cell_wf hon hpg 0
  have hb6 := cellEx_base6 (c := c) (s := s) m a [5] 0
  have hb6r : env.regions[6]? = some (cellAddr s.hm.pg a, 32) := rfl
  have hb2r : env.regions[2]? = some (c.ma, memBytes) := rfl
  have hb0r : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hcell := H.mem.mem.pages.cell a hpg
  have hnwF := hon.frame_noWrap
  have hnwM : NoWrap c.ma memBytes := hon.fixed_noWrap (r := (c.ma, memBytes)) (by simp [Ctx.fixedRegs])
  have hnwPg := (H.live _ (page_block hpg)).2.2
  have hD := H.memHeld.disj
  have hapFM : Apart (c.R - 8#64) frameBytes c.ma memBytes :=
    hon.fixed_apart (i := 0) (j := 2) (a := c.frameReg) (b := (c.ma, memBytes)) (by decide) rfl rfl
  -- The cell's words, as the walk loads them.
  have hld : ∀ {o n v : Nat}, WordAt m.dmem (cellAddr s.hm.pg a + BitVec.ofNat 64 o) n v →
      env.load 6 o n = BitVec.ofNat 64 v := fun hw ↦ by
    apply E1.load_of_wordAt; rw [hb6]; exact hw
  have hld24 : env.load 6 24 4 = BitVec.ofNat 64 (x.cells a).count := hld hcell.count
  have hld760 : env.load 2 760 4 = BitVec.ofNat 64 x.counts := E3.mem_load (o := 760) H.mem.mem.counts
  have hcounts32 : x.counts < 2 ^ 32 := by have := E1.wordAt_lt H.mem.mem.counts; simpa using this
  have hk : Kept m.dmem m'.dmem := hm'.kept_ro hwf
  have hs : SameOutside m.dmem m'.dmem (limW env readLim) := hm'.sameOutside_within hwf hL.within
  have hok0 := hon.spills_ok (ex := cellEx s.hm a) (ret := 0) hL.free
  -- A written byte: a spill of the frame, `counts` or the cell.
  have cls : ∀ p, limW env readLim p → (InRange (c.R - 8#64) frameBytes p ∧
        limW env [(0, 104, 112), (0, 728, 736)] p) ∨
      InRange (c.ma + 760#64) 4 p ∨ InRange (cellAddr s.hm.pg a) 32 p := by
    rintro p ⟨q, hq, b, sz, hb, h1, h2⟩
    simp only [readLim, List.mem_cons, List.not_mem_nil, or_false] at hq
    have hF : frameBytes = 2696 := rfl
    have hMb : memBytes = 768 := rfl
    rcases hq with rfl | rfl | rfl | rfl
    · rw [hb0r, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      refine .inl ⟨?_, ⟨_, List.mem_cons_self, _, _, hb0r, h1, h2⟩⟩
      unfold NoWrap at hnwF; rw [Runtime.inRange_iff hnwF]; simp only at h1 h2; omega
    · rw [hb0r, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      refine .inl ⟨?_, ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, _, _, hb0r, h1, h2⟩⟩
      unfold NoWrap at hnwF; rw [Runtime.inRange_iff hnwF]; simp only at h1 h2; omega
    · rw [hb2r, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      refine .inr (.inl ?_)
      have ht : (c.ma + 760#64).toNat = c.ma.toNat + 760 := E3.sub_toNat hnwM (n := 4) (by decide) (by decide)
      unfold NoWrap at hnwM
      rw [Runtime.inRange_iff (by rw [ht]; omega), ht]; simp only at h1 h2; omega
    · rw [hb6r, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      refine .inr (.inr ?_)
      have hnwC : NoWrap (cellAddr s.hm.pg a) 32 := hwf.noWrap 6 _ _ hb6r
      unfold NoWrap at hnwC
      rw [Runtime.inRange_iff hnwC]; simp only at h1 h2; omega
  have hpgB : (s.hm.pg (a / pageCells), pageBytes) ∈ (c.ma, memBytes) :: s.hm.blocks x :=
    List.mem_cons_of_mem _ (mem_blocks_page (by
      rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hpg))
  have cellInPg : ∀ {p}, InRange (cellAddr s.hm.pg a) 32 p → InRange (s.hm.pg (a / pageCells)) pageBytes p :=
    fun hp ↦ cell_in_page hnwPg hp
  have m760 : ∀ {p}, InRange (c.ma + 760#64) 4 p → InRange c.ma memBytes p := fun hp ↦
    SegWalk.inRange_of_off (o := 760) (k := 4) hnwM (by decide) hp
  -- A frame byte is not written but by the spills.
  have frameNotMem : ∀ {p}, InRange (c.R - 8#64) frameBytes p →
      ¬ InRange (c.ma + 760#64) 4 p ∧ ¬ InRange (cellAddr s.hm.pg a) 32 p := fun hp ↦
    ⟨fun h7 ↦ not_inRange_of_apart' hnwF hnwM hapFM hp (m760 h7),
      fun hc ↦ H.frame_not_block hp ⟨_, page_block hpg, cellInPg hc⟩⟩
  -- The new cell.
  set y : Cell := { x.cells a with state := .written, count := (x.cells a).count + 1 } with hy
  have hcnt' : (x.cells a).count + 1 < 2 ^ 32 := hcnt
  have hyAt : CellAt m'.dmem (cellAddr s.hm.pg a) y := by
    have hz : cellAddr s.hm.pg a = cellAddr s.hm.pg a + BitVec.ofNat 64 0 := by simp
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hz]; exact wordAt_none hm' hb6r (o := 0) (by decide) (fun i hi ↦ hL.lanes (0 + i) (by omega))
        (by rw [← hz]; exact hcell.c0)
    · exact wordAt_none hm' hb6r (o := 8) (by decide) (fun i hi ↦ hL.lanes (8 + i) (by omega)) hcell.c1
    · exact wordAt_none hm' hb6r (o := 16) (by decide) (fun i hi ↦ hL.lanes (16 + i) (by omega)) hcell.c2
    · exact Pool.Fixups.wordAt_of_write hm' hb6r (off := 24) (by decide) hL.wcnt
        (cntS_eval hld24 hcnt) (by simpa using hcnt) (by decide)
    · exact Pool.Fixups.wordAt_of_write hm' hb6r (off := 28) (n := 1) (by decide)
        (fun i hi ↦ by obtain rfl : i = 0 := (by omega); exact hL.wst) (x := 2) rfl (by decide)
        (by decide)
  have hcntW : WordAt m'.dmem (c.ma + 760#64) 4 (max x.counts ((x.cells a).count + 1)) :=
    Pool.Fixups.wordAt_of_write hm' hb2r (off := 760) (by decide) hL.wmax
      (maxS_eval hld24 hcnt hld760 hcounts32) (by
        have : max x.counts ((x.cells a).count + 1) < 2 ^ 32 := by omega
        simpa using this) (by decide)
  -- The `Mem` with the read's cells and `counts`.
  have e696 : c.ma + 696#64 + 8#64 = c.ma + 704#64 := by rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hE : s.hm.t.mask = 0 → NoWrap s.hm.ctrl 16 ∧ BytesAt m.dmem s.hm.ctrl (List.replicate 16 0xFF) :=
    fun hm0 ↦ by
      have hmask := H.mem.mem.links.hdr.mask
      rw [e696, hm0] at hmask
      obtain ⟨hnw, hbt, -⟩ := H.empty.1 s.hm.ctrl H.mem.mem.links.hdr.ptr hmask
      exact ⟨hnw, hbt⟩
  have hEall : s.hm.t.mask = 0 → ∀ r ∈ s.regions c, Apart s.hm.ctrl 16 r.1 r.2 := fun hm0 ↦ by
    have hmask := H.mem.mem.links.hdr.mask
    rw [e696, hm0] at hmask
    exact (H.empty.1 s.hm.ctrl H.mem.mem.links.hdr.ptr hmask).2.2.2.2
  have inRegs : ∀ {q}, q ∈ (c.ma, memBytes) :: s.hm.blocks x → q ∈ s.regions c := fun hq ↦ by
    rcases List.mem_cons.mp hq with rfl | hq
    · exact List.mem_append_left _ (by simp [Ctx.fixedRegs])
    · exact List.mem_append_right _ (LS.mem_blocks.1 hq)
  have hFr : c.frameReg ∈ s.regions c := List.mem_append_left _ (by simp [Ctx.fixedRegs])
  have hfull : MemFullAt m'.dmem c.ma s.hm (readMid x a) := by
    rw [readMid_eq (a := a) h.used]
    refine H.mem.agree_cells hD hE (fun hm0 q hq ↦ hEall hm0 q (inRegs (by
        rcases List.mem_cons.mp hq with rfl | hq
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ ((s.hm.blocks_perm x).mem_iff.mpr (List.mem_append_left _ hq)))))
      (fun p hfoot hnp hn7 ↦ hs p fun hw ↦ ?_) (fun kk hkk ↦ ?_) (fun kk hkk ↦ ?_) (fun kk hkk ↦ ?_)
      hcntW
    · rcases cls p hw with ⟨hf, -⟩ | h7 | hc
      · rcases hfoot with ⟨q, hq, hpq⟩ | ⟨hm0, hpc⟩
        · rcases List.mem_cons.mp hq with rfl | hqb
          · exact not_inRange_of_apart' hnwF hnwM hapFM hf hpq
          · exact H.frame_not_block hf ⟨q, LS.mem_blocks.1 hqb, hpq⟩
        · exact not_inRange_of_apart' (hE hm0).1 hnwF (hEall hm0 _ hFr) hpc hf
      · exact hn7 h7
      · exact hnp ⟨_, (page_mem (by simpa using hpg)), cellInPg hc⟩
    · by_cases hka : kk = a
      · subst hka; simp only [↓reduceIte]; exact hyAt
      · simp only [hka, ↓reduceIte]
        refine SegWalk.CellAt.agree (H.mem.mem.pages.cell kk hkk) (AgreeAt.of_inRange fun p hp ↦
          hs p fun hw ↦ ?_)
        have hnwK := (H.live _ (page_block hkk)).2.2
        rcases cls p hw with ⟨hf, -⟩ | h7 | hc
        · exact H.frame_not_block hf ⟨_, page_block hkk, cell_in_page hnwK hp⟩
        · exact not_inRange_of_apart' hnwK hnwM (KeccakGkr.apart_symm
            ((List.pairwise_cons.mp hD.2).1 _ ((s.hm.blocks_perm x).mem_iff.mpr
              (List.mem_append_left _ (page_mem hkk))))) (cell_in_page hnwK hp) (m760 h7)
        · exact not_inRange_of_apart' (cellAddr_noWrap hnwK hkk) (cellAddr_noWrap hnwPg hpg)
            (cells_apart (pages_disjoint hD) hkk hpg hka) hp hc
    · have hka : kk ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le hpg hkk)
      simp only [hka, ↓reduceIte]; exact H.mem.fresh kk hkk
    · by_cases hka : kk = a
      · subst hka; simp at hkk
      · simp only [hka, ↓reduceIte] at hkk; exact H.mem.linkedLt kk hkk
  -- The loop at the new `Mem`, a step to it, the locals kept.
  have hblk : s.hm.blocks (readMid x a) = s.hm.blocks x := by rw [readMid_eq h.used]; rfl
  have hrsp' : rspOf m' = c.R := by
    show m'.regs.get64 .rsp = c.R
    rw [hm'.regs .rsp _ hL.rsp]
    exact (eval_ptr hb0r 8).trans (BitVec.sub_add_cancel _ _)
  have hdf : m'.df = false := hm'.df.trans hon.df
  have hon' : On c { s with mem := readMid x a } L m' := by
    refine On.of_mem hon hrsp' hdf hk hs (fun p hw ↦ ?_) hfull hblk fun p hp ↦ hs p fun hw ↦ ?_
    · rcases cls p hw with ⟨hf, hl⟩ | h7 | hc
      · exact .inl ⟨hf, (hok0 p hl).1.2⟩
      · exact .inr ⟨_, List.mem_cons_self, m760 h7⟩
      · exact .inr ⟨_, hpgB, cellInPg hc⟩
    · have hpM : InRange c.ma memBytes p := Hints.inRange_sub (o := 728) (by decide) hp
      rcases cls p hw with ⟨hf, -⟩ | h7 | hc
      · exact not_inRange_of_apart' hnwF hnwM hapFM hf hpM
      · exact SegWalk.not_both_off hnwM (o := 728) (k := 8) (o' := 760) (k' := 4) (by decide)
          (by decide) (by decide) hp h7
      · exact page_not_mem hD ⟨_, page_mem (by simpa using hpg), cellInPg hc⟩ hpM
  have hstep : Step c s { s with mem := readMid x a } [] m m' :=
    E3.Set.Step.of_mem hon hk hs (fun p hw ↦ by
      rcases cls p hw with ⟨hf, -⟩ | h7 | hc
      · exact ⟨_, hFr, hf⟩
      · exact ⟨_, inRegs List.mem_cons_self, m760 h7⟩
      · exact ⟨_, inRegs hpgB, cellInPg hc⟩) hblk
  have hkeep : KeepsLocals c false m m' := fun p hp ↦ hs p fun hw ↦ by
    have hpf := local_inFrame hnwF hp
    rcases cls p hw with ⟨-, hl⟩ | h7 | hc
    · exact (hok0 p hl).2 hp
    · exact (frameNotMem hpf).1 h7
    · exact (frameNotMem hpf).2 hc
  -- The prefix's slots, off the writes.
  obtain ⟨⟨h1, h2⟩, h3⟩ : (missAt readLim 1264 8 [8, 32] = true ∧
      missAt readLim 112 8 [8, 32] = true) ∧ missAt readLim 448 1 [8, 32] = true := by
    simpa only [pstMiss, Bool.and_eq_true] using hL.miss
  have kept : ∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n →
      missAt readLim o n [8, 32] = true → WordAt m.dmem (c.slot o) n v →
      WordAt m'.dmem (c.slot o) n v := fun hle hn hmiss hw ↦
    hon.slot_kept hwf hm' hL.within (by decide) hle hn hmiss hw
  refine ⟨⟨h.pst.on0, h.pst.iter0, hon', Step.trans h.pst.on0 hon h.pst.step hstep,
    KeepsLocals.trans h.pst.keeps hkeep, kept (by decide) (by decide) h1 h.pst.count,
    h.pst.same, kept (by decide) (by decide) h2 h.pst.o3,
    kept (by decide) (by decide) h3 h.pst.modeByte⟩, ?_, ?_, ?_, ?_, fun r hr ↦ hm'.regs r _ (hL.keep r hr)⟩
  · have e : (Sym.load 6 8 8).eval env = BitVec.ofNat 64 (x.cells a).word.c1.lane.toNat :=
      hld hcell.c1
    have := spill_word hm' (o := 96) (by decide) hL.w96
    rwa [e, E1.toNat_ofNat_lt (x.cells a).word.c1.lane.toNat_lt] at this
  · have e : (Sym.load 6 24 4).eval env = BitVec.ofNat 64 (x.cells a).count := hld24
    have := spill_word hm' (o := 720) (by decide) hL.w720
    rwa [e, E1.toNat_ofNat_lt (by omega)] at this
  · rw [show reg m' .rbp = _ from hm'.regs .rbp _ hL.rbp]
    exact hld (o := 0) (by rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact hcell.c0)
  · rw [show reg m' .r15 = _ from hm'.regs .r15 _ hL.r15]
    exact hld hcell.c2

end

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref
