module

public import ProverX64V3Clmul.Execute.WalkMem.Fails
public import ProverX64V3Clmul.Execute.WalkMem.E5.Out.LoopWalks
public import ProverX64V3Clmul.Execute.WalkMem.E5.Out.Model
public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.Put
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail.Common
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Modes.Eval
public import ProverX64V3Clmul.Execute.WalkMem.E5.Pre.Input
public import ProverX64V3Clmul.Execute.WalkMem.E3.Xor.Body.BackKit
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `KECCAK` handler (x86-64): the unplaced write's loop

The unplaced write (`keccakWrite`'s `none` branch, `unplacedWrite`) puts and counts the output's
cells `base + j`, `j < n` (`n` the `written` cells, `two ? 2 : 13`), one per pass of the loop at
`.LBB484_879` (5940). `LoopAt j` is the loop's state at its head, cell `j` next (and past the last,
`j = n`, at `6073`):

- `head_step`: the head's walk (`headOk`): `base + j` past `MAX_CELLS`, `ExecError::new` and the
  error exit (`oom_exitAt`); else the put (`putK`, `E2.put_cellG`), its error the op's; else the
  bump (`bumpOk`, `On.bumpLeafW`), at the head again (`j + 1 < n`) or at `6073` (`j + 1 = n`):
  `loop_body`;
- `loop_run`: from the head at `j`, `6073` with the `n` cells written, or the op's error end, or a stop (`OpExit`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5.Out

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E3 (slot_load cellEx cellEx_base5 cellEx_base6 entry_eval
  cell_eval)
open ProverX64V3Clmul.Execute.WalkMem.E2 (hasC isStop stopLeaf ev_at)
open ProverX64V3Clmul.Execute.WalkMem.E3.Xor (XRun lt_used_put)
open ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail (bumpLim usedLe rsp_R reg_kept)
open ProverX64V3Clmul.Execute.WalkMem.E5 (unplacedWrite unplacedStep unplacedWrite_succ
  unplacedStep_lt unplacedStep_ge unplacedWrite_error_le)
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec WordE)
open ProverX64V3Clmul.Execute.SegRun (pageCells)
open ProverAsm.Model.Execute (Op Mem maxCells maxSteps Fault)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Semantics (KeccakFlags KeccakState cellsOfState)
open LeanVM.Parameters (E K)
open ProverAsm.Model.Trace (readCountsN)

@[expose] public section

/-- **An op's error end** (`OpPost`'s third branch): at the error exit with `runOp` failing, a `Step`, the fixed locals kept; or a stop. -/
def OpExit [Host] (c : Ctx) (k : Nat) (s : LS) (L : Nat) (op : Op) (m : MachineData) (st : MachineState) : Prop :=
  (KeepsSlots c m st.data ∧ st.pc = Host.addrOf (k + 7658) ∧ ∃ (s' : LS) (eb : List Region) (f : Fault),
    On c s' L st.data ∧ Step c s s' eb m st.data ∧ ErrFor c st.data.dmem eb (SegWalk.faultTag f) ∧
      (∀ b ∈ eb, b ∉ s'.blocks) ∧ ProverAsm.Model.Execute.runOp c.plan s.ks s.mem s.r op = .error f) ∨
    Runtime.FailStop (OpFails c s op ∧ c.Wide) st

theorem OpExit.post [Host] {c : Ctx} {k L : Nat} {s : LS} {op : Op} {m : MachineData} {st : MachineState} (h : OpExit c k s L op m st) : OpPost c k s L op m st :=
  h.imp (fun ⟨hk, h⟩ ↦ ⟨hk, .inr (.inr h)⟩) id

/-! ## Arithmetic -/

section
variable [Kraken.Labels] {env : Env}

/-- `base + j`, `leaq (%rcx, %rbp)`. -/
theorem cellS_eval {j b : Nat} (h : env.regs .rcx = BitVec.ofNat 64 b) (hb : b + j < 2 ^ 64) :
    (cellS j).eval env = BitVec.ofNat 64 (b + j) := by
  unfold cellS
  split
  · rename_i hj; subst hj; exact h
  · exact E5.Pre.add_eval h rfl hb

/-- The cell past `MAX_CELLS`. -/
theorem oomC_eval {j b : Nat} (h : env.regs .rcx = BitVec.ofNat 64 b) (hb : b + j < 2 ^ 64) :
    (oomC j).eval env = !decide (b + j < maxCells) := by
  show (!(SBool.cmp .ult .W64 (cellS j) (.lit 268435456)).eval env) = _
  rw [E5.Pre.ult_eval (cellS_eval h hb) hb]

/-- The cell in 32 bits. -/
theorem r15S_eval {j b : Nat} (h : env.regs .rcx = BitVec.ofNat 64 b) (hb : b + j < 2 ^ 32) :
    (r15S j).eval env = BitVec.ofNat 64 (b + j) := by
  apply BitVec.eq_of_toNat_eq
  show (BinOp.apply .add .W32 (BitVec.ofNat 64 j) (env.regs .rcx)).toNat = _
  rw [h]
  simp only [BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth, BitVec.toNat_add,
    BitVec.toNat_ofNat]
  omega

/-- `used ≤` the cell. -/
theorem usedC_eval {j b u : Nat} (h : env.regs .rcx = BitVec.ofNat 64 b) (hb : b + j < 2 ^ 32)
    (hu : env.load 2 736 8 = BitVec.ofNat 64 u) (hu64 : u < 2 ^ 64) :
    (usedC j).eval env = decide (u ≤ b + j) :=
  E4.Deref.Modes.usedLe_eval hu (r15S_eval h hb) hu64 (by omega)

/-- Cell `j + 1` against the count `n` at `112(%rsp)`. -/
theorem moreC_eval {j n : Nat} (hn : env.load 0 120 8 = BitVec.ofNat 64 n) (hn64 : n < 2 ^ 64)
    (hj : j + 1 < 2 ^ 64) : (moreC j).eval env = !decide (n = j + 1) := by
  show (!(SBool.cmp .eq .W64 (.load 0 120 8) (.lit (j + 1))).eval env) = _
  rw [E5.Pre.eq64_eval (a := .load 0 120 8) (b := .lit (j + 1)) hn rfl hn64 hj]

end

/-! ## The words the loop keeps -/

/-- **A frame word a leaf's writes `lim` miss** (all in region `0`, or within their regions). -/
def missAll (lim : List (Nat × Nat × Nat)) (ex : List Nat) (o n : Nat) : Bool :=
  lim.all fun q ↦ if q.1 = 0 then decide (q.2.2 ≤ o + 8) || decide (o + 8 + n ≤ q.2.1)
    else decide (q.2.2 ≤ ((fixedSizes ++ ex)[q.1]?).getD 0)

/-- The words the loop keeps, `(offset, bytes)`: `n`, `base`, the fill, the cells' limbs; the
entry's pc, program, steps and count. -/
def loopOffs : List (Nat × Nat) :=
  [(112, 8), (128, 8), (2072, 8), (20, 4), (72, 8), (1232, 8), (1264, 8)] ++
    ((List.range 13).flatMap fun i ↦ [(480 + 16 * i, 8), (488 + 16 * i, 8)]) ++
    (List.range 17).map fun i ↦ (2208 + 4 * i, 4)

theorem loopOffs_read {i : Nat} (hi : i < 17) : (2208 + 4 * i, 4) ∈ loopOffs :=
  List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)

/-- The head's writes miss the written cells' counts' slots. -/
theorem head_miss_cw : ∀ t < 13, missAll [(0, 1328, 1352)] [] (2276 + 4 * t) 4 = true := by
  decide

/-- The bump of cell `j` writes no other written cell's count's slot. -/
theorem bump_miss_cw : ∀ j < 13, ∀ t < 13, t ≠ j →
    missAll (bumpLim ++ cntLim j) [8, 32] (2276 + 4 * t) 4 = true := by
  decide

theorem loopOffs_cell {i : Nat} (hi : i < 13) :
    (480 + 16 * i, 8) ∈ loopOffs ∧ (488 + 16 * i, 8) ∈ loopOffs := by
  refine ⟨List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.2
    ⟨i, List.mem_range.2 hi, by simp⟩)), List.mem_append_left _ (List.mem_append_right _
    (List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, by simp⟩))⟩

/-- The head's put stage writes miss the loop's words. -/
theorem head_miss : ∀ w ∈ loopOffs, missAll [(0, 1328, 1352)] [] w.1 w.2 = true := by decide

/-- The bump's writes miss the loop's words. -/
theorem bump_miss : ∀ j < 13, ∀ w ∈ loopOffs, missAll (bumpLim ++ cntLim j) [8, 32] w.1 w.2 = true := by
  decide

/-- The loop's words lie in the frame, off the put's result `1024(%rsp)`. -/
theorem offs_frame : ∀ w ∈ loopOffs, w.1 + 8 + w.2 ≤ frameBytes ∧ 0 < w.2 ∧
    (w.1 + w.2 ≤ 1024 ∨ 1024 + 104 ≤ w.1) := by decide

theorem cntLim_ff : ∀ j < 13, frameFree false [5] (cntLim j) = true := by decide

theorem cntLim_frame : ∀ j < 13, ∀ q ∈ cntLim j, q.1 = 0 ∧ q.2.2 ≤ frameBytes := by decide

theorem headLim_ok : slotFree [] [(0, 1328, 1352)] = true ∧
    [(0, 1328, 1352)].all (fun q ↦ q.1 == 0) = true ∧
    [(20, 4), (72, 8), (1232, 8), (1264, 8)].all (fun on ↦ [(0, 1328, 1352)].all fun q ↦
      decide (q.2.2 ≤ on.1 + 8) || decide (on.1 + 8 + on.2 ≤ q.2.1)) = true := by decide

/-! ## The loop's state -/

variable [Host] {k : Nat} {c : Ctx} {L : Nat}

/-- **At the loop's head, cell `j` next**, the op entered at `m0` from `s0`, the lanes pushed at `sP`
(its `Mem` the reads'), the output `ys` in the layout `odd`, `n` cells from `base`: `XRun` from the
entry; the run, the hints and the rows the entry's, the lanes and their `Vec` `sP`'s; the first `j`
cells written (`unplacedWrite`) and the counts' bound; the cells' limbs at `480 + 16 i`, `n` at
`112`, `base` at `128`, the fill `fv` at `2072`; RBP `j`, R13 `488(%rsp) + 16 j`, RCX `base`; the
reads' counts `rc` at `2208 + 4 i`, the first `j` cells' counts (from `sP`'s, `readCountsN`) at
`2276 + 4 t` and zeros past them; the counts after the first `j` bumps (`bumps`). -/
structure LoopAt (c : Ctx) (s0 : LS) (L : Nat) (m0 : MachineData) (sP : LS) (ys : KeccakState)
    (odd : Bool) (rc : List Nat) (n base fv j : Nat) (s : LS) (m : MachineData) : Prop where
  run : XRun c s0 L m0 s m
  same : s.r = s0.r ∧ s.ks = sP.ks ∧ s.es = s0.es ∧ s.rh = s0.rh ∧ s.hk = sP.hk
  mem : unplacedWrite base ys odd sP.mem j = .ok s.mem
  cnt : s.mem.CountsLe ∧ s.mem.counts ≤ 30 * s0.r.steps + 17 + j
  steps : s0.r.steps < maxSteps
  le : j ≤ n ∧ n ≤ 13
  hbase : base < maxCells
  cells : ∀ i (hi : i < 13),
    WordAt m.dmem (c.slot (480 + 16 * i)) 8 (cellsOfState ys odd ⟨i, hi⟩).c0.lane.toNat ∧
      WordAt m.dmem (c.slot (488 + 16 * i)) 8 (cellsOfState ys odd ⟨i, hi⟩).c1.lane.toNat
  wn : WordAt m.dmem (c.slot 112) 8 n
  wbase : WordAt m.dmem (c.slot 128) 8 base
  fill : WordAt m.dmem (c.slot 2072) 8 fv
  rbp : reg m .rbp = BitVec.ofNat 64 j
  r13 : reg m .r13 = c.slot (488 + 16 * j)
  rcx : reg m .rcx = BitVec.ofNat 64 base
  cr : ∀ i < 17, WordAt m.dmem (c.slot (2208 + 4 * i)) 4 (rc.getD i 0)
  cw : ∀ t < 13, WordAt m.dmem (c.slot (2276 + 4 * t)) 4
    ((readCountsN ((List.range j).map (base + ·)) sP.mem.cnt).getD t 0)
  mcnt : s.mem.cnt = bumps ((List.range j).map (base + ·)) sP.mem.cnt

/-- A frame word kept by a leaf that misses it (`missAll`). -/
theorem LoopAt.keepW {s : LS} {m m' : MachineData} (hon : On c s L m) {ex : List Region}
    {ro : List Nat} {ret : BitVec 64} (hwf : (c.env m ex ro ret).WFRo) {S : SState}
    (hm : Match (c.env m ex ro ret) S m') {lim : List (Nat × Nat × Nat)}
    (hw : writesWithin S lim = true) (hro : 0 ∉ ro) {o n v : Nat} (hle : o + 8 + n ≤ frameBytes)
    (hn : 0 < n) (hmiss : missAll lim (ex.map (·.2)) o n = true)
    (hword : WordAt m.dmem (c.slot o) n v) : WordAt m'.dmem (c.slot o) n v :=
  hon.slot_kept hwf hm hw hro hle hn hmiss hword


/-! ## The leaves' checks, unpacked -/

omit [Host] in
theorem wordW_spec {S : SState} {o : Nat} {v : Sym} (h : wordW S o v = true) :
    ∀ i < 8, findWrite 0 (o + i) S.mem = some (v, i) := fun i hi ↦ by
  have := List.all_eq_true.mp h i (List.mem_range.mpr hi)
  simpa using this

theorem headLeafOk_ret {j : Nat} {lf : Leaf} (h : headLeafOk j lf = true) {env : Env} :
    lf.stop.RetOk env k := by
  cases hs : lf.stop with
  | call l i => simp [headLeafOk, isStop, hs] at h
  | callAt t i => simp [headLeafOk, isStop, hs] at h
  | _ => trivial

theorem bumpLeafOk_ret {j : Nat} {lf : Leaf} (h : bumpLeafOk j lf = true) {env : Env}
    (hret : env.ret = (Host.addrOf (k + 8300)).toBitVec) : lf.stop.RetOk env k := by
  cases hs : lf.stop with
  | call l i =>
    show env.ret = _
    by_cases hi : i = 8300
    · rw [hi]; exact hret
    · exfalso; simp [bumpLeafOk, isStop, stopLeaf, hs, hi] at h
  | callAt t i => simp [bumpLeafOk, isStop, stopLeaf, hs] at h
  | _ => trivial

/-! ## The loop's body -/

omit [Host] in
theorem cells_c2 (ys : KeccakState) (odd : Bool) (i : Fin 13) :
    (cellsOfState ys odd i).c2.lane.toNat = 0 := rfl

/-- **A leaf's 8-byte frame word**: where the leaf writes `v` at region `0`'s `o + 8`, slot `o`
holds `v`'s value. -/
theorem leaf_word {ex : List Region} {ro : List Nat} {ret : BitVec 64} {S : SState}
    {m st : MachineData} (hm : Match (c.env m ex ro ret) S st) {o : Nat} (hle : o + 16 ≤ frameBytes)
    {v : Sym} (hw : wordW S (o + 8) v = true) {w : Nat}
    (hv : v.eval (c.env m ex ro ret) = BitVec.ofNat 64 w) (hw64 : w < 2 ^ 64) :
    WordAt st.dmem (c.slot o) 8 w := by
  have hb0 : (c.env m ex ro ret).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have := E3.wordAt_of_write hm hb0 (o := o + 8) (n := 8) (by omega) (wordW_spec hw)
    (by rw [hv, E1.toNat_ofNat_lt hw64]; exact hw64)
  rwa [hv, E1.toNat_ofNat_lt hw64, WalkMem.slot_eq] at this

/-- **The loop's words kept** by a stage that keeps every word of `loopOffs`. -/
def KeepsLoop (c : Ctx) (m m' : MachineData) : Prop :=
  ∀ w ∈ loopOffs, ∀ v, WordAt m.dmem (c.slot w.1) w.2 v → WordAt m'.dmem (c.slot w.1) w.2 v

omit [Host] in
theorem KeepsLoop.trans {m1 m2 m3 : MachineData} (h1 : KeepsLoop c m1 m2) (h2 : KeepsLoop c m2 m3) :
    KeepsLoop c m1 m3 := fun w hw v hv ↦ h2 w hw v (h1 w hw v hv)

/-- **The loop's body**: from the head, cell `j < n` next, the head with cell `j + 1` next (or
`6073` past the last cell), the op's error exit, or a stop. -/
theorem loop_body (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewAllocSpec c.rt c.S)
    (hG : MemGrowSpec c.rt c.S) (hC : MemConflictSpec c.rt c.S) (hSp : MemSpreadSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {s0 : LS} {m0 : MachineData} (h0 : On c s0 L m0) {op : Op} {sP : LS}
    {ys : KeccakState} {odd : Bool} {rc : List Nat} {n base fv : Nat}
    (hop : ∀ e, unplacedWrite base ys odd sP.mem n = .error e →
      ProverAsm.Model.Execute.runOp c.plan s0.ks s0.mem s0.r op = .error e)
    {j : Nat} (hj : j < n) {s : LS} {m : MachineData}
    (h : LoopAt c s0 L m0 sP ys odd rc n base fv j s m) :
    Eventually (step1 Host.exe) (fun st ↦
      ((st.pc = Host.addrOf (k + 5940) ∧ j + 1 < n ∨ st.pc = Host.addrOf (k + 6073) ∧ j + 1 = n) ∧
        ∃ s', LoopAt c s0 L m0 sP ys odd rc n base fv (j + 1) s' st.data) ∨
      OpExit c k s0 L op m0 st) ⟨m, Host.addrOf (k + 5940)⟩ := by
  have hx := h.run
  have hon := hx.on
  have H := hon.held
  have hnw := hon.frame_noWrap
  have hj13 : j < 13 := by have := h.le; omega
  have hb28 : base < 2 ^ 28 := h.hbase
  set env := c.env m [] [] 0 with henv
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hb2 : env.regions[2]? = some (c.ma, memBytes) := rfl
  have hwf : env.WFRo := hon.env_wf (by simp) (by simp) (by simp)
  have hptr : ∀ {e : Env} (o : Nat), e.regions[0]? = some (c.R - 8#64, frameBytes) →
      (Sym.ptr 0 ((o + 8 : Nat) : Int)).eval e = c.slot o := fun o hb ↦
    (eval_ptr hb (o + 8)).trans (WalkMem.slot_eq c o)
  have hm : Match env (headS j) m := by
    refine hon.handler_match (by simp) (by simp) (fun p hp ↦ ?_) (by simp) (by simp)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact h.rbp
    · show reg m .r13 = _
      rw [h.r13, show 496 + 16 * j = 488 + 16 * j + 8 by omega]
      exact (hptr _ hb0).symm
  have hrcx : env.regs .rcx = BitVec.ofNat 64 base := h.rcx
  obtain ⟨lv, hwH, hokH⟩ := walkOk_spec (head_ok j hj13)
  have hokL : ∀ lf ∈ lv, headLeafOk j lf = true := fun lf hlf ↦ List.all_eq_true.mp hokH lf hlf
  refine walk_cases hpl hwH hwf (fun lf hlf ↦ headLeafOk_ret (hokL lf hlf)) rfl hm
    fun lf hlf st1 ⟨hm1, hcs, hpc1⟩ ↦ ?_
  have hl := hokL lf hlf
  unfold headLeafOk at hl
  simp only [Bool.or_eq_true, Bool.and_eq_true, isStop, hasC, decide_eq_true_eq, beq_iff_eq] at hl
  rcases hl with ⟨⟨⟨hstop, hoom⟩, hmem⟩, hrsp⟩ |
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hst, hnoom⟩, hww⟩, hw0⟩, hw8⟩, hw16⟩, hrsp⟩, hr15⟩, hr14⟩, hrbx⟩, hr12⟩, hr13⟩,
      hrbp⟩
  · -- Past `MAX_CELLS` (5950): `ExecError::new` and the error exit.
    rw [hstop] at hpc1
    have hge : maxCells ≤ base + j := by
      have h1 := E2.cond_of hcs hoom
      rw [oomC_eval hrcx (by omega)] at h1
      simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h1
      omega
    obtain ⟨hd1, hr1, hdf1, hon1⟩ := hon.leaf_quiet hwf hm1 hmem hrsp
    have hx1 : XRun c s0 L m0 s st1.data := hx.same h0 hd1 (hr1.trans hon.rsp) hdf1
    obtain ⟨lv2, hw2, hl2⟩ := oR_ok
    refine (oom_exitAt hpl hS hbaby (oo := 1024) (of := 1680) (by decide) (by decide)
      (.inl (by decide)) (by decide) o_eq o_leaf hw2 hl2 hon1 hpc1
      (prog_load (op := 72) hx1.program) fun _ hm ↦ hon1.pcIs_dx hm o_dx).mono ?_
    have hrunE : ProverAsm.Model.Execute.runOp c.plan s0.ks s0.mem s0.r op = .error .outOfMemory := by
      refine hop _ (unplacedWrite_error_le ?_ hj)
      rw [unplacedWrite_succ, h.mem]
      exact unplacedStep_ge hge
    rintro st' (⟨hpc', hkl, s', eb, hon', hstep', herrAt, hfresh, -, -⟩ | hstop)
    · refine .inr (.inl ⟨fun p hp ↦ (hkl p (.inl hp)).trans (hx1.keeps p hp), hpc', s',
        eb, .outOfMemory, hon', Step.trans h0 hx1.on hx1.step hstep', herrAt, hfresh, hrunE⟩)
    · exact .inr (.inr (hstop.with ⟨_, hrunE⟩))
  -- The put's start (5970 or 6050).
  have ha : base + j < maxCells := by
    have h1 := E2.cond_of hcs hnoom
    rw [oomC_eval hrcx (by omega)] at h1
    simpa using h1
  have ha32 : base + j < 2 ^ 32 := by unfold maxCells at ha; omega
  have hms : ProverAsm.Model.Execute.maxSteps = 134217728 := by decide
  -- The head's stage: the cell's word at `1320(%rsp)`, the cell in R15, the `Mem` in R12.
  obtain ⟨hx1, -⟩ := hx.slotLeaf h0 hwf hm1 hrsp hww headLim_ok.1 headLim_ok.2.1 headLim_ok.2.2
  have hon1 := hx1.on
  have keep1 : KeepsLoop c m st1.data := fun w hw v hv ↦
    LoopAt.keepW hon hwf hm1 hww (by simp) (offs_frame w hw).1 (offs_frame w hw).2.1
      (head_miss w hw) hv
  have hvj : cellsOfState ys odd ⟨j % 13, Nat.mod_lt _ (by decide)⟩ =
      cellsOfState ys odd ⟨j, hj13⟩ := by
    have hf : (⟨j % 13, Nat.mod_lt _ (by decide)⟩ : Fin 13) = ⟨j, hj13⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hj13)
    rw [hf]
  set v := cellsOfState ys odd ⟨j, hj13⟩ with hvdef
  obtain ⟨hc0, hc1⟩ := h.cells j hj13
  have hl0 : (Sym.load 0 (488 + 16 * j) 8).eval env = BitVec.ofNat 64 v.c0.lane.toNat := by
    have := slot_load (c := c) (m := m) (ex := []) (ro := []) (ret := 0) (o := 480 + 16 * j) hc0
    rwa [show 480 + 16 * j + 8 = 488 + 16 * j by omega] at this
  have hl1 : (Sym.load 0 (496 + 16 * j) 8).eval env = BitVec.ofNat 64 v.c1.lane.toNat := by
    have := slot_load (c := c) (m := m) (ex := []) (ro := []) (ret := 0) (o := 488 + 16 * j) hc1
    rwa [show 488 + 16 * j + 8 = 496 + 16 * j by omega] at this
  have hv2 : v.c2.lane.toNat = 0 := cells_c2 _ _ _
  have hL : ∀ q : LeanVM.Parameters.K, q.lane.toNat < 2 ^ 64 := fun q ↦ q.lane.toNat_lt
  have hv : SegWalk.WordE st1.data.dmem (c.slot 1320) v := by
    refine ⟨leaf_word hm1 (o := 1320) (by decide) hw0 hl0 (hL _), ?_, ?_⟩
    · show WordAt _ (c.slot 1320 + BitVec.ofNat 64 8) _ _
      rw [← c.slot_shift]; exact leaf_word hm1 (o := 1328) (by decide) hw8 hl1 (hL _)
    · show WordAt _ (c.slot 1320 + BitVec.ofNat 64 16) _ _
      rw [← c.slot_shift, hv2]
      exact leaf_word hm1 (o := 1336) (by decide) hw16 rfl (by decide)
  have hr15 : reg st1.data .r15 = BitVec.ofNat 64 (base + j) :=
    (hm1.regs .r15 _ hr15).trans (r15S_eval hrcx ha32)
  have hr12 : reg st1.data .r12 = c.ma := E4.Deref.Tail.reg_ma hm1 hr12
  have he0 : reg st1.data .r14 = BitVec.ofNat 64 v.c0.lane.toNat := (hm1.regs .r14 _ hr14).trans hl0
  have he8 : reg st1.data .rbx = BitVec.ofNat 64 v.c1.lane.toNat := (hm1.regs .rbx _ hrbx).trans hl1
  have hrbp1 : reg st1.data .rbp = BitVec.ofNat 64 j := hm1.regs .rbp _ hrbp
  have hr131 : reg st1.data .r13 = c.slot (488 + 16 * j) := by
    refine (hm1.regs .r13 _ hr13).trans ?_
    rw [show 496 + 16 * j = 488 + 16 * j + 8 by omega]
    exact hptr _ hb0
  have hPS : E2.PutSt c false s L st1.data putK.rs st1.data s st1.data putK.eo :=
    ⟨hon1, hon1, Step.of_fixed hon1 (fun _ hp ↦ hp) (W := fun _ ↦ False) (fun _ _ ↦ rfl)
      (fun _ hp ↦ hp.elim), fun _ _ ↦ rfl, ⟨rfl, rfl, rfl, rfl, rfl⟩, fun _ _ ↦ rfl,
      fun _ _ _ ↦ rfl⟩
  have hput := fun i hi ↦ E2.put_cellG k hpl c hG hC hSp putK false putK_walks.toPutCore
    putK_walks.tail s s L st1.data st1.data hPS (base + j) v ha hr15 hr15 (fun _ ↦ hr12) hv hv he0
    he8 (by rw [hv2]; rfl) i hi
  have hu : env.load 2 736 8 = BitVec.ofNat 64 s.mem.used := E3.mem_load (o := 736) H.mem.mem.used
  have hu64 : s.mem.used < 2 ^ 64 := by have := E1.wordAt_lt H.mem.mem.used; simpa using this
  have hP : Eventually (step1 Host.exe)
      (E2.PutPostAt c k false s L st1.data putK putK.eo putK.tE st1.data s (base + j) v) st1 := by
    rcases hst with ⟨hstop, hc⟩ | ⟨hstop, hc⟩
    · rw [hstop] at hpc1
      have h1 := E2.cond_of hcs hc
      rw [usedC_eval hrcx ha32 hu hu64] at h1
      exact ev_at hpc1 ((hput 6050 (.inr ⟨rfl, by simpa using h1, putK_grow⟩)).mono fun _ h ↦ h.1)
    · rw [hstop] at hpc1
      have h1 := E2.cond_of hcs hc
      rw [usedC_eval hrcx ha32 hu hu64] at h1
      exact ev_at hpc1 ((hput 5970 (.inl ⟨rfl, by simpa using h1⟩)).mono fun _ h ↦ h.1)
  -- The model's step `j`: `put_counted` of `v` at `base + j`.
  have hstepj : ∀ {r : Except ProverAsm.Model.Execute.Fault (ProverAsm.Model.Execute.Mem GPow)},
      (s.mem.putCounted (base + j) v).map (·.2) = r →
      unplacedWrite base ys odd sP.mem (j + 1) = r := fun hr ↦ by
    rw [unplacedWrite_succ, h.mem, ← hr, ← hvj]
    exact unplacedStep_lt ha
  have hrunE : ∀ {f}, s.mem.put (base + j) v = .error f → ProverAsm.Model.Execute.runOp c.plan s0.ks s0.mem s0.r op = .error f := fun hf ↦ by
    refine hop _ (unplacedWrite_error_le (hstepj ?_) hj)
    rw [ProverAsm.Model.Execute.Mem.putCounted, hf]
    rfl
  refine hP.bind ?_
  rintro st (hstop | ⟨hpc, hkl, s', eb, f, hon', hst', herr, hfresh, hputE, -, -⟩ |
    ⟨hpc, s', hPS', hputO, -, hrk, -⟩)
  · exact .done _ (.inr (.inr (hstop.imp (And.imp_left fun ⟨f, hf⟩ ↦ ⟨f, hrunE hf⟩))))
  · -- The put failing: the op's error exit.
    refine .done _ (.inr (.inl ⟨fun p hp ↦ (hkl p (.inl hp)).trans (hx1.keeps p hp),
      hpc, s', eb, f, hon', Step.trans h0 hx1.on hx1.step hst', herr, hfresh, hrunE hputE⟩))
  -- The put's continuation (6004): the bump.
  have hpc6 : st.pc = Host.addrOf (k + 6004) := hpc.elim id id
  have hon2 := hPS'.on
  have H2 := hon2.held
  set a := base + j with hadef
  have hlt : a < s'.mem.used := E3.Xor.lt_used_put hputO
  have hpg : a < pageCells * s'.mem.pages := Nat.lt_of_lt_of_le hlt H2.mem.mem.usedLe
  have keep2 : KeepsLoop c st1.data st.data := fun w hw v hv ↦
    hPS'.frame.wordAt hnw (offs_frame w hw).1 (offs_frame w hw).2.2 hv
  have hreg2 : ∀ x ∈ putK.rs, reg st.data x = reg st1.data x := hPS'.regs
  have hr15' : reg st.data .r15 = BitVec.ofNat 64 a := (hreg2 .r15 (by simp [putK])).trans hr15
  set envB := c.env st.data (E3.cellEx s'.hm a) [5] (Host.addrOf (k + 8300)).toBitVec with henvB
  have hwfB : envB.WFRo := E3.On.cell_wf hon2 hpg _
  have hr15B : (Sym.reg .r15).eval envB = BitVec.ofNat 64 a := hr15'
  have hr15P : (Sym.reg .r15).eval (c.env st1.data [] [] 0) = BitVec.ofNat 64 a := hr15
  have hz : ∀ b : BitVec 64, b + BitVec.ofInt 64 0 = b := fun b ↦ BitVec.add_zero b
  have hb5 := E3.cellEx_base5 (c := c) (s := s') st.data a [5] (Host.addrOf (k + 8300)).toBitVec
  have hb6 := E3.cellEx_base6 (c := c) (s := s') st.data a [5] (Host.addrOf (k + 8300)).toBitVec
  have hpgi : a / pageCells < s'.mem.pages := by
    rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm]; exact hpg
  have hptrB : envB.load 2 8 8 = s'.hm.pt.ptr :=
    (E3.mem_load (o := 8) H2.mem.mem.pages.hdr.2).trans
      (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have hpgp : envB.load 5 0 8 = s'.hm.pg (a / pageCells) := by
    refine (E1.load_of_wordAt ?_).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
    rw [hb5, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact H2.mem.mem.pages.ptr _ hpgi
  have hb0B : envB.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  have hmB : Match envB (bumpS j) st.data := by
    refine hon2.handler_match (regs := [(.rbx, .bin .shr .W32 (.un .trunc .W32 (.reg .r15)) (.lit 16)),
      (.r14, .un (.zext .W16) .W32 (.reg .r15)), (.rbp, .lit j),
      (.r13, .ptr 0 ((496 + 16 * j : Nat) : Int))]) (ws := []) (labs := []) (bd := [])
      (al := [(E2.ptAS (.reg .r15), 5, 0), (E2.cellAS 5 (.reg .r15), 6, 0)]) (by simp) (by simp)
      (fun p hp ↦ ?_) (by simp) (fun p hp ↦ ?_)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact (hrk (.rbx, .bin .shr .W32 (.un .trunc .W32 (.reg .r15)) (.lit 16))
          (by simp [putK])).trans ((E2.pageS_evalS hr15P ha32).trans
          (E2.pageS_evalS hr15B ha32).symm)
      · exact (hrk (.r14, .un (.zext .W16) .W32 (.reg .r15)) (by simp [putK])).trans
          ((E2.low16_evalS hr15P).trans (E2.low16_evalS hr15B).symm)
      · exact (hreg2 .rbp (by simp [putK])).trans hrbp1
      · show reg st.data .r13 = _
        rw [hreg2 .r13 (by simp [putK]), hr131, show 496 + 16 * j = 488 + 16 * j + 8 by omega]
        exact (hptr _ hb0B).symm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl
      · show (E2.ptAS (.reg .r15)).eval envB = envB.base 5 + BitVec.ofInt 64 0
        rw [hb5, hz]
        exact E3.entry_eval hptrB (E2.pageS_evalS hr15B ha32)
      · show (E2.cellAS 5 (.reg .r15)).eval envB = envB.base 6 + BitVec.ofInt 64 0
        rw [hb6, hz]
        exact E3.cell_eval hpgp (E2.low16_evalS hr15B) (Nat.mod_lt _ (by decide))
  -- The counts: `put` keeps them, the bump raises the highest by one at most.
  have hsc := ProverAsm.Model.Execute.Mem.sameCounts_put hputO
  have hcle' : s'.mem.CountsLe := h.cnt.1.put hputO
  have hcnt : (s'.mem.cells a).count + 1 < 2 ^ 32 := by
    have h1 := hcle' a
    have h2 := h.cnt.2
    have h3 := h.steps
    rw [hsc.2] at h1
    rw [hms] at h3
    omega
  have hu2 : envB.load 2 736 8 = BitVec.ofNat 64 s'.mem.used := E3.mem_load (o := 736) H2.mem.mem.used
  have hu264 : s'.mem.used < 2 ^ 64 := by have := E1.wordAt_lt H2.mem.mem.used; simpa using this
  have hnoGrow : (usedLe .r15).eval envB = false := by
    have e := E4.Deref.Modes.usedLe_eval (env := envB) (t := .reg .r15) hu2 hr15B hu264 (by omega)
    unfold usedLe
    rw [e]
    exact decide_eq_false (by omega)
  obtain ⟨lvB, hwB, hokB⟩ := walkOk_spec (bump_ok j hj13)
  have hokB' : ∀ lf ∈ lvB, bumpLeafOk j lf = true := fun lf hlf ↦ List.all_eq_true.mp hokB lf hlf
  refine walk_cases hpl hwB hwfB (fun lf hlf ↦ bumpLeafOk_ret (hokB' lf hlf) rfl) hpc6 hmB
    fun lf2 hlf2 st2 ⟨hm2, hcs2, hpc2⟩ ↦ ?_
  have hl2 := hokB' lf2 hlf2
  unfold bumpLeafOk at hl2
  simp only [Bool.or_eq_true, Bool.and_eq_true, isStop, hasC, decide_eq_true_eq, beq_iff_eq,
    List.all_eq_true, List.mem_range] at hl2
  rcases hl2 with (⟨-, hgrow⟩ | ⟨-, hpast⟩) |
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hst2, -⟩, hww2⟩, h6⟩, h2⟩, hcw4⟩, hrsp2⟩, hrbp2⟩, hr132⟩, hrcx2⟩, -⟩
  · exact absurd ((E2.cond_of hcs2 hgrow).symm.trans hnoGrow) (by decide)
  · -- The page past the table: dead, the cell is below `used`.
    refine (hon2.page_dead ?_ hpg (E2.pageS_evalS hr15B ha32)).elim
    rcases hpast with h' | h'
    · exact E2.cond_of hcs2 h'
    · exact congrArg Bool.not (E2.cond_of hcs2 h')
  -- The bump.
  have hrspB : rspOf st2.data = c.R := E4.Deref.Tail.rsp_R hm2 hrsp2
  obtain ⟨hon3, hst3, hkl3, -⟩ := hon2.bumpLeafW hlt hcnt hm2 (lim0 := cntLim j) hww2
    h6 h2 (cntLim_frame j hj13)
    (cntLim_ff j hj13) rfl rfl hrspB
  have keep3 : KeepsLoop c st.data st2.data := fun w hw v hv ↦
    LoopAt.keepW hon2 hwfB hm2 hww2 (by simp) (offs_frame w hw).1 (offs_frame w hw).2.1
      (bump_miss j hj13 w hw) hv
  have keepA : KeepsLoop c m st2.data := (keep1.trans keep2).trans keep3
  have kp : ∀ {o n v : Nat}, (o, n) ∈ loopOffs → WordAt m.dmem (c.slot o) n v →
      WordAt st2.data.dmem (c.slot o) n v := fun hw hv ↦ keepA _ hw _ hv
  have kpS : ∀ {o n v : Nat}, (o, n) ∈ loopOffs → WordAt m.dmem (c.slot o) n v →
      WordAt st.data.dmem (c.slot o) n v := fun hw hv ↦ (keep1.trans keep2) _ hw _ hv
  have hx2 : XRun c s0 L m0 s' st.data :=
    hx1.next' h0 hon2 hPS'.step hPS'.keeps (kpS (by simp [loopOffs]) hx.count)
  have hx3 : XRun c s0 L m0 { s' with mem := (s'.mem.bump a).2 } st2.data :=
    hx2.next' h0 hon3 hst3 hkl3 (kp (by simp [loopOffs]) hx.count)
  -- The written cells' counts: cell `j`'s, the count before the bump, to `2276 + 4 j`; the others
  -- kept.
  have hcj : WordAt st2.data.dmem (c.slot (2276 + 4 * j)) 4 (s'.mem.cells a).count := by
    have hc6 : (Sym.load 6 24 4).eval envB = BitVec.ofNat 64 (s'.mem.cells a).count :=
      hon2.cell_count hlt _
    have := E3.wordAt_of_write hm2 hb0B (o := 2276 + 4 * j + 8) (n := 4)
      (by have : frameBytes = 2696 := rfl; omega)
      (fun i hi ↦ by rw [show 2276 + 4 * j + 8 + i = 2284 + 4 * j + i by omega]; exact hcw4 i hi)
      (by rw [hc6, E1.toNat_ofNat_lt (by omega)]; omega)
    rwa [hc6, E1.toNat_ofNat_lt (by omega), WalkMem.slot_eq] at this
  have kcw : ∀ t < 13, t ≠ j → ∀ v, WordAt m.dmem (c.slot (2276 + 4 * t)) 4 v →
      WordAt st2.data.dmem (c.slot (2276 + 4 * t)) 4 v := fun t ht hne v hv ↦ by
    have hle : 2276 + 4 * t + 8 + 4 ≤ frameBytes := by have : frameBytes = 2696 := rfl; omega
    have h1 := LoopAt.keepW hon hwf hm1 hww (by simp) hle (by decide) (head_miss_cw t ht) hv
    have h2' := hPS'.frame.wordAt hnw hle (Or.inr (show 1024 + 104 ≤ 2276 + 4 * t by omega)) h1
    exact LoopAt.keepW hon2 hwfB hm2 hww2 (by simp) hle (by decide) (bump_miss_cw j hj13 t ht hne) h2'
  have hn : WordAt st.data.dmem (c.slot 112) 8 n := kpS (by simp [loopOffs]) h.wn
  have hnlt : n < 2 ^ 64 := by have := h.le; omega
  have hme : (moreC j).eval envB = !decide (n = j + 1) :=
    moreC_eval (slot_load (o := 112) hn) hnlt (by omega)
  refine .done _ (.inl ⟨?_, { s' with mem := (s'.mem.bump a).2 }, ⟨hx3, ?_, ?_, ?_, h.steps,
    ⟨by omega, h.le.2⟩, h.hbase, fun i hi ↦ ⟨kp (loopOffs_cell hi).1 (h.cells i hi).1,
      kp (loopOffs_cell hi).2 (h.cells i hi).2⟩, kp (by simp [loopOffs]) h.wn,
    kp (by simp [loopOffs]) h.wbase, kp (by simp [loopOffs]) h.fill, ?_, ?_, ?_,
    fun i hi ↦ kp (loopOffs_read hi) (h.cr i hi), ?_, ?_⟩⟩)
  · rcases hst2 with ⟨hs, hc⟩ | ⟨hs, hc⟩
    · rw [hs] at hpc2
      have h1 := (E2.cond_of hcs2 hc).symm.trans hme
      have h2 : n ≠ j + 1 := by simpa using h1
      exact .inl ⟨hpc2, by have := h.le; omega⟩
    · rw [hs] at hpc2
      have h1 := (E2.cond_of hcs2 hc).symm.trans hme
      have h2 : n = j + 1 := by simpa using h1
      exact .inr ⟨hpc2, h2.symm⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := hPS'.same
    exact ⟨h1.trans h.same.1, h2.trans h.same.2.1, h3.trans h.same.2.2.1, h4.trans h.same.2.2.2.1,
      h5.trans h.same.2.2.2.2⟩
  · refine hstepj ?_
    rw [ProverAsm.Model.Execute.Mem.putCounted, hputO]
    rfl
  · refine ⟨hcle'.bump a, ?_⟩
    have h1 := ProverAsm.Model.Execute.Mem.bump_counts s'.mem a
    have h2 := hcle' a
    have h3 := h.cnt.2
    show (s'.mem.bump a).2.counts ≤ _
    rw [h1, hsc.2]
    rw [hsc.2] at h2
    omega
  · exact hm2.regs .rbp _ hrbp2
  · refine (hm2.regs .r13 _ hr132).trans ?_
    rw [show 512 + 16 * j = 488 + 16 * (j + 1) + 8 by omega]
    exact hptr _ hb0B
  · refine (hm2.regs .rcx _ hrcx2).trans ?_
    exact slot_load (o := 128) (kpS (by simp [loopOffs]) h.wbase)
  · -- Cell `j`'s count appended: the counts after the first `j` bumps at `base + j`.
    have hl : (readCountsN ((List.range j).map (base + ·)) sP.mem.cnt).length = j := by
      rw [readCountsN_length, List.length_map, List.length_range]
    have hcnt' : s'.mem.cnt = s.mem.cnt := ProverAsm.Model.Execute.Mem.cnt_put hputO
    intro t ht
    rw [List.range_succ, List.map_append, List.map_singleton, readCountsN_snoc, getD_append, hl]
    by_cases htj : t = j
    · subst htj
      rw [ite_eq_right (by omega), Nat.sub_self]
      show WordAt _ _ _ (bumps ((List.range t).map (base + ·)) sP.mem.cnt (base + t))
      rw [← h.mcnt, ← hcnt']
      exact hcj
    · rcases Nat.lt_or_gt_of_ne htj with hlt' | hgt
      · rw [ite_eq_left hlt']
        exact kcw t ht htj _ (h.cw t ht)
      · rw [ite_eq_right (by omega), getD_of_length_le _ (by simp; omega)]
        have := h.cw t ht
        rw [getD_of_length_le _ (by rw [hl]; omega)] at this
        exact kcw t ht htj _ this
  · show (s'.mem.bump a).2.cnt = _
    rw [List.range_succ, List.map_append, List.map_singleton, bumps_snoc, bump_cnt,
      ProverAsm.Model.Execute.Mem.cnt_put hputO, h.mcnt]


/-- **The loop run to its end**: from the head, cell `j` next with `j + d + 1 = n` cells, at
`6073` with the `n` cells written, the op's error exit, or a stop. -/
theorem loop_run (hpl : Placed ExecuteMem.code k) (hS : ExecErrorNewAllocSpec c.rt c.S)
    (hG : MemGrowSpec c.rt c.S) (hC : MemConflictSpec c.rt c.S) (hSp : MemSpreadSpec c.rt c.S)
    (hbaby : BabyBlocksPos) {s0 : LS} {m0 : MachineData} (h0 : On c s0 L m0) {op : Op} {sP : LS}
    {ys : KeccakState} {odd : Bool} {rc : List Nat} {n base fv : Nat}
    (hop : ∀ e, unplacedWrite base ys odd sP.mem n = .error e →
      ProverAsm.Model.Execute.runOp c.plan s0.ks s0.mem s0.r op = .error e) :
    ∀ d j, j + d + 1 = n → ∀ {s : LS} {m : MachineData},
      LoopAt c s0 L m0 sP ys odd rc n base fv j s m →
      Eventually (step1 Host.exe) (fun st ↦
        (st.pc = Host.addrOf (k + 6073) ∧ ∃ s', LoopAt c s0 L m0 sP ys odd rc n base fv n s' st.data) ∨
        OpExit c k s0 L op m0 st) ⟨m, Host.addrOf (k + 5940)⟩ := by
  intro d
  induction d with
  | zero =>
    intro j hjn s m h
    refine (loop_body hpl hS hG hC hSp hbaby h0 hop (by omega) h).mono ?_
    rintro st (⟨hpc, s', h'⟩ | hpost)
    · rw [show j + 1 = n by omega] at h'
      refine .inl ⟨?_, s', h'⟩
      rcases hpc with ⟨-, hlt⟩ | ⟨hp, -⟩
      · omega
      · exact hp
    · exact .inr hpost
  | succ d ih =>
    intro j hjn s m h
    refine (loop_body hpl hS hG hC hSp hbaby h0 hop (by omega) h).bind ?_
    rintro st (⟨hpc, s', h'⟩ | hpost)
    · rcases hpc with ⟨hp, -⟩ | ⟨-, heq⟩
      · exact ev_at hp (ih (j + 1) (by omega) h')
      · omega
    · exact .done _ (.inr hpost)

end

#guard_axioms loop_body
#guard_axioms loop_run

end ProverX64V3Clmul.Execute.WalkMem.E5.Out
