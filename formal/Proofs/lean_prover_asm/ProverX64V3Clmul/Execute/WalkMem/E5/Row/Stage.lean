module

public import ProverX64V3Clmul.Runtime.GrowOneAbort
public import ProverX64V3Clmul.Execute.WalkMem.E5.Row.NewChunk
public import ProverX64V3Clmul.Execute.WalkMem.E5.Out.Loop
import ProverAsm.Heavy

/-!
# `walk::<Mem>`'s `KECCAK` handler (x86-64): the row's staging and push

From the write's end (`6557`, `.LBB484_961`): the row's first 152 bytes staged at `464(%rsp)` from
`2176(%rsp)` (`stage_ok`), then the `Krow` table's row count's low 14 bits: zero, a new chunk
(`push_newChunkK`, from `6575`); else the last chunk (`push_inChunkK`, from `6596`). The back edge
`5720` (`KPushPost`), or a stop (`kpush_ok`).
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E5.Row

open ProverX64V3Clmul.Runtime (GrowOneAbortFor)
open ProverX64V3Clmul.Runtime (AllocAbort FailStop)
open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E3 (slot_load)
open ProverX64V3Clmul.Execute.WalkMem.E2 (hasC isStop)
open ProverAsm.Runtime.X64.GrowOneCopies (drowVecGrowOneSym)
open ProverAsm.Model.Trace (Emit esCnt esBc rowCounts)

@[expose] public section

/-- **The row count's test** (`movzwl 1672(%rsp)`; `test $16383`): its low 14 bits zero. -/
theorem chunkZ_eval [Kraken.Labels] {env : Env} {n : Nat}
    (h : env.load 0 1680 2 = BitVec.ofNat 64 (n % 256 ^ 2)) :
    chunkZ.eval env = decide (n % chunkRows = 0) := by
  show CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (UnOp.apply (.zext .W16) .W32 (env.load 0 1680 2))
    (BitVec.ofNat 64 16383)) (BitVec.ofNat 64 0) = _
  rw [h]
  have e : n % 65536 % 4294967296 &&& 16383 = n % chunkRows := by
    rw [Nat.mod_eq_of_lt (a := n % 65536) (by omega),
      show (16383 : Nat) = 2 ^ 14 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_mod_of_dvd _ (by decide)]
  simp only [CmpOp.apply]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro he
    have := congrArg BitVec.toNat he
    simp [UnOp.apply, BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth] at this
    omega
  · intro he
    apply BitVec.eq_of_toNat_eq
    simp [UnOp.apply, BinOp.apply, low, ext, Width.bits, BitVec.toNat_setWidth]
    omega

variable [Host] {k : Nat} {c : Ctx} {s0 : LS} {L : Nat} {m0 : MachineData}

/-- **`KECCAK` at the write's end** (`6557`), entered at `m0` in `s0`: as `KPushRun`, but the row's
first 152 bytes `g i` at `2176(%rsp) + 8 i` (the placed fills, then the counts), not yet staged. -/
structure KStageRun (c : Ctx) (s0 : LS) (L : Nat) (m0 : MachineData) (e : Emit) (g : Nat → Nat)
    (s : LS) (m : MachineData) : Prop where
  on : On c s L m
  step : Step c s0 s [] m0 m
  keeps : KeepsSlots c m0 m
  pc : WordAt m.dmem (c.slot 20) 4 s0.r.pc
  steps : WordAt m.dmem (c.slot 1232) 8 s0.r.steps
  same : s.r = s0.r ∧ s.es = s0.es ∧ s.rh = s0.rh
  src : ∀ i < 19, WordAt m.dmem (c.slot (2176 + 8 * i)) 8 (g i)
  placed : ∀ i < 4, g i = (e.placed[i]!).toNat
  fill : WordAt m.dmem (c.slot 2072) 8 e.fill.toNat
  tab : tableOf e.ins = 5
  epc : e.pc.toNat = s0.r.pc
  efp : e.fp.toNat = s0.r.fp
  bc : WordAt m.dmem (c.slot 1264) 8 (esBc s0.es s0.r.pc)
  bcLt : esBc s0.es s0.r.pc < 2 ^ 32
  cnts : ∀ i < 30, g (4 + i / 2) / 2 ^ (32 * (i % 2)) % 2 ^ 32 =
    (rowCounts e (esCnt s0.es)).getD i 0

theorem stagedOk_ret {lf : Leaf} (h : stagedOk lf = true) {env : Env} : lf.stop.RetOk env k := by
  cases hs : lf.stop with
  | call l i => simp [stagedOk, isStop, hs] at h
  | callAt t i => simp [stagedOk, isStop, hs] at h
  | _ => trivial

/-- **The row's staging and push** (`6557`): at `KStageRun`, the row of the step `e` pushed into
the `Krow` table (a new chunk or the last one); the back edge (`KPushPost`), or a stop. -/
theorem kpush_ok {iE : Nat} (hE : RowEnd iE) (hmal : MallocSpec c.rt c.S)
    (hgo : GrowOneAbortFor drowVecGrowOneSym 24 8 c.rt c.S) (hpl : Placed ExecuteMem.code k)
    (h0 : On c s0 L m0) {e : Emit} {g : Nat → Nat} {s : LS} {m : MachineData}
    (hb : KStageRun c s0 L m0 e g s m) :
    Eventually (step1 Host.exe) (fun st ↦ KPushAt iE c k s0 L m0 e s st ∨ AllocAbort st)
      ⟨m, Host.addrOf (k + 6557)⟩ := by
  have hon := hb.on
  have hnw := hon.frame_noWrap
  have hfb : frameBytes = 2696 := rfl
  obtain ⟨hr, hes, hrh⟩ := hb.same
  set env := c.env m [] [] 0 with henv
  have hwf : env.WFRo := hon.env_wf (by simp) (by simp) (by simp)
  have hm : Match env E5.Pre.sNone m :=
    hon.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)
  have hb0 : env.regions[0]? = some (c.R - 8#64, frameBytes) := rfl
  obtain ⟨lv, hw, hok⟩ := stage_ok
  have hokL : ∀ lf ∈ lv, stagedOk lf = true := fun lf hlf ↦ List.all_eq_true.mp hok lf hlf
  refine walk_cases hpl hw hwf (fun lf hlf ↦ stagedOk_ret (hokL lf hlf)) rfl hm
    fun lf hlf st1 ⟨hm1, hcs, hpc1⟩ ↦ ?_
  have hl := hokL lf hlf
  unfold stagedOk at hl
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq,
    isStop, hasC, decide_eq_true_eq] at hl
  obtain ⟨⟨⟨⟨hww, hrsp⟩, -⟩, hwords⟩, hbr⟩ := hl
  -- The staging: spills at `464(%rsp)` only.
  have hlim0 : [((0 : Nat), (472 : Nat), (624 : Nat))].all (fun q ↦ q.1 == 0) = true := rfl
  obtain ⟨hon1, hks1, hst1⟩ := hon.leafS hwf hm1 hrsp hww (by decide)
  have hs1 : SameOutside m.dmem st1.data.dmem (limW env [(0, 472, 624)]) :=
    hm1.sameOutside_within hwf hww
  have off : ∀ {o n : Nat}, o + 8 + n ≤ frameBytes → 0 < n → (o + 8 + n ≤ 472 ∨ 624 ≤ o + 8) →
      ∀ p, InRange (c.slot o) n p → st1.data.dmem.get? p = m.dmem.get? p :=
    fun hle hn hout p hp ↦ hs1 p (E3.Xor.slot_notLim hb0 hnw hlim0 hle hn (by
      simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.or_eq_true, decide_eq_true_eq]
      omega) hp)
  have keep : ∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n → (o + 8 + n ≤ 472 ∨ 624 ≤ o + 8) →
      WordAt m.dmem (c.slot o) n v → WordAt st1.data.dmem (c.slot o) n v :=
    fun hle hn hout hw ↦ wordAt_keep hw (off hle hn hout)
  have back : ∀ {o n v : Nat}, o + 8 + n ≤ frameBytes → 0 < n → (o + 8 + n ≤ 472 ∨ 624 ≤ o + 8) →
      WordAt st1.data.dmem (c.slot o) n v → WordAt m.dmem (c.slot o) n v :=
    fun hle hn hout hw ↦ wordAt_keep hw fun p hp ↦ (off hle hn hout p hp).symm
  have hstaged : ∀ i < 19, WordAt st1.data.dmem (c.slot (464 + 8 * i)) 8 (g i) := by
    intro i hi
    have hg64 : g i < 2 ^ 64 := E1.wordAt_lt (hb.src i hi)
    have hv : (Sym.load 0 (2184 + 8 * i) 8).eval env = BitVec.ofNat 64 (g i) := by
      have := slot_load (c := c) (m := m) (ex := []) (ro := []) (ret := 0) (o := 2176 + 8 * i)
        (hb.src i hi)
      rwa [show 2176 + 8 * i + 8 = 2184 + 8 * i by omega] at this
    have hwi : Out.wordW lf.S (464 + 8 * i + 8) (.load 0 (2184 + 8 * i) 8) = true := by
      rw [show 464 + 8 * i + 8 = 472 + 8 * i by omega]; exact hwords i hi
    exact Out.leaf_word hm1 (o := 464 + 8 * i) (by omega) hwi hv hg64
  have hrun : KPushRun c s0 L m0 e g s st1.data :=
    { on := hon1, step := Step.trans h0 hon hb.step hst1
      keeps := fun p hp ↦ (hks1 p hp).trans (hb.keeps p hp)
      pc := keep (by decide) (by decide) (by omega) hb.pc
      steps := keep (by decide) (by decide) (by omega) hb.steps
      same := ⟨hr, hes, hrh⟩, staged := hstaged, placed := hb.placed
      fill := keep (by decide) (by decide) (by omega) hb.fill
      tab := hb.tab, epc := hb.epc, efp := hb.efp
      bc := keep (by decide) (by decide) (by omega) hb.bc, bcLt := hb.bcLt, cnts := hb.cnts }
  -- The `Krow` table's rows and its row count's test.
  obtain ⟨n, hn⟩ := hon1.rowsAt (j := 5) (by decide)
  rw [rows5, hrh] at hn
  have hsl : ∀ o : Nat, c.slot 1648 + BitVec.ofNat 64 o = c.slot (1648 + o) := fun o ↦
    (c.slot_shift 1648 o).symm
  have hcount1 : WordAt st1.data.dmem (c.slot 1672) 8 n := by
    have := hn.2.1; rwa [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, hsl] at this
  have hcount : WordAt m.dmem (c.slot 1672) 8 n := back (by decide) (by decide) (by omega) hcount1
  have htest := chunkZ_eval (env := env) (n := n)
    (slot_load (o := 1672) (E3.wordAt_low (n := 2) (m := 6) hcount))
  rcases hbr with ⟨hstop, hz⟩ | ⟨⟨⟨hstop, hz⟩, h14⟩, hbx⟩
  · -- A multiple of `CHUNK`: a new chunk.
    rw [hstop] at hpc1
    have hz' : n % chunkRows = 0 := by
      have := htest.symm.trans (E2.cond_of hcs hz); simpa using this
    rw [state_eta hpc1]
    exact push_newChunkK hE hmal hgo hpl h0 hrun hn hz'
  · -- Else the last chunk.
    rw [hstop] at hpc1
    have hz' : n % chunkRows ≠ 0 := by
      have := htest.symm.trans (E2.cond_of hcs hz); simpa using this
    have hptr : reg st1.data .r14 = (tableHdr s0.rh 5).outer.ptr := by
      have h1 := hn.1.2.1
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, hsl] at h1
      have hl : env.load 0 1664 8 = BitVec.ofNat 64 (tableHdr s0.rh 5).outer.ptr.toNat :=
        slot_load (o := 1656) (back (by decide) (by decide) (by omega) h1)
      refine (hm1.regs .r14 _ h14).trans ?_
      show env.load 0 1664 8 = _
      rw [hl]
      simp
    have hlen : reg st1.data .rbx = BitVec.ofNat 64 (tableHdr s0.rh 5).chunks.length := by
      refine (hm1.regs .rbx _ hbx).trans ?_
      have h1 := hn.1.2.2.1
      rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, hsl] at h1
      exact slot_load (o := 1664) (back (by decide) (by decide) (by omega) h1)
    rw [state_eta hpc1]
    exact push_inChunkK hE hpl h0 hrun hn hz' hptr hlen

end

#guard_axioms kpush_ok

end ProverX64V3Clmul.Execute.WalkMem.E5.Row
