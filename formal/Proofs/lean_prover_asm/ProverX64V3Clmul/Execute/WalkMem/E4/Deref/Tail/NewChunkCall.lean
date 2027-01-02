module

public import ProverX64V3Clmul.Runtime.GrowOneAbort
public import ProverX64V3Clmul.Execute.WalkMem.RowsFit
public import ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail.NewChunk
public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.ChunkCall
public import ProverX64V3Clmul.Execute.WalkMem.E3.Set.NewChunk
public import ProverAsm.Runtime.X64.GrowOneCopies
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `walk::<Mem>`'s `Deref` handler (x86-64): the calls of the push into a new chunk

From a copy's `iM` (`PushCode`, `NewChunkWalksAt`; `5309` for `Deref`), its table's `n` rows a
multiple of `CHUNK`, at the push (`PushRun`):

- `iM`: `malloc(CHUNK · 24)`, its precondition `newChunkPushOk`'s first part;
- `iR`: a null result goes to 8304, `handle_error`'s call (`Set`'s `wNull`), a stop; the chunks'
  `Vec` full, `grow_one(&table.0)` (`RawVec<Vec<Drow>>`'s, `GrowOneAbortFor`), its precondition
  `newChunkPushOk`'s second part;
- from `iH`, the header and the row (`atHdr`), its end `newChunkPushOk`'s (`hdrFinish`).

`newChunkG` is the push from `malloc`'s and `grow_one`'s contracts, for any copy; `newChunkOk`
proves `Deref`'s `NewChunkOk` with it.
-/

namespace ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail

open ProverX64V3Clmul.Runtime (GrowOneAbortFor)
open ProverX64V3Clmul.Runtime (AllocAbort FailStop)
open ProverAsm.Model.Trace (esCnt esBc cntBump readCountsN rowCounts countsOf rowCounts_one
  rowCounts_three esCnt_append esBc_append)

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.ExecuteMem ProverX64V3Clmul.Execute.WalkMem
open ProverX64V3Clmul.Execute.WalkMem.E3
open ProverAsm.Model.Execute (emitOf)
open ProverAsm.Statement.RawVec (GrowOnePostFor RawVecAt)
open ProverAsm.Runtime.X64.GrowOneCopies (drowVecGrowOneSym)
open LeanVM.Semantics (DerefMode)

@[expose] public section

variable [Host]

/-- **The push into a new chunk** (`5309`): the `Drow` table's `n` rows a multiple of `CHUNK`, the
loop after the bumps (`Bumped`), the row's counts' sources (`CountsAt`) the steps' counts; the
back edge `5720` (`TailPost`) or a stop. -/
def NewChunkOk (K : MemWalkKit) (rt : Runtime) (S : Nat) : Prop :=
  ∀ k, Placed ExecuteMem.code k → ∀ (c : Ctx) s0 L m0 (s s' : LS) a2 a3 m n o1 o2 o3 mode,
    c.K = K → c.rt = rt → c.S = S → On c s0 L m0 →
    Bumped c s0 L m0 (derefBumps s.mem a2 a3) s' m →
    RowsAt m.dmem (c.slot 1584) (tableHdr s0.rh 3) n → n % chunkRows = 0 →
    OpIns (.deref o1 o2 o3 mode) (ProverAsm.Model.Trace.insAt c.prog s0.r.pc) →
    ∀ u0 u1 u2 ub, derefPush.CountsAt c m u0 u1 u2 ub →
    [u0, u1, u2] = rowCounts (emitOf c.prog s0.mem s0.r (.deref o1 o2 o3 mode)) (esCnt s0.es) →
    ub = esBc s0.es s0.r.pc →
    Eventually (step1 Host.exe) (fun st ↦
      TailPost c k s0 L m0 (emitOf c.prog s0.mem s0.r (.deref o1 o2 o3 mode)) a2 a3 s st ∨
        AllocAbort st) ⟨m, Host.addrOf (k + 5309)⟩

variable {k : Nat} {c : Ctx} {s0 s s' : LS} {L : Nat} {m0 m : MachineData}

omit [Host] in
/-- **A frame word off table `D.j`, carried** by `FrameKept`. -/
theorem FrameKept.slotWord {D : PushCode} (hj : D.j < 6) (hnw : NoWrap (c.R - 8#64) frameBytes)
    {x y : MachineData} (hf : FrameKept c D.j x y) {o n v : Nat} (hle : o + 8 + n ≤ frameBytes)
    (hn : 0 < n) (hout : o + n ≤ D.t ∨ D.t + 32 ≤ o) (hw : WordAt x.dmem (c.slot o) n v) :
    WordAt y.dmem (c.slot o) n v :=
  wordAt_keep hw fun p hp ↦ hf p (slot_above hnw hle hn hp) (slot_not_tab D hj hnw hle hn hout hp)

section
variable [Kraken.Labels] {env : Env}

omit [Host] in
/-- **`malloc`'s null test**: RAX `0`. -/
theorem null_eval' (h : (SBool.cmp .eq .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)) (.lit 0)).eval env =
    false) : env.regs .rax ≠ 0 := by
  simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self,
    beq_eq_false_iff_ne] at h
  exact h

omit [Host] in
/-- **The chunks' `Vec`'s test** (`roomC t`): its length `l` against its capacity `cp`, both
words. -/
theorem full_eval' {t l cp : Nat} (hl : env.load 0 (t + 16 + 8) 8 = BitVec.ofNat 64 l)
    (hc : env.load 0 (t + 8) 8 = BitVec.ofNat 64 cp) (hl64 : l < 2 ^ 64) (hc64 : cp < 2 ^ 64) :
    (roomC t).eval env = !decide (l = cp) := by
  show (!CmpOp.apply .eq .W64 (env.load 0 (t + 16 + 8) 8) (env.load 0 (t + 8) 8)) = _
  rw [hl, hc]
  simp only [CmpOp.apply, low_W64]
  congr 1
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]
  constructor
  · intro he
    have := congrArg BitVec.toNat he
    rwa [E1.toNat_ofNat_lt hl64, E1.toNat_ofNat_lt hc64] at this
  · rintro rfl; rfl

end

/-- **From the new chunk's header, after the calls** (`D.iH`): after `malloc`'s return `m2` (a
chunk `cp ≠ 0`) and, the chunks' `Vec` full, `grow_one`'s (`M5`, `newChunkPushOk`'s
alternatives), at `x` (`M5`'s memory, RSP `R`, the frame above `R` as at `m` but table
`D.j`): the table's `RawVecInner` `o'`, of room for one more chunk, its block mapped, not wrapping,
apart from the fixed regions and the chunk; the row count `n`, RBX the chunks' count, R15 the
chunk, `D.rK` as at `m`. The push's end with the row pushed (`PushOut`), or a stop. -/
theorem hdrFinish {D : PushCode} (hNW : NewChunkWalksAt D) (hRW : RowWalksAt D) (hj : D.j < 6)
    (hsz : rowBytes.getD D.j 0 = 24) (hpl : Placed ExecuteMem.code k) (h0 : On c s0 L m0)
    (hb : PushRun c s0 L m0 s' m) {e : ProverAsm.Model.Trace.Emit} (htab : tableOf e.ins = D.j)
    (he3 : RowOf3 e) (hepc : e.pc.toNat = s0.r.pc) (hefp : e.fp.toNat = s0.r.fp) {n : Nat}
    (hn : RowsAt m.dmem (tableAddr c D.j) (tableHdr s'.rh D.j) n) (hmod : n % chunkRows = 0)
    {m1 m2 M5 x : MachineData} (hsl1 : SpillLeaf c s' m m1) (hce1 : CallEntry c m1)
    (hrdi1 : reg m1 .rdi = BitVec.ofNat 64 (rowBytes.getD D.j 0 * chunkRows)) {σ1 : RtState}
    (hal : Allocated c.rt c.S s'.σ σ1 m1 m2 (reg m2 .rax) (rowBytes.getD D.j 0 * chunkRows)
      (MallocAligned (rowBytes.getD D.j 0 * chunkRows)) Host.refuses)
    (hrax : reg m2 .rax ≠ 0) (hrsp2 : rspOf m2 = c.R) (hdf2 : m2.df = false)
    (hM5 : M5 = m2 ∨ ∃ m3 : MachineData, SpillLeaf c s' m2 m3 ∧ CallEntry c m3 ∧
      reg m3 .rdi = tableAddr c D.j ∧
      (tableHdr s'.rh D.j).outer.cap.toNat = (tableHdr s'.rh D.j).chunks.length ∧
      GrowOnePostFor 24 8 c.rt c.S σ1 (tableHdr s'.rh D.j).outer m3 M5 ∧ rspOf M5 = c.R)
    (hd : x.dmem = M5.dmem)
    (hk2 : Mapped x.dmem (reg m2 .rax) (rowBytes.getD D.j 0 * chunkRows))
    (hk : ∀ r ∈ c.fixedRegs, Mapped x.dmem r.1 r.2)
    (hfk : FrameKept c D.j m x) (hcnt : WordAt x.dmem (tableAddr c D.j + 24#64) 8 n)
    (hrsp : rspOf x = c.R) (hdf : x.df = false) {o' : VecHdr} (hraw : RawVecAt x.dmem (tableAddr c D.j) o')
    (hlt : (tableHdr s'.rh D.j).chunks.length < o'.cap.toNat)
    (hO : Mapped x.dmem o'.ptr (24 * o'.cap.toNat) ∧ NoWrap o'.ptr (24 * o'.cap.toNat) ∧
      (∀ r ∈ c.fixedRegs, Apart o'.ptr (24 * o'.cap.toNat) r.1 r.2) ∧
      Apart o'.ptr (24 * o'.cap.toNat) (reg m2 .rax) (rowBytes.getD D.j 0 * chunkRows))
    (hbx : reg x .rbx = BitVec.ofNat 64 (tableHdr s'.rh D.j).chunks.length)
    (h15 : reg x .r15 = reg m2 .rax) (hrK : reg x D.rK = reg m D.rK)
    (h12x : reg x .r12 = reg m .r12) (hL : D.Low) {u0 u1 u2 ub : Nat}
    (hC : D.CountsAt c m u0 u1 u2 ub) (hcsE : [u0, u1, u2] = rowCounts e (esCnt s0.es))
    (hbrE : ub = esBc s0.es e.pc.toNat) :
    Eventually (step1 Host.exe) (fun st ↦ PushOut c k D s0 L m0 m e s'.mem st ∨ AllocAbort st)
      ⟨x, Host.addrOf (k + D.iH)⟩ := by
  have hon := hb.on
  have hnw := hon.frame_noWrap
  have htl : 1488 ≤ D.t := by unfold PushCode.t; omega
  have hr : s'.r = s0.r := hb.same.1
  obtain ⟨-, -, -, hCnw, hCap, -⟩ := hon.malloc_ret hsl1 hce1 hal hrax (by rw [hsz]; decide)
  have hOC := hO.2.2.2
  simp only [hsz] at hk2 hCnw hCap hOC
  have hfpW : WordAt m.dmem (c.slot 92) 4 s0.r.fp := hr ▸ hon.held.fp
  refine atHdr hNW hRW hj hsz hpl h0 hb hn hrsp hdf hk hfk hraw hcnt hlt hO.1 hO.2.1 hO.2.2.1
    hk2 hCnw (fun r hr ↦ hCap r (List.mem_append_left _ hr)) hOC hbx h15 hrK
    (hfk.slotWord hj hnw (o := 20) (by decide) (by decide) (by omega) hb.pc)
    (hfk.slotWord hj hnw (o := 92) (by decide) (by decide) (by omega) hfpW) he3 hepc hefp hL
    (hC.of_frame (fun hle hw ↦ hfk.slotWord hj hnw (by have : frameBytes = 2696 := rfl; omega)
      (by decide) (.inl (by omega)) hw) hrK h12x hL) hcsE hbrE hmod
    fun m' hrsp' hdf' hk' hvec hag hnewH hcnt' hfs hchg ↦ ?_
  obtain ⟨-, hNC⟩ := newChunkPushOk c.rt c.S c s' L m m1 D.j n e rfl rfl hon hj htab
    hn hmod hsl1 hce1 hrdi1
  have hfs' : ∀ f ∈ rowFields e (rowCounts e (esCnt s'.es)) (esBc s'.es e.pc.toNat),
      WordAt m'.dmem (reg m2 .rax + BitVec.ofNat 64 f.1) f.2.1 f.2.2 := by
    rw [hb.same.2.2.1, ← hcsE, ← hbrE]; exact hfs
  exact (hNC σ1 m2 hal hrax hrsp2 hdf2).2 M5 m' hM5 hrsp' hdf' (by rw [← hd]; exact hk') o' hvec
    (fun i hi ↦ by rw [← hd]; exact hag i hi) hnewH hcnt' hfs' (fun p hp ↦ hchg p (by rwa [hd]))

/-- **The push into a new chunk** (`D.iM`, `NewChunkWalksAt D`), from `malloc`'s and
`grow_one`'s contracts: table `D.j`'s `n` rows (24 bytes each) a multiple of `CHUNK`, the loop at
`s'` (`PushRun`); `malloc`, `grow_one` if the chunks' `Vec` is full, the header and the row of the
step `e` (on that table, `RowOf3`); the push's end (`PushOut`; `D.rK`, callee-saved, kept), or a
stop (`malloc`'s null result, `grow_one`'s). -/
theorem newChunkG {D : PushCode} (hNW : NewChunkWalksAt D) (hRW : RowWalksAt D) (hj : D.j < 6)
    (hsz : rowBytes.getD D.j 0 = 24) (hcs : calleeSaved D.rK = true) (hmal : MallocSpec c.rt c.S)
    (hgo : GrowOneAbortFor drowVecGrowOneSym 24 8 c.rt c.S) (hpl : Placed ExecuteMem.code k)
    (h0 : On c s0 L m0) (hb : PushRun c s0 L m0 s' m) {n : Nat}
    (hrows : RowsAt m.dmem (tableAddr c D.j) (tableHdr s0.rh D.j) n) (hmod : n % chunkRows = 0)
    {e : ProverAsm.Model.Trace.Emit} (htab : tableOf e.ins = D.j) (he3 : RowOf3 e)
    (hepc : e.pc.toNat = s0.r.pc) (hefp : e.fp.toNat = s0.r.fp) (hL : D.Low) {u0 u1 u2 ub : Nat}
    (hC : D.CountsAt c m u0 u1 u2 ub) (hcsE : [u0, u1, u2] = rowCounts e (esCnt s0.es))
    (hbrE : ub = esBc s0.es e.pc.toNat) :
    Eventually (step1 Host.exe) (fun st ↦ PushOut c k D s0 L m0 m e s'.mem st ∨ AllocAbort st)
      ⟨m, Host.addrOf (k + D.iM)⟩ := by
  have hon := hb.on
  have H := hon.held
  have hnw := hon.frame_noWrap
  have htl : 1488 ≤ D.t := by unfold PushCode.t; omega
  have htj : D.t + 40 ≤ 2696 := by unfold PushCode.t; omega
  have hfb : frameBytes = 2696 := rfl
  obtain ⟨hr, -, -, hrh, -⟩ := hb.same
  have hn : RowsAt m.dmem (tableAddr c D.j) (tableHdr s'.rh D.j) n := by rw [hrh]; exact hrows
  set T := tableHdr s'.rh D.j with hT
  set len := T.chunks.length with hlen
  have hNW' := hNW
  obtain ⟨⟨_, w5309, hw1, hrsp1, hrdi1, hK1, h12_1⟩, ⟨_, _, _, w5314, hmem0, hrsp0, hmemB, hrspB,
    hbxB, h15B, hKB, h12B, hwA, hrspA, hrdiA, hbxA, h15A, hKA, h12A⟩, -⟩ := hNW
  -- `D.iM`: `malloc`'s call, through its GOT slot.
  have hmS : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
  obtain ⟨hgw, hgnw, -⟩ := hon.rt.2.2.2.2.1.1 "malloc" hmS
  set ret1 := (Host.addrOf (k + D.iR)).toBitVec
  have hwf : (c.env m [(gotAddr "malloc", 8)] [5] ret1).WFRo := hon.env_wf
    (fun e he ↦ by simp only [List.mem_singleton] at he; subst he; exact ⟨hgw.1, hgnw⟩)
    (fun e he r hr ↦ by
      simp only [List.mem_singleton] at he; subst he
      exact (Hints.apart_of_notIn (c.fixedRegs_pos r hr) (by decide) (hon.fixed_noWrap hr)
        (H.got r (List.mem_append_left _ hr) "malloc" hmS)).symm)
    (fun j j' e e' hj _ he he' ↦ by
      rcases j with _ | j <;> rcases j' with _ | j' <;> simp at he he' hj)
  have hm : Match (c.env m [(gotAddr "malloc", 8)] [5] ret1) s5309 m := hon.handler_match
    (fun l hl ↦ by simp only [List.mem_singleton] at hl; subst hl; exact E1.env_base5)
    (by simp) (by simp)
    (fun w hw i hi ↦ by
      simp only [List.mem_singleton] at hw; subst hw
      show m.dmem.get? ((c.env m [(gotAddr "malloc", 8)] [5] ret1).base 5 + BitVec.ofNat 64 (0 + i)) =
        some (Sym.byteOf (Kraken.Labels.label! "malloc").toBitVec i)
      rw [E1.env_base5, Nat.zero_add]
      dsimp only
      rw [Hints.get?_of_wordAt hgw hi, Hints.byteOf_eq'])
    (by simp)
  refine walk_then hpl w5309 hwf ⟨rfl, trivial⟩ rfl hm ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  obtain ⟨hsl1, hce1⟩ := hon.spillLeaf_of_match hwf hm1 hrsp1 hw1 (by decide)
    (fun q hq ↦ by simp only [List.mem_singleton] at hq; subst hq; decide) (hm1.df.trans hon.df)
  have hrdi1' : reg st1.data .rdi = BitVec.ofNat 64 (rowBytes.getD D.j 0 * chunkRows) := by
    show st1.data.regs.get64 .rdi = _
    rw [hm1.regs .rdi _ hrdi1, hsz]
    rfl
  have hs1 : SameOutside m.dmem st1.data.dmem
      (LeafW c m [(gotAddr "malloc", 8)] [5] ret1 [(0, 0, 8)]) :=
    hm1.sameOutside_within hwf hw1
  -- `newChunkPushOk`'s call premises.
  obtain ⟨hpre, hNC⟩ := newChunkPushOk c.rt c.S c s' L m st1.data D.j n e rfl rfl hon
    hj htab hn hmod hsl1 hce1 hrdi1'
  have hN : (reg st1.data .rdi).toNat = rowBytes.getD D.j 0 * chunkRows := by
    rw [hrdi1', hsz]; decide
  refine call_leaf hpc1 (hmal s'.σ) ⟨hpre.1, by rw [hN, hsz]; decide, .of_push hon.align hce1.1 hpre.2⟩
    fun st2 hpc2 hrsp2 ⟨⟨σ1, hal⟩, hdf2⟩ ↦ ?_
  rw [hN] at hal
  have hrK2 : reg st2.data D.rK = reg m D.rK := (hal.1.1.1 D.rK hcs).trans (reg_kept hm1 hK1)
  have h12_2 : reg st2.data .r12 = reg m .r12 := (hal.1.1.1 .r12 rfl).trans (reg_kept hm1 h12_1)
  have hrsp2' : rspOf st2.data = c.R := by rw [hrsp2, hce1.1]; exact BitVec.sub_add_cancel _ _
  obtain ⟨hk2, hfr21⟩ := hon.malloc_frame hsl1 hce1 hal.1
  have hfrA : ∀ p, InRange c.R walkFrame p → st2.data.dmem.get? p = m.dmem.get? p := fun p hp ↦
    (hfr21 p hp).trans (hs1 p (not_leafW_ret hnw hp))
  -- A machine of `st2`'s memory, RSP `R`: a walk's environment from it.
  have mk : ∀ (x : MachineData) (rt : BitVec 64), x.dmem = st2.data.dmem → rspOf x = c.R →
      (c.env x [] [] rt).WFRo ∧ Match (c.env x [] [] rt) sNone x := fun x rt hd hrx ↦ by
    have hF : FrameAt c s' L x :=
      FrameAt.of_kept hon hj hrx (by rw [hd]; exact hon.held.fixed_kept hk2) fun p hp _ ↦ by rw [hd]; exact hfrA p hp
    exact ⟨hon.env_wf_mapped hF.mapped (by simp) (by simp) (by simp),
      hF.handler_match (by simp) (by simp) (by simp) (by simp) (by simp)⟩
  -- The table's words at `st2`, as at `m`.
  have wk2 : ∀ {q N v : Nat}, q + 8 + N ≤ frameBytes → 0 < N →
      WordAt m.dmem (c.slot q) N v → WordAt st2.data.dmem (c.slot q) N v := fun hle hN hw ↦
    wordAt_keep hw fun p hp ↦ hfrA p (slot_above hnw hle hN hp)
  have hvO := hn.1
  rw [tab_slot] at hvO
  have hcapW := wk2 (q := D.t) (by omega) (by decide) hvO.1
  have hcapW' : WordAt st2.data.dmem (tableAddr c D.j) 8 T.outer.cap.toNat := by
    rw [tab_slot]; exact hcapW
  have hlenW := wk2 (q := D.t + 16) (N := 8) (by omega) (by decide)
    (by rw [c.slot_shift]; exact hvO.2.2.1)
  have hptrW : WordAt st2.data.dmem (tableAddr c D.j + 8#64) 8 T.outer.ptr.toNat := by
    have h1 := wk2 (q := D.t + 8) (N := 8) (by omega) (by decide)
      (by rw [c.slot_shift]; exact hvO.2.1)
    rwa [c.slot_shift, ← tab_slot] at h1
  have e1608 : tableAddr c D.j + 24#64 = c.slot (D.t + 24) := by
    rw [tab_slot]; exact (c.slot_shift D.t 24).symm
  have hcntW : WordAt st2.data.dmem (tableAddr c D.j + 24#64) 8 n := by
    rw [e1608]
    exact wk2 (q := D.t + 24) (by omega) (by decide) (by rw [← e1608]; exact hn.2.1)
  have hcap64 : T.outer.cap.toNat < 2 ^ 64 := T.outer.cap.isLt
  have hlen64 : len < 2 ^ 64 := by have := E1.wordAt_lt hlenW; simpa using this
  -- `D.iR`: `malloc`'s result.
  set ret2 := (Host.addrOf (k + D.iH)).toBitVec
  obtain ⟨hwf2, hm2⟩ := mk st2.data ret2 rfl hrsp2'
  have hl1608 : (c.env st2.data [] [] ret2).load 0 (D.t + 16 + 8) 8 = BitVec.ofNat 64 len :=
    slot_load (o := D.t + 16) hlenW
  have hl1592 : (c.env st2.data [] [] ret2).load 0 (D.t + 8) 8 =
      BitVec.ofNat 64 T.outer.cap.toNat :=
    slot_load (o := D.t) hcapW
  have hfull := full_eval' hl1608 hl1592 hlen64 hcap64
  have hfrB : ∀ {x : MachineData}, x.dmem = st2.data.dmem → FrameKept c D.j m x :=
    fun hd p hp _ ↦ by
    rw [hd]; exact hfrA p hp
  refine walk_then hpl w5314 hwf2 ⟨trivial, trivial, rfl, trivial⟩ hpc2 hm2
    ⟨fun sN ⟨hmN, hcN, hpcN⟩ ↦ ?_, fun sB ⟨hmB, hcB, hpcB⟩ ↦ ?_, fun sA ⟨hmA, hcA, hpcA⟩ ↦ ?_,
      trivial⟩
  · -- Null: `handle_error`, a stop.
    obtain ⟨hwfN, hmN'⟩ := mk sN.data (Host.addrOf (k + 8309)).toBitVec
      (hmN.dmem_eq_ro hwf2 hmem0) (rsp_R hmN hrsp0)
    refine walk_then hpl Set.wNull hwfN ⟨rfl, trivial⟩ hpcN hmN' ⟨fun st ⟨hm', _, hpc⟩ ↦ ?_, trivial⟩
    obtain ⟨_, hv, hne⟩ := Set.null_rdi
    exact .done _ (.inr (.of_raw hpc.1 (fun h0 ↦ hne ((hm'.regs .rdi _ hv).symm.trans h0))
      (ProverAsm.Runtime.cause_of_null hal.2.1 (E3.Set.null_eval_true hcN.1))))
  · -- The chunks' `Vec` has room: the header.
    have hrax : reg st2.data .rax ≠ 0 := null_eval' hcB.2.1
    have hne : len ≠ T.outer.cap.toNat := by
      have h1 := hfull.symm.trans hcB.1
      simpa using h1
    have hdB : sB.data.dmem = st2.data.dmem := hmB.dmem_eq_ro hwf2 hmemB
    have hcapB : len < T.outer.cap.toNat := lt_of_le_of_ne hvO.2.2.2 hne
    have hc0 : T.outer.cap ≠ 0 := fun h0 ↦ by rw [h0] at hcapB; simp at hcapB
    have hOb : (T.outer.ptr, 24 * T.outer.cap.toNat) ∈ s'.blocks := by
      have hjl : D.j < s'.rh.length := by rw [H.rows.1]; exact hj
      have hT3 : T = s'.rh[D.j] := by simp [hT, tableHdr, List.getD_eq_getElem?_getD, hjl]
      exact LS.mem_blocks.2.2.2.1 (mem_rowSetBlocks H.rows.1 hj
        (by rw [← hT3]; exact List.mem_append_left _ (by
          rw [VecHdr.block, ite_eq_right_of_eq_false _ _ (eq_false hc0)]
          exact List.mem_singleton_self _)))
    have hliveO := H.live _ hOb
    obtain ⟨-, -, hCm, -, hCap, -⟩ := hon.malloc_ret hsl1 hce1 hal hrax (by rw [hsz]; decide)
    have hfixO : ∀ r ∈ c.fixedRegs, Apart T.outer.ptr (24 * T.outer.cap.toNat) r.1 r.2 := by
      intro r hr
      have hp := H.disj.2
      unfold LS.regions at hp
      exact ((List.pairwise_append.mp hp).2.2 r hr _ hOb).symm
    rw [state_eta hpcB]
    exact hdrFinish hNW' hRW hj hsz hpl h0 hb htab he3 hepc hefp hn hmod hsl1 hce1 hrdi1' hal hrax
      hrsp2' hdf2 (M5 := st2.data)
      (.inl rfl) hdB (by rw [hdB]; exact hCm) (by rw [hdB]; exact H.fixed_kept hk2)
      (hfrB hdB) (by rw [hdB]; exact hcntW) (rsp_R hmB hrspB) (hmB.df.trans hdf2) (o' := T.outer)
      (by rw [hdB]; exact ⟨hcapW', hptrW⟩) hcapB
      ⟨fun i hi ↦ by rw [hdB]; exact hk2 _ (H.notOwned _ ⟨_, List.mem_append_right _ hOb, Hints.inRange_off0 hi⟩) (hliveO.2.1 i hi), hliveO.2.2, hfixO,
        (hCap _ (List.mem_append_right _ hOb)).symm⟩
      ((hmB.regs .rbx _ hbxB).trans hl1608) (hmB.regs .r15 _ h15B)
      ((reg_kept hmB hKB).trans hrK2) ((reg_kept hmB h12B).trans h12_2) hL hC hcsE hbrE
  · -- The chunks' `Vec` full: `grow_one`.
    have hrax : reg st2.data .rax ≠ 0 := null_eval' hcA.2.1
    have heq : T.outer.cap.toNat = len := by
      have h1 := hfull.symm.trans hcA.1
      have h2 : len = T.outer.cap.toNat := by simpa using h1
      exact h2.symm
    obtain ⟨hsl3, hce3⟩ := hon.spillLeaf_of_match hwf2 hmA hrspA hwA (by decide)
      (fun q hq ↦ by simp only [List.mem_singleton] at hq; subst hq; decide) (hmA.df.trans hdf2)
    have hb0 : (c.env st2.data [] [] ret2).regions[0]? = some (c.R - 8#64, frameBytes) := rfl
    have hrdi3 : reg sA.data .rdi = tableAddr c D.j := by
      rw [tab_slot]
      exact (hmA.regs .rdi _ hrdiA).trans ((eval_ptr hb0 (D.t + 8)).trans (slot_eq c D.t))
    have hs3 : SameOutside st2.data.dmem sA.data.dmem (LeafW c st2.data [] [] ret2 [(0, 0, 8)]) :=
      hmA.sameOutside_within hwf2 hwA
    have hgpre := (hNC σ1 st2.data hal hrax hrsp2' hdf2).1 sA.data hsl3 hce3 hrdi3 heq
    refine call_leafS hpcA (hgo σ1 T.outer) ⟨hgpre, hn.outer_fits heq⟩ (fun st4 hpc4 hrsp4 hpost ↦ ?_)
      fun st h ↦ .done _ (.inr h)
    have hrsp4' : rspOf st4.data = c.R := by rw [hrsp4, hce3.1]; exact BitVec.sub_add_cancel _ _
    obtain ⟨hfr43, hfx4, hCm4, o', hraw, hcap', hOm, hOnw, hOfix, hOC⟩ :=
      hon.grow_ret hsl1 hal hrax (by rw [hsz]; decide) hsl3 hce3 hrdi3 hpost
    have hpost' := hpost
    obtain ⟨_, _, hrt2, -, -, -, -, -, -, -, -, -, -, -, hdf4⟩ := hpost'
    have hsv : ∀ r : Reg64, calleeSaved r = true → reg st4.data r = reg sA.data r :=
      fun r hr ↦ hrt2.1.1 r hr
    -- The frame above `R`: `grow_one` wrote only the table's first 16 bytes there.
    have hfr4 : ∀ p, InRange c.R walkFrame p → ¬ InRange (tableAddr c D.j) 16 p →
        st4.data.dmem.get? p = m.dmem.get? p := fun p hp ht ↦
      (hfr43 p hp ht).trans ((hs3 p (not_leafW_ret hnw hp)).trans (hfrA p hp))
    have hcnt4 : WordAt st4.data.dmem (tableAddr c D.j + 24#64) 8 n := by
      rw [e1608]
      refine wordAt_keep (by rw [← e1608]; exact hn.2.1) fun p hp ↦
        hfr4 p (slot_above hnw (o := D.t + 24) (by omega) (by decide) hp) fun ht ↦ ?_
      rw [tab_slot] at ht
      have h1 := slot_range hnw (o := D.t + 24) (n := 8) (by omega) (by decide) hp
      have h2 := slot_range hnw (o := D.t) (n := 16) (by omega) (by decide) ht
      omega
    rw [state_eta hpc4]
    exact hdrFinish hNW' hRW hj hsz hpl h0 hb htab he3 hepc hefp hn hmod hsl1 hce1 hrdi1' hal hrax
      hrsp2' hdf2 (M5 := st4.data)
      (.inr ⟨sA.data, hsl3, hce3, hrdi3, heq, hpost, hrsp4'⟩) rfl hCm4 hfx4
      (fun p hp ht ↦ hfr4 p hp fun h ↦ ht (inRange_mono (by decide) h))
      hcnt4 hrsp4' hdf4 hraw
      (by
        rw [hcap']
        show len < max (2 * T.outer.cap.toNat) 4
        rw [heq]; exact lt_max_iff.mpr (by omega)) ⟨hOm, hOnw, hOfix, hOC⟩
      ((hsv .rbx rfl).trans ((hmA.regs .rbx _ hbxA).trans hl1608))
      ((hsv .r15 rfl).trans (hmA.regs .r15 _ h15A))
      ((hsv D.rK hcs).trans ((reg_kept hmA hKA).trans hrK2))
      ((hsv .r12 rfl).trans ((reg_kept hmA h12A).trans h12_2)) hL hC hcsE hbrE

/-- **`Deref`'s push into a new chunk** (`5309`): `newChunkG` of `derefPush`. -/
theorem newChunkOk {K : MemWalkKit} {rt : Runtime} {S : Nat} (hmal : MallocSpec rt S)
    (hgo : GrowOneAbortFor drowVecGrowOneSym 24 8 rt S) : NewChunkOk K rt S := by
  intro k hpl c s0 L m0 s s' a2 a3 m n o1 o2 o3 mode _ hrt hS h0 hb hrows hmod hins u0 u1 u2 ub hC
    hcsE hbrE
  subst hrt hS
  have hfpW : WordAt m.dmem (c.slot 92) 4 s0.r.fp := hb.same.1 ▸ hb.run.on.held.fp
  obtain ⟨-, hepc, hefp⟩ := emit_deref (c := c) (s0 := s0) hins (E1.wordAt_lt hb.run.iter.1)
    (E1.wordAt_lt hfpW)
  obtain ⟨htab, he3⟩ := emit_deref3 (c := c) (s0 := s0) hins
  refine (newChunkG newChunkWalks_deref rowWalks_deref (by decide) rfl rfl hmal hgo hpl h0 hb.pushRun
    (by show RowsAt _ (tableAddr c 3) _ _; rw [tableAddr_three]; exact hrows) hmod htab he3 hepc
    hefp derefPush_low hC hcsE (by rw [hepc]; exact hbrE)).mono fun st ↦ Or.imp_left fun h ↦ ?_
  have H := h.post rfl
  rwa [hb.mem] at H

end

#guard_axioms newChunkOk

end ProverX64V3Clmul.Execute.WalkMem.E4.Deref.Tail
