module

public import ProverAsm.Heavy
public import ProverAsm.Layout.X64.Build.Jobs.PadTail.Exec
public import Elf.X64.Sym.Div
public import ProverX64V3Clmul.Pool.FillEq.Head
public import ProverAsm.Runtime.RegsIn
public import ProverAsm.Layout.Jobs.WordsEff
public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Runtime.ClaimIn
public import ProverX64V3Clmul.Pool.GPowers.Fill
public import Elf.X64.Sym.Cfg.Acc
public import Elf.X64.Sym.WalkIn
public import ProverX64V3Clmul.Runtime.Common
public import ProverAsm.Layout.X64.Build.Jobs.PadTail.Head
public import ProverAsm.Layout.X64.Build.Jobs.WordsEff
public import ProverAsm.Layout.X64.Build.Jobs.Calls
public import ProverX64V3Clmul.Runtime.Common
public import ProverAsm.Runtime.X64.CallRule

/-!
# The pad tail's trampoline is a confined walk (x86-64)

`trampoline_run`: the trampoline placed at `k`, run on a claim `[start, stop)` of the pad tail's job from a state
with the job's invariant `PadTailInv`, `S ≥ S' + 48` bytes of stack below RSP (its five pushes, the call's return
address and `memset`'s `S'`) and the job's bytes apart from them, zeroes the claim's chunks (`wordsEff`) and returns,
with the callee-saved registers kept and the direction flag clear, memory the claim's effect but for the scratch
stack. Each step reads and writes only the bytes of `Within`; the call of `memset` is one step (`memset_in`).

The run: the prologue (`prologue_spec`), then a task (`task_spec`: the head, `head_spec`; the call of `memset`
through R12; the loop's end) for each `t` from `start` to `stop` (`loop_spec`), then the
epilogue (`epilogue_spec`). Memory in the loop is the prologue's with the tasks `[start, t)` written (`cur`), outside
the stack below the frame (`Below`), which the calls of `memset` use; the words the head reads, the saved registers
and the return address lie outside the column and the stack below the frame, so they keep their values.

`padTail_run`: so the trampoline is a confined walk (`ClaimRunIn`) of the job: it reads what `PadTailInv` states
(`padTailReads`) and `memset`'s GOT slot, and writes the claim's chunks. It never stops.
-/

namespace ProverAsm.Layout.X64.Build.Jobs.PadTail

open NativeRustcX64 NativeRustcX64.Sym ProverX64V3Clmul.Pool ProverX64V3Clmul.Witness.SplitStackClosure3Closure0
open ProverX64V3Clmul.Pool.GPowers (keepsAll noneS ofNat_wordOf Saves reg_of_keepsAll symByteOf_eq
  wordAt_of_bytesAt ult_ofNat mapped24)
open ProverX64V3Clmul.Calib (stackBelow_toNat frame_noWrap frameEnv frame_rsp load_ret)
open ProverAsm.Runtime (WordAt scratch scratchRet Claim ClaimRunIn CallGot RunStepIn EnvIn exec_atIn roIn rwIn GotApart)
open ProverAsm.Contract.Layout (wordsTask wordsEff PadTailInv PadTailJ padTailJob padTailReads InWordsOf colOff
  wordsByte get?_wordsLoop_of get?_wordsLoop_not get?_wordsEff_not InWordsOf.inRange getD_mem wordsW)
open ProverAsm.Model.Witness.Columns (fillChunk)
open ProverAsm.Statement.Commit.X64 (InRegions RegionsApart)
open scoped Classical

@[expose] public section

/-- The pad tail's values: every word `0`. -/
abbrev zero : Nat → Nat → BitVec 64 := fun _ _ ↦ 0

/-- The tasks `[start, t)` of the pad tail's fill of the `n` words at `base`, in order, from `d1`. -/
def cur (base : BitVec 64) (n start t : Nat) (d1 : DataMem) : DataMem :=
  (List.range' start (t - start)).foldl (fun d i ↦ wordsTask [base] fillChunk n zero i d) d1

/-- The stack below the trampoline's frame: the `S - 40` bytes below the pushes. -/
def Below (m : MachineData) (S : Nat) (q : BitVec 64) : Prop := InRange (rspOf m - BitVec.ofNat 64 S) (S - 40) q

/-- `memset`'s address, which the prologue loads from its GOT slot into R12. -/
def memsetBV [Kraken.Labels] : BitVec 64 := (Kraken.label! "memset").toBitVec

/-- The task loop's head at task `t` of a claim from `start`, in a run from `m` with `e` the environment's word, `d1`
the memory after the prologue: memory `cur` outside the stack below the frame. -/
structure LoopAt [Kraken.Labels] (S : Nat) (m : MachineData) (e base : BitVec 64) (n start : Nat) (d1 : DataMem)
    (t : Nat) (m' : MachineData) : Prop where
  r14 : reg m' .r14 = BitVec.ofNat 64 t
  rbx : reg m' .rbx = reg m .rdx
  r15 : reg m' .r15 = e
  r12 : reg m' .r12 = memsetBV
  rsp : rspOf m' = stackBelow m 40
  rbp : reg m' .rbp = reg m .rbp
  r13 : reg m' .r13 = reg m .r13
  df : m'.df = false
  kept : Kept d1 m'.dmem
  mem : ∀ q, ¬ Below m S q → m'.dmem.get? q = (cur base n start t d1).get? q

/-- What a run of the trampoline from `m` knows throughout: the stack, the job's bytes apart from it, the job's
invariant at the entry, and `d1`, the memory after the prologue, `m`'s but for the pushes. -/
structure Ctx [Kraken.Labels] (S S' : Nat) (m : MachineData) (data e v base : BitVec 64) (n : Nat) (d1 : DataMem) :
    Prop where
  hS : S' + 48 ≤ S
  st : StackOk m S
  hJ : ∀ p, scratchRet m S p → ¬ PadTailJ data e v base n p
  inv : PadTailInv data e v base n m.dmem
  so1 : SameOutside m.dmem d1 (InRange (stackBelow m 40) 40)
  k1 : Kept m.dmem d1
  /-- The claim's entry keeps the calling rule: `memset` is called 48 bytes below it. -/
  al : (rspOf m).toNat % 16 = 8

/-- **The bytes of the walk on the tasks `[start, stop)` are within `Rd` and `Wr`**: the claim's stack, what the job's
invariant states, `memset`'s GOT slot, the tasks' words. -/
structure Within [Kraken.Labels] (Rd Wr : BitVec 64 → Prop) (S : Nat) (m : MachineData) (data e v base : BitVec 64)
    (n start stop : Nat) :
    Prop where
  stack : ∀ q, scratchRet m S q → Rd q ∧ Wr q
  reads : ∀ q, InRegions (padTailReads data e v) q → Rd q
  got : ∀ i < 8, Rd (gotAddr "memset" + BitVec.ofNat 64 i)
  words : ∀ q, 8 * (start * fillChunk) ≤ (q - base).toNat → (q - base).toNat < 8 * min (stop * fillChunk) n → Rd q ∧
      Wr q

/-- The prologue's effect: `stop` in RBX, `start` in R14, `e` in R15, `memset`'s address in R12, RSP 40 below,
RBP, R13 and the direction flag kept, memory the same but for the pushes, which `Saves` gives. -/
def ProOut [Kraken.Labels] (e : BitVec 64) (m m' : MachineData) : Prop :=
  reg m' .rbx = reg m .rdx ∧ reg m' .r14 = reg m .rsi ∧ reg m' .r15 = e ∧ reg m' .r12 = memsetBV ∧
    rspOf m' = stackBelow m 40 ∧ reg m' .rbp = reg m .rbp ∧ reg m' .r13 = reg m .r13 ∧
    SameOutside m.dmem m'.dmem (InRange (stackBelow m 40) 40) ∧ Kept m.dmem m'.dmem ∧ Saves m m'.dmem ∧ m'.df = m.df

end

public section

/-! ## Addresses -/

theorem stackBelow_eq (m : MachineData) (a : Nat) : stackBelow m a = rspOf m - BitVec.ofNat 64 a := rfl

/-- Bytes from `a` below RSP, `b ≤ a + 8` of them, are the call's stack. -/
theorem scratchRet_of {m : MachineData} {S a b : Nat} (hst : StackOk m S) (ha : a ≤ S) (hb : b ≤ a + 8)
    {q : BitVec 64} (h : InRange (rspOf m - BitVec.ofNat 64 a) b q) : scratchRet m S q := by
  have := hst.1
  have := hst.2.1
  have hx := (rspOf m).isLt
  unfold scratchRet InRange at *
  bv_omega

/-- Bytes from `a` below RSP, `b ≤ a` of them, are the scratch stack. -/
theorem scratch_of {m : MachineData} {S a b : Nat} (hst : StackOk m S) (ha : a ≤ S) (hb : b ≤ a)
    {q : BitVec 64} (h : InRange (rspOf m - BitVec.ofNat 64 a) b q) : scratch m S q := by
  have := hst.1
  have := hst.2.1
  unfold scratch InRange at *
  bv_omega

theorem inRange_add_self {a : BitVec 64} {n i : Nat} (hn : n ≤ 2 ^ 64) (hi : i < n) :
    InRange a n (a + BitVec.ofNat 64 i) := by
  rw [InRange, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  omega

/-- **Bytes out of a region are apart from its part**: the `n` bytes from `a`, none of which lies in the `N` bytes
from `X`, are apart from the `M` bytes from `Y` within them. -/
theorem apart_of_out {X a Y : BitVec 64} {N n M : Nat} (hX : X.toNat + N ≤ 2 ^ 64) (ha : a.toNat + n ≤ 2 ^ 64)
    (hn : 0 < n) (hM : 0 < M) (hY1 : X.toNat ≤ Y.toNat) (hY2 : Y.toNat + M ≤ X.toNat + N)
    (h : ∀ i < n, ¬ InRange X N (a + BitVec.ofNat 64 i)) : Apart a n Y M := by
  unfold Apart
  by_contra hc
  by_cases hYa : Y.toNat ≤ a.toNat
  · exact h 0 (by omega) ((inRange_iff hX).mpr (by rw [toNat_add_ofNat _ _ (by omega)]; omega))
  · exact h (Y.toNat - a.toNat) (by omega)
      ((inRange_iff hX).mpr (by rw [toNat_add_ofNat _ _ (by omega)]; omega))

/-- A part of bytes apart from others is apart from them. -/
theorem apart_sub {a b : BitVec 64} {n m o n' : Nat} (h : Apart a n b m) (hnw : a.toNat + n ≤ 2 ^ 64)
    (hle : o + n' ≤ n) (hn' : 0 < n') : Apart (a + BitVec.ofNat 64 o) n' b m := by
  unfold Apart at h ⊢
  rw [toNat_add_ofNat _ _ (by omega)]
  omega

theorem mapped_sub {d : DataMem} {p : BitVec 64} {N a n : Nat} (h : Mapped d p N) (hn : a + n ≤ N) :
    Mapped d (p + BitVec.ofNat 64 a) n := fun i hi ↦ by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact h (a + i) (by omega)

theorem shl3_apply (x : Nat) :
    BinOp.apply .shl .W64 (BitVec.ofNat 64 x) (BitVec.ofNat 64 3) = BitVec.ofNat 64 (8 * x) := by
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [show shiftCount .W64 (BitVec.ofNat 64 3) = 3 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Width.bits]
  omega

/-- **`memset`'s range is the chunk's words**: the bytes from `8 w t` past `base`, `8 min (n - w t) w` of them, are
the words `[t w, min ((t + 1) w) n)` of the column. -/
theorem chunk_inRange {base q : BitVec 64} {w n t : Nat} (hb : base.toNat + 8 * n ≤ 2 ^ 64) (ht : w * t < n) :
    InRange (base + BitVec.ofNat 64 (8 * (w * t))) (8 * min (n - w * t) w) q ↔
      8 * (t * w) ≤ (q - base).toNat ∧ (q - base).toNat < 8 * min ((t + 1) * w) n := by
  have hmin : min ((t + 1) * w) n = w * t + min (n - w * t) w := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm t w]
    omega
  rw [hmin, Nat.mul_comm t w]
  have hL : min (n - w * t) w ≤ n - w * t := Nat.min_le_left _ _
  generalize w * t = X at *
  generalize min (n - X) w = L at *
  have e : (q - (base + BitVec.ofNat 64 (8 * X))).toNat = ((q - base).toNat + (2 ^ 64 - 8 * X)) % 2 ^ 64 := by
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := q.isLt
    have := base.isLt
    omega
  unfold InRange
  rw [e]
  have := (q - base).isLt
  omega

theorem cur_succ {base : BitVec 64} {n start t : Nat} {d1 : DataMem} (h : start ≤ t) :
    cur base n start (t + 1) d1 = wordsTask [base] fillChunk n zero t (cur base n start t d1) := by
  unfold cur
  rw [show t + 1 - start = (t - start) + 1 by omega, List.range'_concat, List.foldl_append, List.foldl_cons,
    List.foldl_nil, show start + 1 * (t - start) = t by omega]

theorem wordsTask_eq (base : BitVec 64) (n t : Nat) (d : DataMem) :
    wordsTask [base] fillChunk n zero t d =
      (List.range' t 1).foldl (fun d i ↦ wordsTask [base] fillChunk n zero i d) d := by
  rw [List.range'_succ, List.range'_zero, List.foldl_cons, List.foldl_nil]

theorem colOff_zero (base q : BitVec 64) : colOff [base] 0 q = (q - base).toNat := rfl

theorem inWordsOf_zero {base q : BitVec 64} {lo hi k : Nat} (h : InWordsOf [base] lo hi k q) :
    k = 0 ∧ 8 * lo ≤ (q - base).toNat ∧ (q - base).toNat < 8 * hi := by
  obtain ⟨hk, h1, h2⟩ := h
  have : k = 0 := by simpa using hk
  subst this
  exact ⟨rfl, h1, h2⟩

namespace Ctx

variable [Kraken.Labels] {S S' n : Nat} {m : MachineData} {data e v base : BitVec 64} {d1 : DataMem}
  (C : Ctx S S' m data e v base n d1)

include C

theorem cols : base.toNat + 8 * n ≤ 2 ^ 64 := (C.inv.2.2.2.1 base (List.mem_singleton_self _)).2

theorem n61 : n ≤ 2 ^ 61 := by have := C.cols; omega

theorem rsp : S ≤ (rspOf m).toNat ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 := ⟨C.st.1, C.st.2.1⟩

omit [Kraken.Labels] C in
/-- The bytes the trampoline reads are job bytes. -/
theorem readsJ {q : BitVec 64} (h : InRegions (padTailReads data e v) q) : PadTailJ data e v base n q := by
  obtain ⟨r, hr, hq⟩ := h
  exact ⟨r, List.mem_cons_of_mem _ hr, hq⟩

omit [Kraken.Labels] C in
/-- The column's bytes are job bytes. -/
theorem colJ {q : BitVec 64} (h : InRange base (8 * n) q) : PadTailJ data e v base n q :=
  ⟨(base, 8 * n), List.mem_cons_self, h⟩

theorem below_scratchRet {q : BitVec 64} (h : Below m S q) : scratchRet m S q :=
  scratchRet_of C.st le_rfl (by omega) h

theorem below_scratch {q : BitVec 64} (h : Below m S q) : scratch m S q :=
  scratch_of C.st le_rfl (by omega) h

theorem frame_scratch {q : BitVec 64} (h : InRange (stackBelow m 40) 40 q) : scratch m S q :=
  scratch_of C.st (by have := C.hS; omega) le_rfl h

/-- What the trampoline reads is out of the column. -/
theorem reads_col {q : BitVec 64} (h : InRegions (padTailReads data e v) q) : ¬ InRange base (8 * n) q :=
  fun hc ↦ C.inv.2.2.2.2.2.1 q ⟨(base, 8 * n), List.mem_singleton_self _, hc⟩ h

/-- `cur` keeps the bytes out of the column. -/
theorem cur_out {start t : Nat} {q : BitVec 64} (h : ¬ InRange base (8 * n) q) (d : DataMem) :
    (cur base n start t d).get? q = d.get? q := by
  refine get?_wordsLoop_not (fun c hc ↦ ?_) start (t - start) d fun k hk ↦ h ?_
  · rw [List.mem_singleton.1 hc]; exact C.inv.2.2.2.1 base (List.mem_singleton_self _) |>.2
  · have := hk.inRange (Nat.min_le_right _ _)
    rwa [show ([base] : List (BitVec 64)).getD k 0 = base from by
      obtain ⟨rfl, -⟩ := inWordsOf_zero hk; rfl] at this

/-- **A byte the trampoline reads, in the loop**, is the entry's. -/
theorem read_eq {start t : Nat} {m' : MachineData} (hL : LoopAt S m e base n start d1 t m') {q : BitVec 64}
    (h : InRegions (padTailReads data e v) q) : m'.dmem.get? q = m.dmem.get? q := by
  have hJ := Ctx.readsJ (base := base) (n := n) h
  rw [hL.mem q fun hb ↦ C.hJ q (C.below_scratchRet hb) hJ, C.cur_out (C.reads_col h),
    C.so1 q fun hf ↦ C.hJ q (scratchRet_of C.st (by have := C.hS; omega) (by omega) hf) hJ]

theorem word_eq {start t : Nat} {m' : MachineData} (hL : LoopAt S m e base n start d1 t m') {a : BitVec 64}
    {N x : Nat} (ha : ∀ i < N, InRegions (padTailReads data e v) (a + BitVec.ofNat 64 i))
    (h : WordAt m.dmem a N x) : WordAt m'.dmem a N x :=
  h.of_agree fun i hi ↦ C.read_eq hL (ha i hi)

theorem reads_nw {r : BitVec 64 × Nat} (hr : r ∈ padTailReads data e v) : NoWrap r.1 r.2 :=
  C.inv.2.2.2.2.2.2 r hr

/-- A byte of a read region. -/
theorem inReads {a : BitVec 64} {N o i : Nat} (hr : (a, N) ∈ padTailReads data e v) (hi : o + i < N) :
    InRegions (padTailReads data e v) (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
  refine ⟨(a, N), hr, ?_⟩
  have := C.reads_nw hr
  unfold NoWrap at this
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_add_self (by omega) hi

end Ctx

variable [h : Host] {k : Nat} {rt : ProverAsm.Runtime.Runtime} {Rd Wr : BitVec 64 → Prop}

/-! ## The prologue -/

/-- **The prologue**: from the entry, `start < stop`: the five pushes, then `stop`, `start`, `e` and `memset`'s
address in RBX, R14, R15 and R12, at the task loop's head (`L2`). -/
theorem prologue_spec (hp : Placed code k) {m : MachineData} {data e : BitVec 64} (hst : StackOk m 40)
    (hdata : reg m .rdi = data) (he : WordAt m.dmem data 8 e.toNat) (hnw : NoWrap data 8)
    (hgot : WordAt m.dmem (gotAddr "memset") 8 memsetBV.toNat) (hgnw : NoWrap (gotAddr "memset") 8)
    (h12 : Apart (stackBelow m 40) 48 data 8) (h13 : Apart (stackBelow m 40) 48 (gotAddr "memset") 8)
    (hRf : ∀ i < 48, Rd (stackBelow m 40 + BitVec.ofNat 64 i) ∧ Wr (stackBelow m 40 + BitVec.ofNat 64 i))
    (hRd : ∀ i < 8, Rd (data + BitVec.ofNat 64 i)) (hRg : ∀ i < 8, Rd (gotAddr "memset" + BitVec.ofNat 64 i))
    (hlt : (reg m .rsi).toNat < (reg m .rdx).toNat) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st ↦ st.pc = Host.addrOf (k + b4Offset) ∧ ProOut e m st.data)
      ⟨m, Host.addrOf (k + b0Offset)⟩ := by
  let env : Env := { frameEnv m m 40 [(data, 8), (gotAddr "memset", 8)] with roRegions := [1, 2] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hst.2.2, frame_noWrap hst⟩, ⟨he.1, hnw⟩, ⟨hgot.1, hgnw⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    obtain rfl : r = 0 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    cases h1
    rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
    exacts [h12, h13]
  have hin : EnvIn Rd Wr env := .of ⟨rwIn hRf, roIn (ro := [1, 2]) (by decide) hRd, roIn (ro := [1, 2]) (by decide) hRg,
      trivial⟩
  have hm0 : Match env entryS m := by
    have hb := match_ofMachine_ro (ro := [1, 2]) (m := m) (regions := [(stackBelow m 40, 48), (data, 8),
        (gotAddr "memset", 8)])
      (vars := fun _ ↦ 0) (ret := 0) (sregions := [48, 8, 8]) (known := [(.rsp, .ptr 0 40), (.rdi, .ptr 1 0)])
      (labels := []) (bounds := []) (aliases := [(.label "memset@GOTPCREL", 2, 0)]) ⟨rfl, rfl, rfl, trivial⟩
      ⟨((frame_rsp (m := m) 40 0).trans (BitVec.add_zero _)).symm, by
        show reg m .rdi = data + BitVec.ofInt 64 0
        rw [hdata]
        exact (BitVec.add_zero _).symm, trivial⟩ trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
    apply hb.withKnownBytes (r := 2) (off := 0) (n := 8) (v := .label "memset")
    intro j hj
    show m.dmem.get? (gotAddr "memset" + BitVec.ofNat 64 (0 + j)) = _
    rw [Nat.zero_add, hgot.byte hj, symByteOf_eq]
    rfl
  have hb0 := b0_in_code.trans hp.1 (List.cons_ne_nil _ _)
  have hb1 := b1_in_code.trans hp.1 (List.cons_ne_nil _ _)
  refine exec_atIn hb0 p0.run hwf hin (fun _ h ↦ by rw [p0_exit] at h; cases h) rfl hm0 fun st1 hm1 hp1 ↦ ?_
  rw [p0_exit] at hp1
  have hp1' := pc_cond_false hp1 (by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, BitVec.ult, Bool.not_eq_false']
    exact decide_eq_true hlt)
  rw [Nat.add_assoc, b0_next] at hp1'
  refine exec_atIn hb1 p1.run hwf hin (fun _ h ↦ by rw [p1_out.1] at h; cases h) hp1' hm1
    fun st2 hm2 hp2 ↦ .done _ ⟨?_, ?_⟩
  · rw [p1_out.1] at hp2
    simp only [PcOk] at hp2
    rw [hp2, hp.label label_2_at, show label_2Offset = b4Offset by decide]
  obtain ⟨-, hrbx, hr14, hr15, hr12, hrsp, hkeep, hmem⟩ := p1_out
  have hb0' : env.regions[0]? = some (stackBelow m 40, 48) := rfl
  have hsave : ∀ (j : Nat) (r : Reg64), j < 5 →
      (∀ i < 8, findWrite 0 (8 * j + i) p1.out.mem = some (.reg r, i)) →
      WordAt st2.data.dmem (stackBelow m 40 + BitVec.ofNat 64 (8 * j)) 8 (reg m r).toNat := fun j r hj hw ↦
    wordAt_of_bytesAt (hm2.bytesAt_write hb0' (by omega) hw)
  refine ⟨hm2.regs .rbx _ hrbx, hm2.regs .r14 _ hr14, ?_, hm2.regs .r12 _ hr12, ?_, ?_, ?_, ?_,
    hm2.kept_ro hwf, ?_, hm2.df⟩
  · refine (hm2.regs .r15 _ hr15).trans ?_
    simp only [Sym.eval]
    rw [load_eq_wordOf]
    exact ofNat_wordOf (by
      rw [show env.base 1 + BitVec.ofNat 64 0 = data from BitVec.add_zero _]
      exact he)
  · show reg st2.data .rsp = _
    exact (hm2.regs .rsp _ hrsp).trans (BitVec.add_zero _)
  · exact reg_of_keepsAll (fun r v h ↦ hm2.regs r v h) hkeep (by simp)
  · exact reg_of_keepsAll (fun r v h ↦ hm2.regs r v h) hkeep (by simp)
  · intro q hq
    refine hm2.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hbs, h1, h2⟩ ↦ hq ?_
    rw [hmem] at hw
    have hnw0 := frame_noWrap hst
    unfold NoWrap at hnw0
    simp only [pushes, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> cases hbs <;>
      · rw [inRange_iff (by omega)]
        simp only at h1 h2
        omega
  · refine ⟨?_, ?_, ?_, ?_⟩
    · exact hsave 1 .rbx (by decide) (by rw [hmem]; decide)
    · exact hsave 2 .r12 (by decide) (by rw [hmem]; decide)
    · exact hsave 3 .r14 (by decide) (by rw [hmem]; decide)
    · exact hsave 4 .r15 (by decide) (by rw [hmem]; decide)

/-! ## A task -/

/-- **A task**: from the task loop's head at task `t` of a claim from `start` to `stop`, the head, `memset` on the
chunk and the loop's end: the loop's head at task `t + 1`, or the epilogue if it is `stop`. -/
theorem task_spec (hp : Placed code k) {S S' : Nat} (hb : rt.budget ≤ S') {m : MachineData}
    {data e v base : BitVec 64} {n : Nat} {d1 : DataMem} (C : Ctx S S' m data e v base n d1)
    {start t stop : Nat} (hI : Within Rd Wr S m data e v base n start stop) (hst : start ≤ t) (hts : t < stop)
    (hstop : stop ≤ (n + fillChunk - 1) / fillChunk)
    (hrdx : reg m .rdx = BitVec.ofNat 64 stop) {st : MachineState} (hpc : st.pc = Host.addrOf (k + b4Offset))
    (hL : LoopAt S m e base n start d1 t st.data) :
    Eventually (RunStepIn Host.exe rt.loose Rd Wr) (fun st' ↦
      st'.pc = (if t + 1 = stop then Host.addrOf (k + b13Offset) else Host.addrOf (k + b4Offset)) ∧
        LoopAt S m e base n start d1 (t + 1) st'.data) st := by
  have hfc : fillChunk = 65536 := rfl
  have hw : (0 : Nat) < fillChunk := by decide
  have hw64 : fillChunk < 2 ^ 64 := by decide
  have hn := C.n61
  have hcols := C.cols
  obtain ⟨hr1, hr2⟩ := C.rsp
  have hS := C.hS
  have hcnt : (n + fillChunk - 1) / fillChunk < 2 ^ 64 := (Nat.div_lt_iff_lt_mul hw).2 (by omega)
  have hwt : fillChunk * t < n := by
    have h1 : t + 1 ≤ (n + fillChunk - 1) / fillChunk := by omega
    have h2 := (Nat.le_div_iff_mul_le hw).1 h1
    rw [Nat.succ_mul, Nat.mul_comm] at h2
    omega
  obtain ⟨hdw, hvw, ⟨hbw, hww, hnw, hvnw⟩, -⟩ := C.inv
  have hev : (e + 8#64, 8) ∈ padTailReads data e v := by simp [padTailReads]
  have hvr : (v, 24) ∈ padTailReads data e v := by simp [padTailReads]
  have hev' := C.reads_nw hev
  -- The head's words, in the loop.
  have w1 : WordAt st.data.dmem (e + 8#64) 8 v.toNat := C.word_eq hL (fun i hi ↦ by
    simpa using C.inReads (o := 0) hev (by omega)) hvw
  have w2 : WordAt st.data.dmem v 8 base.toNat := C.word_eq hL (fun i hi ↦ by
    simpa using C.inReads (o := 0) hvr (by omega)) hbw
  have w3 : WordAt st.data.dmem (v + 8#64) 8 fillChunk := C.word_eq hL
    (fun i hi ↦ C.inReads (o := 8) hvr (by omega)) hww
  have w4 : WordAt st.data.dmem (v + 16#64) 8 n := C.word_eq hL
    (fun i hi ↦ C.inReads (o := 16) hvr (by omega)) hnw
  have hRv : ∀ i < 24, Rd (v + BitVec.ofNat 64 i) := fun i hi ↦
      hI.reads _ (by simpa using C.inReads (o := 0) hvr (by omega))
  refine Eventually.bindR (head_spec hp hpc hL.r15 hL.r14 w1 w2 w3 w4 hev' hvnw hw hw64 hn (by omega)
      (fun i hi ↦ hI.reads _ (by simpa using C.inReads (o := 0) hev (by omega))) hRv).runIn
    fun sb ⟨hpcb, hmb, hdfb, hkb, hr8b, hrcxb, hrdib, hrsib⟩ ↦ ?_
  have hkb' : ∀ r ∈ Reg64.r15 :: headKept, reg sb.data r = reg st.data r := hkb
  have hrspb : rspOf sb.data = stackBelow m 40 := (hkb' .rsp (by simp [headKept])).trans hL.rsp
  -- The call's environment: region 0 the view, region 1 the return address's slot.
  obtain ⟨slot, hslotd⟩ : ∃ x, x = rspOf m - BitVec.ofNat 64 48 := ⟨_, rfl⟩
  have hslot : slot.toNat = (rspOf m).toNat - 48 := by
    rw [hslotd, BitVec.toNat_sub, BitVec.toNat_ofNat]
    have := (rspOf m).isLt
    omega
  have hstk : Mapped sb.data.dmem (rspOf m - BitVec.ofNat 64 S) (S + 8) := by
    rw [hmb]; exact fun i hi ↦ hL.kept _ (C.k1 _ (C.st.2.2 i hi))
  have hstk_sub : ∀ o l, o ≤ S → o + l ≤ S + 8 → Mapped sb.data.dmem (rspOf m - BitVec.ofNat 64 (S - o)) l := by
    intro o l ho hol
    have := mapped_sub hstk (a := o) (n := l) hol
    rwa [show rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 o = rspOf m - BitVec.ofNat 64 (S - o) by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
      have := (rspOf m).isLt
      omega] at this
  have hslotM : Mapped sb.data.dmem slot 8 := by
    have := hstk_sub (S - 48) 8 (by omega) (by omega)
    rwa [show S - (S - 48) = 48 by omega, ← hslotd] at this
  have hvJ : ∀ i < 24, ¬ InRange (rspOf m - BitVec.ofNat 64 S) (S + 8) (v + BitVec.ofNat 64 i) := fun i hi h ↦
    C.hJ _ h (Ctx.readsJ ⟨(v, 24), hvr, inRange_add_self (by omega) hi⟩)
  have hX : (rspOf m - BitVec.ofNat 64 S).toNat + (S + 8) ≤ 2 ^ 64 := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  have hXv : (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - S := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := (rspOf m).isLt; omega
  have hvslot : Apart v 24 slot 8 :=
    apart_of_out hX hvnw (by decide) (by decide) (by rw [hXv, hslot]; omega) (by rw [hXv, hslot]; omega) hvJ
  let env : Env := { Env.ofMachine sb.data [(v, 24), (slot, 8)] (fun _ ↦ 0)
    (Host.addrOf (k + b11Offset + b11.length)).toBitVec with roRegions := [0] }
  have hvm : Mapped sb.data.dmem v 24 := by
    rw [hmb]; exact mapped24 w2.1 w3.1 w4.1
  have hwf : env.WFRo := (Env.wf_of (env := Env.ofMachine sb.data [(v, 24), (slot, 8)] (fun _ ↦ 0)
    (Host.addrOf (k + b11Offset + b11.length)).toBitVec) ⟨⟨hvm, hvnw⟩, ⟨hslotM, by unfold NoWrap; rw [hslot]; omega⟩,
    trivial⟩
    (List.pairwise_pair.mpr hvslot)).toWFRo.withRo fun _ h ↦ absurd h List.not_mem_nil
  have hslotS : ∀ i < 8, scratchRet m S (slot + BitVec.ofNat 64 i) := fun i hi ↦
    scratchRet_of C.st (a := 48) (b := 8) (by omega) (by decide) (by
        rw [← hslotd]; exact inRange_add_self (by decide) hi)
  have hin : EnvIn Rd Wr env := .of ⟨roIn (ro := [0]) (by decide) hRv, rwIn fun i hi ↦ hI.stack _ (hslotS i hi),
      trivial⟩
  have hm : Match env callS sb.data := by
    refine match_ofMachine_ro (ro := [0]) ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, ?_, trivial⟩ trivial trivial trivial
    · show reg sb.data .r8 = v + BitVec.ofInt 64 0
      rw [hr8b]; exact (BitVec.add_zero _).symm
    · show rspOf sb.data = slot + BitVec.ofInt 64 8
      rw [hrspb, stackBelow_eq, hslotd, show BitVec.ofInt 64 8 = 8#64 by decide]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      have := (rspOf m).isLt
      omega
    · show reg sb.data .r12 = _
      rw [hkb' .r12 (by simp [headKept]), hL.r12]; rfl
  have hb11 := b11_in_code.trans hp.1 (List.cons_ne_nil _ _)
  obtain ⟨hx11, hrdi11, hrsi11, hrdx11, hrsp11, hr1211, hkeep11, hmem11⟩ := c11_out
  refine Eventually.bindR (exec_atIn (R := fun s ↦ Match env c11.out s.data ∧
      PcOk env c11.exit (Host.addrOf (k + b11Offset + b11.length)) s) hb11 c11.run hwf hin
    (fun _ _ ↦ rfl) hpcb hm fun s h1 h2 ↦ .done _ ⟨h1, h2⟩).runIn fun sc ⟨hmc, hpcc⟩ ↦ ?_
  rw [hx11] at hpcc
  -- The call's arguments.
  have hbase : (Sym.load 0 0 8).eval env = base := by
    show env.load 0 0 8 = base
    rw [load_eq_wordOf]
    have hw' : WordAt env.mem0 (env.base 0 + BitVec.ofNat 64 0) 8 base.toNat := by
      show WordAt sb.data.dmem (v + 0#64) 8 base.toNat
      rw [BitVec.add_zero, hmb]
      exact w2
    exact ofNat_wordOf hw'
  obtain ⟨len, hlend⟩ : ∃ x, x = 8 * min (n - fillChunk * t) fillChunk := ⟨_, rfl⟩
  obtain ⟨dst, hdstd⟩ : ∃ x, x = base + BitVec.ofNat 64 (8 * (fillChunk * t)) := ⟨_, rfl⟩
  have hlen0 : 0 < len := by omega
  have hdst : reg sc.data .rdi = dst := by
    rw [show reg sc.data .rdi = _ from hmc.regs .rdi _ hrdi11]
    simp only [Sym.eval, show env.regs .rdi = reg sb.data .rdi from rfl, hrdib]
    rw [show env.load 0 0 8 = base from hbase, shl3_apply, hdstd]
    simp [BinOp.apply, low_W64, ext_W64]
  have hlen : (reg sc.data .rdx).toNat = len := by
    rw [show reg sc.data .rdx = _ from hmc.regs .rdx _ hrdx11]
    simp only [Sym.eval, SBool.eval, show env.regs .rsi = reg sb.data .rsi from rfl,
      show env.regs .rcx = reg sb.data .rcx from rfl, hrsib, hrcxb]
    rw [ult_ofNat (by omega) hw64]
    have : (if decide (n - fillChunk * t < fillChunk) = true then BitVec.ofNat 64 (n - fillChunk * t)
        else BitVec.ofNat 64 fillChunk) = BitVec.ofNat 64 (min (n - fillChunk * t) fillChunk) := by
      by_cases hc : n - fillChunk * t < fillChunk
      · rw [ite_eq_left (decide_eq_true hc), Nat.min_eq_left (by omega)]
      · rw [ite_eq_right (by simpa using hc), Nat.min_eq_right (by omega)]
    rw [this, shl3_apply, BitVec.toNat_ofNat, hlend]
    exact Nat.mod_eq_of_lt (by omega)
  have hval : (reg sc.data .rsi).toNat = 0 := by
    rw [show reg sc.data .rsi = _ from hmc.regs .rsi _ hrsi11]; rfl
  have hrspc : rspOf sc.data = slot := by
    exact (hmc.regs .rsp _ hrsp11).trans (BitVec.add_zero _)
  have hr12c : reg sc.data .r12 = memsetBV := hmc.regs .r12 _ hr1211
  -- What the call's block wrote: the return address's slot.
  have hsoc : ∀ q, ¬ Below m S q → sc.data.dmem.get? q = sb.data.dmem.get? q := fun q hq ↦
    hmc.get?_mem0_ro hwf fun ⟨w, hw', b, sz, hbs, h1, h2⟩ ↦ hq (by
      rw [hmem11, List.mem_singleton] at hw'
      subst hw'
      cases hbs
      simp only at h1 h2
      unfold Below
      rw [inRange_iff (by rw [hXv]; omega), hXv]
      omega)
  have hkc : Kept sb.data.dmem sc.data.dmem := hmc.kept_ro hwf
  -- `memset`'s precondition.
  have hcolM : Mapped sc.data.dmem base (8 * n) := fun i hi ↦
    hkc _ (by rw [hmb]; exact hL.kept _ (C.k1 _ ((C.inv.2.2.2.1 base (List.mem_singleton_self _)).1 i hi)))
  have hdstM : Mapped sc.data.dmem dst len := by
    rw [hdstd]; exact mapped_sub hcolM (by omega)
  have hbJ : ∀ i < 8 * n, ¬ InRange (rspOf m - BitVec.ofNat 64 S) (S + 8) (base + BitVec.ofNat 64 i) :=
    fun i hi h ↦ C.hJ _ h (Ctx.colJ (inRange_add_self (by omega) hi))
  have hdstA : Apart dst len (rspOf sc.data) 8 := by
    rw [hrspc]
    have h0 : 0 < 8 * n := by omega
    rw [hdstd]
    exact apart_sub (apart_of_out (Y := slot) (M := 8) hX (by omega) (by omega) (by decide) (by rw [hXv, hslot]; omega)
      (by rw [hXv, hslot]; omega) hbJ) (by omega) (by omega) hlen0
  have hscM : Mapped sc.data.dmem (rspOf sc.data - BitVec.ofNat 64 S') (S' + 8) := by
    have := hstk_sub (S - 48 - S') (S' + 8) (by omega) (by omega)
    rw [hrspc, show slot - BitVec.ofNat 64 S' = rspOf m - BitVec.ofNat 64 (S - (S - 48 - S')) by
      rw [hslotd]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      have := (rspOf m).isLt
      omega]
    exact fun i hi ↦ hkc _ (this i hi)
  have hpre : MemsetPre sc.data ∧ StackOk sc.data S' ∧ ProverAsm.Runtime.CallRule sc.data := by
    refine ⟨⟨⟨Nat.zero_le _, by rw [hrspc, hslot]; omega, ?_⟩, ?_, ?_, ?_⟩,
      ⟨by rw [hrspc, hslot]; omega, by rw [hrspc, hslot]; omega, hscM⟩,
      .of (by rw [hrspc, hslot]; have := C.al; have := C.st.1; have := C.hS; omega) ((hmc.df.trans hdfb).trans hL.df)⟩
    · rw [hrspc, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero]
      exact fun i hi ↦ hkc _ (hslotM i hi)
    · rw [hdst, hlen]; exact hdstM
    · rw [hdst, hlen, hdstd]
      unfold NoWrap
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    · rw [hdst, hlen]; exact hdstA
  -- What the call accesses: its stack, and the chunk.
  have hsc_below : ∀ q, scratch sc.data S' q → Below m S q := fun q hq ↦ by
    unfold scratch at hq
    unfold Below
    rw [hrspc, hslotd] at hq
    have := (rspOf m).isLt
    unfold InRange at hq ⊢
    rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at hq
    rw [BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have hsr : ∀ q, scratchRet sc.data S' q → scratchRet m S q := fun q hq ↦ by
    refine scratchRet_of C.st (a := S' + 48) (b := S' + 8) (by omega) (by omega) ?_
    unfold scratchRet at hq
    rwa [hrspc, hslotd, show rspOf m - BitVec.ofNat 64 48 - BitVec.ofNat 64 S' = rspOf m - BitVec.ofNat 64 (S' + 48) by
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      have := (rspOf m).isLt
      omega] at hq
  have hchunk : ∀ q, InRange (reg sc.data .rdi) (reg sc.data .rdx).toNat q → Wr q := fun q hq ↦ by
    rw [hdst, hlen, hdstd, hlend] at hq
    obtain ⟨h1, h2⟩ := (chunk_inRange hcols hwt).mp hq
    have h3 := Nat.mul_le_mul_right fillChunk hst
    have h4 : (t + 1) * fillChunk ≤ stop * fillChunk := Nat.mul_le_mul_right fillChunk hts
    exact (hI.words q ((Nat.mul_le_mul_left 8 h3).trans h1) (Nat.lt_of_lt_of_le h2 (Nat.mul_le_mul_left 8
      (Nat.le_min.mpr ⟨(Nat.min_le_left _ _).trans h4, Nat.min_le_right _ _⟩)))).2
  refine Cfg.call_thenR hpcc (memset_in hb) ⟨hpre.1, hpre.2.1, hpre.2.2, fun q hq ↦ (hI.stack q (hsr q hq)).1,
    fun q hq ↦ hq.elim (hchunk q) fun hq ↦ (hI.stack q (C.below_scratchRet (hsc_below q hq))).2⟩ fun s3 hpc3 hrsp3
        ⟨⟨⟨d, hpost, hsc⟩, hkept3⟩, hdf3⟩ ↦ ?_
  obtain ⟨-, hbytes, hso, hsaved⟩ := hpost
  rw [hdst, hlen] at hbytes hso
  rw [hval] at hbytes
  have hsv : ∀ r, calleeSaved r = true → reg s3.data r = reg sc.data r := hsaved.1
  -- The loop's end: `L9`, then the next task or the epilogue.
  have hpc3' : s3.pc = Host.addrOf (k + b12Offset) := by rw [hpc3, Nat.add_assoc, b11_next]
  obtain ⟨hx12, hm12, hk12⟩ := n12_out
  refine Eventually.bindR (block_none
    (b12_in_code.trans hp.1 (List.cons_ne_nil _ _)) n12.run (fun l h ↦ by rw [hx12] at h; cases h) hm12 hpc3').runIn
    fun s4 ⟨hr4, hd4, hdf4, hp4⟩ ↦ ?_
  rw [hx12] at hp4
  simp only [PcOk] at hp4
  rw [hp.label label_9_at, show label_9Offset = b3Offset by decide] at hp4
  obtain ⟨hx3, hr143, hk3, hm3⟩ := n3_out
  refine Eventually.bindR (block_none
    (b3_in_code.trans hp.1 (List.cons_ne_nil _ _)) n3.run (fun l h ↦ by rw [hx3] at h; cases h) hm3 hp4).runIn
    fun s5 ⟨hr5, hd5, hdf5, hp5⟩ ↦ .done _ ?_
  -- The registers along the task.
  have k4 : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15, .rsp], reg s4.data r = reg s3.data r :=
    fun r hr ↦ reg_of_keepsAll hr4 hk12 hr
  have k5 : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r15, .rsp], reg s5.data r = reg s4.data r :=
    fun r hr ↦ reg_of_keepsAll hr5 hk3 hr
  have kc : ∀ r ∈ [Reg64.rbx, .rbp, .r13, .r14, .r15], reg sc.data r = reg sb.data r :=
    fun r hr ↦ reg_of_keepsAll (fun r v h ↦ hmc.regs r v h) hkeep11 hr
  have chain : ∀ r ∈ [Reg64.rbx, .rbp, .r13, .r15], reg s5.data r = reg st.data r := by
    intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · rw [k5 .rbx (by simp), k4 .rbx (by simp), hsv .rbx rfl, kc .rbx (by simp), hkb' .rbx (by simp [headKept])]
    · rw [k5 .rbp (by simp), k4 .rbp (by simp), hsv .rbp rfl, kc .rbp (by simp), hkb' .rbp (by simp [headKept])]
    · rw [k5 .r13 (by simp), k4 .r13 (by simp), hsv .r13 rfl, kc .r13 (by simp), hkb' .r13 (by simp [headKept])]
    · rw [k5 .r15 (by simp), k4 .r15 (by simp), hsv .r15 rfl, kc .r15 (by simp), hkb' .r15 (by simp [headKept])]
  have hr14_4 : reg s4.data .r14 = BitVec.ofNat 64 t := by
    rw [k4 .r14 (by simp), hsv .r14 rfl, kc .r14 (by simp), hkb' .r14 (by simp [headKept]), hL.r14]
  have hrbx_4 : reg s4.data .rbx = BitVec.ofNat 64 stop := by
    rw [k4 .rbx (by simp), hsv .rbx rfl, kc .rbx (by simp), hkb' .rbx (by simp [headKept]), hL.rbx, hrdx]
  have hr14_5 : reg s5.data .r14 = BitVec.ofNat 64 (t + 1) := by
    rw [hr5 .r14 _ hr143]
    simp only [Sym.eval, Env.ofMachine_regs]
    rw [show s4.data.regs.get64 .r14 = reg s4.data .r14 from rfl, hr14_4]
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.ofNat_add]
  refine ⟨?_, ⟨hr14_5, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- Where the loop goes.
    have hcond : (SBool.cmp .eq .W64 (.reg .rbx) (.bin .add .W64 (.reg .r14) (.lit 1))).eval
        (Env.ofMachine s4.data []) = decide (stop = t + 1) := by
      simp only [SBool.eval, Sym.eval, Env.ofMachine_regs]
      rw [show s4.data.regs.get64 .rbx = reg s4.data .rbx from rfl,
        show s4.data.regs.get64 .r14 = reg s4.data .r14 from rfl, hrbx_4, hr14_4]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_add, eq_ofNat (by omega) (by omega)]
    rw [hx3] at hp5
    simp only [PcOk] at hp5
    rw [hcond, hp.label label_10_at, show label_10Offset = b13Offset by decide, Nat.add_assoc, b3_next] at hp5
    rw [hp5]
    by_cases hc : t + 1 = stop
    · rw [ite_eq_left (decide_eq_true hc.symm), ite_eq_left hc]
    · rw [ite_eq_right (by simpa using fun h ↦ hc h.symm), ite_eq_right hc]
  · rw [chain .rbx (by simp), hL.rbx]
  · rw [chain .r15 (by simp), hL.r15]
  · rw [k5 .r12 (by simp), k4 .r12 (by simp), hsv .r12 rfl, hr12c]
  · show reg s5.data .rsp = _
    rw [k5 .rsp (by simp), k4 .rsp (by simp)]
    show rspOf s3.data = _
    rw [hrsp3, hrspc, hslotd, stackBelow_eq]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have := (rspOf m).isLt
    omega
  · rw [chain .rbp (by simp), hL.rbp]
  · rw [chain .r13 (by simp), hL.r13]
  · rw [hdf5, hdf4, hdf3]
  · intro q hq
    rw [hd5, hd4]
    exact hkept3 _ (hkc _ (by rw [hmb]; exact hL.kept q hq))
  · intro q hq
    rw [hd5, hd4, hsc q fun h ↦ hq (hsc_below q h), cur_succ hst, wordsTask_eq]
    have hnw1 : ∀ c ∈ [base], NoWrap c (8 * n) := fun c hc ↦ by
      rw [List.mem_singleton.1 hc]; exact hcols
    by_cases hin : InRange dst len q
    · have hq' : (q - dst).toNat < len := hin
      have hb := hbytes (q - dst).toNat (by rw [List.length_replicate]; exact hq')
      rw [show dst + BitVec.ofNat 64 (q - dst).toNat = q by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega, List.getElem_replicate] at hb
      obtain ⟨h1, h2⟩ := (chunk_inRange (q := q) hcols hwt).mp (by rw [← hdstd, ← hlend]; exact hin)
      rw [hb, get?_wordsLoop_of hnw1 (List.pairwise_singleton _ _) t 1 _ (k := 0) ⟨by simp, by
        rw [colOff_zero]; exact h1, by rw [colOff_zero]; exact h2⟩]
      simp [wordsByte, zero, ProverAsm.Runtime.byteOf]
    · rw [hso q hin, hsoc q hq, hmb, hL.mem q hq, get?_wordsLoop_not hnw1 t 1 _ fun k hk ↦ hin ?_]
      obtain ⟨-, h1, h2⟩ := inWordsOf_zero hk
      have := (chunk_inRange (q := q) hcols hwt).mpr ⟨h1, h2⟩
      rwa [← hdstd, ← hlend] at this

/-! ## The loop -/

/-- **The task loop**: from task `t`'s head, the epilogue with the tasks to `stop` written. -/
theorem loop_spec (hp : Placed code k) {S S' : Nat} (hb : rt.budget ≤ S') {m : MachineData}
    {data e v base : BitVec 64} {n : Nat} {d1 : DataMem} (C : Ctx S S' m data e v base n d1)
    {start stop : Nat} (hI : Within Rd Wr S m data e v base n start stop) (hstop : stop ≤ (n + fillChunk - 1) /
    fillChunk)
    (hrdx : reg m .rdx = BitVec.ofNat 64 stop) :
    ∀ j t (st : MachineState), t + j = stop → start ≤ t → 0 < j →
      st.pc = Host.addrOf (k + b4Offset) → LoopAt S m e base n start d1 t st.data →
      Eventually (RunStepIn Host.exe rt.loose Rd Wr) (fun st' ↦ st'.pc = Host.addrOf (k + b13Offset) ∧
        LoopAt S m e base n start d1 stop st'.data) st
  | 0, _, _, _, _, hj, _, _ => absurd hj (Nat.lt_irrefl 0)
  | j + 1, t, st, htj, hst, _, hpc, hL => by
    refine Eventually.bindR (task_spec hp hb C hI hst (by omega) hstop hrdx hpc hL) fun st1 ⟨hpc1, hL1⟩ ↦ ?_
    by_cases hj : j = 0
    · subst hj
      rw [ite_eq_left (by omega)] at hpc1
      rw [show stop = t + 1 by omega]
      exact .done _ ⟨hpc1, hL1⟩
    · rw [ite_eq_right (by omega)] at hpc1
      exact loop_spec hp hb C hI hstop hrdx j (t + 1) st1 (by omega) (by omega) (by omega) hpc1 hL1

/-! ## The epilogue -/

/-- **The epilogue**: from `L10`, RSP 40 below `m0`'s, the saved registers in their words and `m0`'s return
address at its RSP, `ret` to it, RBX, R12, R14 and R15 back. -/
theorem epilogue_spec (hp : Placed code k) {m0 : MachineData} (hst : StackOk m0 40) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + b13Offset)) (hrsp : rspOf st.data = stackBelow m0 40)
    (hsv : Saves m0 st.data.dmem) (hmap : Mapped st.data.dmem (stackBelow m0 40) 48)
    (hret : ∀ j < 8, st.data.dmem.get? (rspOf m0 + BitVec.ofNat 64 j) =
      m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 j))
    (hRf : ∀ i < 48, Rd (stackBelow m0 40 + BitVec.ofNat 64 i) ∧ Wr (stackBelow m0 40 + BitVec.ofNat 64 i)) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st' ↦ st'.pc = retOf m0 ∧ rspOf st'.data = rspOf m0 + 8#64 ∧
      st'.data.dmem = st.data.dmem ∧ st'.data.df = st.data.df ∧
      (∀ r ∈ [Reg64.rbx, .r12, .r14, .r15], reg st'.data r = reg m0 r) ∧
      (∀ r ∈ [Reg64.rbp, .r13], reg st'.data r = reg st.data r)) st := by
  let env := frameEnv m0 st.data 40 []
  have hwf : env.WF := Env.wf_of ⟨⟨hmap, frame_noWrap hst⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hm : Match env exitS st.data :=
    match_ofMachine ⟨rfl, trivial⟩ ⟨by
      show rspOf st.data = stackBelow m0 40 + BitVec.ofInt 64 0
      rw [hrsp]
      exact (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  refine exec_atIn (b13_in_code.trans hp.1 (List.cons_ne_nil _ _)) x13.run hwf.toWFRo (.of ⟨rwIn hRf, trivial⟩)
    (fun _ h ↦ by rw [x13_out.1] at h; cases h) hpc hm fun st' hm' hp' ↦ .done _ ?_
  obtain ⟨hx, hrbx, hr12, hr14, hr15, hrsp', hkeep, hmem⟩ := x13_out
  rw [hx] at hp'
  have hload : ∀ (o : Nat) (r : Reg64),
      WordAt st.data.dmem (stackBelow m0 40 + BitVec.ofNat 64 o) 8 (reg m0 r).toNat →
        (Sym.load 0 o 8).eval env = reg m0 r := fun o r h ↦ by
    simp only [Sym.eval]
    rw [load_eq_wordOf]
    exact ofNat_wordOf h
  refine ⟨?_, ?_, hm'.dmem_eq hwf hmem, hm'.df, ?_, ?_⟩
  · simp only [PcOk, Sym.eval] at hp'
    rw [hp']
    exact load_ret hst hret
  · show reg st'.data .rsp = _
    exact (hm'.regs .rsp _ hrsp').trans (frame_rsp (m := st.data) 40 8)
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl
    · exact (hm'.regs _ _ hrbx).trans (hload 8 _ hsv.1)
    · exact (hm'.regs _ _ hr12).trans (hload 16 _ hsv.2.1)
    · exact (hm'.regs _ _ hr14).trans (hload 24 _ hsv.2.2.1)
    · exact (hm'.regs _ _ hr15).trans (hload 32 _ hsv.2.2.2)
  · intro r hr
    exact reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hkeep hr

/-! ## A claim -/

omit h in
theorem apart_symm {a b : BitVec 64} {n m : Nat} (h : Apart a n b m) : Apart b m a n := by
  unfold Apart at *
  omega

/-- **The trampoline on a claim** `c` of the pad tail's job, from the job's invariant: the claim's chunks zeroed,
every other byte the same outside the scratch stack, the return to `retOf m` with RSP 8 above, the callee-saved
registers kept and the direction flag clear. -/
theorem trampoline_run (hp : Placed code k) {S S' : Nat} (hb : rt.budget ≤ S')
    {data e v base : BitVec 64} {n : Nat} {c : Claim} (hc : c.start < c.stop)
    (hcn : c.stop ≤ (n + fillChunk - 1) / fillChunk) {m : MachineData} (hS : S' + 48 ≤ S)
    (hrdi : reg m .rdi = data) (hrsi : (reg m .rsi).toNat = c.start) (hrdx : (reg m .rdx).toNat = c.stop)
    (hst : StackOk m S) (hJ : ∀ p, scratchRet m S p → ¬ PadTailJ data e v base n p)
    (hinv : PadTailInv data e v base n m.dmem) (hdf : m.df = false) (hal : (rspOf m).toNat % 16 = 8)
    (hgot : WordAt m.dmem (gotAddr "memset") 8 memsetBV.toNat) (hgnw : NoWrap (gotAddr "memset") 8)
    (hgs : ∀ q, scratchRet m S q → GotApart q 1) (hI : Within Rd Wr S m data e v base n c.start c.stop) :
    Eventually (RunStepIn Host.exe rt.loose Rd Wr) (fun st ↦ st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      SameOutside (wordsEff [base] fillChunk n zero c m.dmem) st.data.dmem (scratch m S) ∧
      Saved m st.data ∧ st.data.df = false)
      ⟨m, Kraken.label! ProverAsm.Contract.Layout.padTailTrampoline⟩ := by
  have hentry : Kraken.label! ProverAsm.Contract.Layout.padTailTrampoline = Host.addrOf (k + b0Offset) :=
    hp.label entry_at
  rw [hentry]
  have hst40 := ProverX64V3Clmul.Runtime.StackOk.mono hst (show 40 ≤ S by omega)
  have hr1 := hst.1
  have hr2 := hst.2.1
  have hX : (rspOf m - BitVec.ofNat 64 S).toNat = (rspOf m).toNat - S := by
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := (rspOf m).isLt; omega
  have hframe : ∀ q, InRange (stackBelow m 40) 48 q → scratchRet m S q := fun q h ↦
    scratchRet_of hst (by omega) (by omega) h
  have hdr : (data, 8) ∈ padTailReads data e v := by simp [padTailReads]
  have hdnw : NoWrap data 8 := hinv.2.2.2.2.2.2 _ hdr
  have hdJ : ∀ i < 8, PadTailJ data e v base n (data + BitVec.ofNat 64 i) := fun i hi ↦
    Ctx.readsJ ⟨(data, 8), hdr, inRange_add_self (by simp) hi⟩
  have hfnw : NoWrap (stackBelow m 40) 48 := by
    unfold NoWrap; rw [stackBelow_eq, BitVec.toNat_sub, BitVec.toNat_ofNat]; have := (rspOf m).isLt; omega
  -- The frame, the environment's word and `memset`'s GOT slot are pairwise apart.
  have h12 : Apart (stackBelow m 40) 48 data 8 := apart_symm (apart_of_out hfnw hdnw (by decide) (by decide)
    (Nat.le_refl _) (by omega) fun i hi h ↦ hJ _ (hframe _ h) (hdJ i hi))
  have h13 : Apart (stackBelow m 40) 48 (gotAddr "memset") 8 := apart_symm (apart_of_out hfnw hgnw (by decide)
    (by decide) (Nat.le_refl _) (by omega) fun i hi h ↦ hgs _ (hframe _ h) "memset" (by decide) i hi (by
    simp [InRange]))
  have hRf : ∀ i < 48, Rd (stackBelow m 40 + BitVec.ofNat 64 i) ∧ Wr (stackBelow m 40 + BitVec.ofNat 64 i) := fun i hi ↦
    hI.stack _ (hframe _ (inRange_add_self (by decide) hi))
  refine Eventually.bindR (prologue_spec hp hst40 hrdi hinv.1 hdnw hgot hgnw h12 h13 hRf
      (fun i hi ↦ hI.reads _ ⟨(data, 8), hdr, inRange_add_self (by simp) hi⟩) hI.got (by omega)).runIn
    fun st1 ⟨hpc1, hrbx1, hr141, hr151, hr121, hrsp1, hrbp1, hr131, hso1, hk1, hsv1, hdf1⟩ ↦ ?_
  have C : Ctx S S' m data e v base n st1.data.dmem := ⟨hS, hst, hJ, hinv, hso1, hk1, hal⟩
  have hstop : reg m .rdx = BitVec.ofNat 64 c.stop := by rw [← hrdx, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hL0 : LoopAt S m e base n c.start st1.data.dmem c.start st1.data :=
    ⟨by rw [hr141, ← hrsi, BitVec.ofNat_toNat, BitVec.setWidth_eq], hrbx1, hr151, hr121, hrsp1, hrbp1, hr131,
      hdf1.trans hdf, fun _ h ↦ h, fun q _ ↦ by simp [cur]⟩
  refine Eventually.bindR (loop_spec hp hb C hI hcn hstop (c.stop - c.start) c.start st1 (by omega) le_rfl
    (by omega) hpc1 hL0) fun st2 ⟨hpc2, hL2⟩ ↦ ?_
  -- Bytes off the stack below the frame and the column are `d1`'s, and those off the frame `m`'s.
  have hcolJ : ∀ q, InRange base (8 * n) q → ¬ scratchRet m S q := fun q h hs ↦ hJ q hs (Ctx.colJ h)
  have hd2 : ∀ q, scratchRet m S q → ¬ Below m S q → st2.data.dmem.get? q = st1.data.dmem.get? q :=
    fun q hs hb ↦ by rw [hL2.mem q hb, C.cur_out (fun h ↦ hcolJ q h hs)]
  have hsv2 : Saves m st2.data.dmem := by
    have hslot : ∀ (o : Nat) (x : Nat), o + 8 ≤ 40 → WordAt st1.data.dmem (stackBelow m 40 + BitVec.ofNat 64 o) 8 x →
        WordAt st2.data.dmem (stackBelow m 40 + BitVec.ofNat 64 o) 8 x := fun o x ho hx ↦
      hx.of_agree fun i hi ↦ by
        have hin : InRange (stackBelow m 40) 48 (stackBelow m 40 + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by
          rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact inRange_add_self (by decide) (by omega)
        refine hd2 _ (hframe _ hin) fun hb ↦ ?_
        have := (rspOf m).isLt
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, stackBelow_eq] at hb
        unfold Below at hb
        rw [inRange_iff (by rw [hX]; omega), hX,
          toNat_add_ofNat _ _ (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; omega), BitVec.toNat_sub,
          BitVec.toNat_ofNat] at hb
        omega
    exact ⟨hslot 8 _ (by decide) hsv1.1, hslot 16 _ (by decide) hsv1.2.1, hslot 24 _ (by decide) hsv1.2.2.1,
      hslot 32 _ (by decide) hsv1.2.2.2⟩
  have hret : ∀ j < 8, st2.data.dmem.get? (rspOf m + BitVec.ofNat 64 j) = m.dmem.get? (rspOf m + BitVec.ofNat 64 j) :=
      by
    intro j hj
    have hin : InRange (rspOf m - BitVec.ofNat 64 S) (S + 8) (rspOf m + BitVec.ofNat 64 j) := by
      rw [inRange_iff (by rw [hX]; omega), hX, toNat_add_ofNat _ _ (by omega)]
      omega
    have hj' := toNat_add_ofNat (rspOf m) j (by omega)
    rw [hd2 _ hin fun hb ↦ by
        unfold Below at hb
        rw [inRange_iff (by rw [hX]; omega), hX, hj'] at hb
        omega,
      hso1 _ fun hf ↦ by
        rw [stackBelow_eq, inRange_iff (by rw [BitVec.toNat_sub, BitVec.toNat_ofNat]; have := (rspOf m).isLt; omega),
          BitVec.toNat_sub, BitVec.toNat_ofNat, hj'] at hf
        have := (rspOf m).isLt
        omega]
  have hmap2 : Mapped st2.data.dmem (stackBelow m 40) 48 := fun i hi ↦
    hL2.kept _ (hk1 _ (by
      have := hst.2.2 (S - 40 + i) (by omega)
      rwa [show rspOf m - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - 40 + i) = stackBelow m 40 + BitVec.ofNat 64 i by
        rw [stackBelow_eq]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_ofNat]
        have := (rspOf m).isLt
        omega] at this))
  refine Eventually.bindR (epilogue_spec hp hst40 hpc2 hL2.rsp hsv2 hmap2 hret hRf).runIn
    fun st3 ⟨hpc3, hrsp3, hd3, hdf3, hk3, hk3'⟩ ↦ .done _ ⟨hpc3, hrsp3, fun q hq ↦ ?_, ⟨fun r hr ↦ ?_, ?_⟩, ?_⟩
  · -- Memory: the claim's effect outside the scratch stack.
    have hnb : ¬ Below m S q := fun hb ↦ hq (C.below_scratch hb)
    have hnf : ¬ InRange (stackBelow m 40) 40 q := fun hf ↦ hq (C.frame_scratch hf)
    rw [hd3, hL2.mem q hnb]
    have hnw1 : ∀ x ∈ [base], NoWrap x (8 * n) := fun x hx ↦ by
      rw [List.mem_singleton.1 hx]; exact C.cols
    rw [cur, ProverAsm.Contract.Layout.wordsEff, ProverAsm.Runtime.loopEff]
    by_cases hw : ∃ j, InWordsOf [base] (c.start * fillChunk) (min ((c.start + (c.stop - c.start)) * fillChunk) n) j q
    · obtain ⟨j, hj⟩ := hw
      rw [get?_wordsLoop_of hnw1 (List.pairwise_singleton _ _) _ _ _ hj,
        get?_wordsLoop_of hnw1 (List.pairwise_singleton _ _) _ _ _ hj]
    · have hw' : ∀ j, ¬ InWordsOf [base] (c.start * fillChunk) (min ((c.start + (c.stop - c.start)) * fillChunk) n) j
        q :=
        fun j hj ↦ hw ⟨j, hj⟩
      rw [get?_wordsLoop_not hnw1 _ _ _ hw', get?_wordsLoop_not hnw1 _ _ _ hw', hso1 q hnf]
  · -- The callee-saved registers.
    cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
    · exact hk3 .rbx (by simp)
    · exact (hk3' .rbp (by simp)).trans hL2.rbp
    · exact hk3 .r12 (by simp)
    · exact (hk3' .r13 (by simp)).trans hL2.r13
    · exact hk3 .r14 (by simp)
    · exact hk3 .r15 (by simp)
  · -- Mapped memory stays mapped.
    intro q hq
    rw [hd3]
    exact hL2.kept q (hk1 q hq)
  · rw [hdf3]; exact hL2.df

/-- **The pad tail's trampoline is a confined walk**: placed at `k`, with `S ≥ rt.budget + 48` bytes of stack (its
five pushes, the call's return address and `memset`'s), its code reads only `padTailReads`, `memset`'s GOT slot, the
claim's chunks and its stack, and writes only the chunks and its stack; it returns with the claim's chunks zeroed. -/
theorem padTail_run (hp : Placed code k) (rt : ProverAsm.Runtime.Runtime) {S T : Nat} (hS : rt.budget + 48 ≤ S)
    (data vt e v base : BitVec 64)
    (n : Nat) (cell : BitVec 64) (stop : MachineState → Prop) :
    ClaimRunIn rt S T (padTailJob data vt n) cell (PadTailInv data e v base n) (PadTailJ data e v base n)
      (wordsEff [base] fillChunk n zero) (wordsW [base] fillChunk n) (fun _ q ↦ InRegions (padTailReads data e v) q ∨
          CallGot q) stop := by
  intro c ⟨hc, hcn, _⟩ m ⟨hrdi, hrsi, hrdx, hst, hal, hJ, _, hinv, _, hdf⟩ ⟨hg, hgs⟩
  obtain ⟨hgw, hgnw⟩ := hg "memset" (by decide)
  refine (trampoline_run hp le_rfl hc hcn hS hrdi hrsi hrdx hst hJ hinv hdf hal hgw hgnw hgs ⟨fun q hq ↦
      ⟨.inr (.inr hq), .inr hq⟩,
    fun q hq ↦ .inl (.inl hq), fun i hi ↦ .inl (.inr ⟨"memset", by simp, inRange_add_self (by decide) hi⟩),
        fun q h1 h2 ↦ ?_⟩).monoR fun _ h ↦ .inl h
  have hw : wordsW [base] fillChunk n c q := ⟨0, by simp, h1, h2⟩
  exact ⟨.inr (.inl hw), .inl hw⟩

end

#guard_axioms padTail_run

end ProverAsm.Layout.X64.Build.Jobs.PadTail
