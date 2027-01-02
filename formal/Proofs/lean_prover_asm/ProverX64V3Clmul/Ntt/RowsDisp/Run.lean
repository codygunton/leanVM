module

public import ProverX64V3Clmul.Ntt.RowsDisp.RbEnds
public import ProverX64V3Clmul.Ntt.RowsDisp.Sites
public import ProverX64V3Clmul.Ntt.Transform.GaWords
public import ProverX64V3Clmul.Ntt.Transform.ShiftNat
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Ntt.RowsDisp.Site
public meta import ProverX64V3Clmul.Ntt.RowsDisp.Join
public meta import ProverX64V3Clmul.Ntt.RowsDisp.Head
public meta import ProverX64V3Clmul.Ntt.RowsDisp.Ends
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Rows
import ProverAsm.Heavy

/-!
# `rows`' second dispatch (583 to 729), whole

`Rebuild::run`: the rows of the codeword that `rows` needs, built again. `run_dispatch` runs from the call of
`__tls_get_addr` to the directive after `IN_TASK` is cleared: on the pool with two batches and two threads or more, else
in this thread. At the end (`RunAt`) each word of the rows is in the output, and the runtime, the pool and memory are as
`Ended` says.

- `run_call`, `run_flag`: the head. The code puts the address of `IN_TASK` at `56(%rsp)` and R15 at `312(%rsp)`, and the
  number of batches, `2^log / 8`, in R13.
- `run_join`: from the end of the wait (665) to the job's end (724), the pool's locks released.

**Premises beside the job** (`RunPre`): the log of a sub-block's rows at `16(%rsp)`, and `rows`' stack argument at
`608(%rsp)`, which holds RBP's value.
-/

namespace ProverX64V3Clmul.Ntt.RowsDisp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.AdditiveNttF64Rows (code)
open ProverX64V3Clmul.Ntt.Transform (po_add po_in po_off cmp_ult shl_nat shr_nat Released joinGood joinBad)
open ProverX64V3Clmul.Runtime (keepsOff wroteAt)
open ProverX64V3Clmul.Ntt.Rebuild (RbArgs)

set_option Elab.async false

@[expose] public section

/-! ## The walks -/

sym_walk wCallRun := run code jtD [] 583 tcS

/-- The number of batches. -/
def runN : Sym := .bin .shr .W64 (.bin .shl .W64 (.lit 1) (.load 0 24 8)) (.lit 3)

/-- At most one batch: the log is below `4`. -/
def oneRun : SBool := .cmp .ult .W32 (.load 0 24 8) (.lit 4)

/-- **The leaves of the head's walk**: to the pool with two tasks and two threads or more, else to the inline path;
`IN_TASK` is set, its address and R15 are in the frame, and R13 is the number of batches. -/
def runGood (lf : Leaf) : Bool :=
  ((decide (lf.stop = .at 605) && decide ((oneRun, false) ∈ lf.conds) && decide ((soloB, false) ∈ lf.conds)) ||
      (decide (lf.stop = .at 717) && (decide ((oneRun, true) ∈ lf.conds) || decide ((soloB, true) ∈ lf.conds)))) &&
    decide (lf.S.reg .rsp = some (.ptr 0 8)) && decide (lf.S.reg .r13 = some runN) &&
    [Reg64.rbp, .r12, .r14, .r15].all (fun r => decide (lf.S.reg r = some (.reg r))) &&
    ProverX64V3Clmul.Trace.writesIn [0, 2] lf.S && keepsOff 0 616 [(64, 72), (320, 328)] lf.S.mem &&
    wroteAt 0 64 8 itaS lf.S.mem && wroteAt 0 320 8 (.reg .r15) lf.S.mem && wroteAt 2 0 1 (.lit 1) lf.S.mem

sym_walk wFlagRun := run code jtD [605, 717, 914, 920] 585 fgS

/-- The cuts of the release: the job's end, the payload's path and the slow paths. -/
def runJoinCuts : List Nat := [712, 724, 959, 966, 972, 982, 994, 1006, 1014]

/-- The registers at the job's end. -/
def runRv : List (Reg64 × Sym) := [(.r12, .reg .r12), (.rbp, .load 4 0 8), (.r14, .load 0 16 8)]

sym_walk wRunJoin := run code jtD runJoinCuts 665 (joinS .rbp (.load 0 216 8))

sym_walk wRunTest := run code jtD [720, 724] 717 tcS

sym_walk wRunCall := run code jtD [] 720 tcS

/-- After the job: region `0` the frame, `1` the `IN_TASK` byte, whose address is at `56(%rsp)`. -/
def ceRunS : SState := initRo [] [616, 1] [(.rsp, .ptr 0 8)] [] [] [(.load 0 64 8, 1, 0)]

def ceRunGood (S : SState) : Bool :=
  decide (S.reg .rsp = some (.ptr 0 8)) && decide (S.reg .rcx = some (.reg .r14)) &&
    decide (S.reg .r14 = some (.reg .r12)) && decide (S.reg .r12 = some (.reg .r12)) &&
    decide (S.reg .rbp = some (.reg .rbp))

sym_walk wRunClear := run code jtD [729] 724 ceRunS

/-! ## The whole -/

/-- **The frame's words that the code uses**, at 583: the log of a sub-block's rows, and RBP. -/
structure RunPre [Kraken.Labels] (c : Call) (x : RbArgs) (d : MachineData) : Prop where
  log : WordAt d.dmem (c.fr 24) 8 x.ls
  rbp : WordAt d.dmem (c.fr 616) 8 (reg d .rbp).toNat

/-- **After the head's test of `IN_TASK`**, `d` the state after the call: its byte is `1`, its address and R15 are in
the frame, and R13 is the number of batches `n`. -/
structure RunFlag (B it : BitVec 64) (n : Nat) (d d' : MachineData) : Prop where
  rsp : rspOf d' = B + 8#64
  regs : ∀ r ∈ [Reg64.rbp, .r12, .r14, .r15], reg d' r = reg d r
  r13 : (reg d' .r13).toNat = n
  df : d'.df = d.df
  kept : Kept d.dmem d'.dmem
  mem : SameOutside d.dmem d'.dmem fun q =>
    (InRange (B + BitVec.ofNat 64 64) 8 q ∨ InRange (B + BitVec.ofNat 64 320) 8 q) ∨ InRange it 1 q
  task : WordAt d'.dmem (B + BitVec.ofNat 64 64) 8 it.toNat
  r15 : WordAt d'.dmem (B + BitVec.ofNat 64 320) 8 (reg d .r15).toNat
  set : d'.dmem.get? it = some 1

/-- **After the job** (724), `d0` the state at 583: the registers that the code keeps, the head's words, and `Ended`. -/
structure RunAt [Host] (c : Call) (x : RbArgs) (k : Nat) (d0 : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 724)
  rsp : rspOf st.data = c.fbase + 8#64
  df : st.data.df = false
  regs : ∀ r ∈ [Reg64.rbp, .r12, .r14], reg st.data r = reg d0 r
  task : WordAt st.data.dmem (c.fr 64) 8 c.it.toNat
  r15 : WordAt st.data.dmem (c.fr 320) 8 (reg d0 .r15).toNat
  ended : Ended runSite c x.Out x.All 1 st.data.dmem

/-- **The end** (729), `IN_TASK` cleared: RCX is R14's value at 583 (`d0`), R14 and R12 are R12's, RBP is kept, and
`312(%rsp)` holds R15's value, `56(%rsp)` the address of `IN_TASK`'s byte. -/
structure RunEnd [Host] (c : Call) (x : RbArgs) (k : Nat) (d0 : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + 729)
  rsp : rspOf st.data = c.fbase + 8#64
  df : st.data.df = false
  rcx : reg st.data .rcx = reg d0 .r14
  r14 : reg st.data .r14 = reg d0 .r12
  r12 : reg st.data .r12 = reg d0 .r12
  rbp : reg st.data .rbp = reg d0 .rbp
  r15 : WordAt st.data.dmem (c.fr 320) 8 (reg d0 .r15).toNat
  task : WordAt st.data.dmem (c.fr 64) 8 c.it.toNat
  ended : Ended runSite c x.Out x.All 0 st.data.dmem

end

public section

section
variable [Host] {k S Sc kb ka kf kr kl N0 : Nat} {c : Call} {x : RbArgs} {O : BitVec 64 → Prop}

/-- **The head's call of `__tls_get_addr`** (583), `B` the frame's base. -/
theorem run_call (hk : NativeRustcX64.Placed code k) {B : BitVec 64} {st : MachineState}
    (hwf : (tcEnv k 585 B st.data).WFRo) (hpc : st.pc = Host.addrOf (k + 583)) (hsp : rspOf st.data = B + 8#64) :
    Eventually (step1 Host.exe) (TlsAt k 585 B st.data) st :=
  walk_then hk wCallRun hwf ⟨rfl, trivial⟩ hpc (tc_match hsp)
    ⟨fun _ ⟨hm, _, hpc'⟩ => .done _ (tlsAt_of (by decide +kernel) hwf hm hpc'), trivial⟩

/-- **From the return of the call to the dispatch** (605) with two batches and two threads or more, else to the inline
path (717), with fewer than two batches or one thread; `it` is `IN_TASK`'s byte, which is `0`, and `L` the log at `16(%rsp)`. -/
theorem run_flag (hk : NativeRustcX64.Placed code k) {B : BitVec 64} {st : MachineState} {it tb : BitVec 64}
    {T L : Nat} (hwf : (fgEnv B it tb st.data).WFRo) (hpc : st.pc = Host.addrOf (k + 585))
    (hsp : rspOf st.data = B + 8#64) (hax : reg st.data .rax = tb) (he : it = tb + addrOf inTaskDtpoffLabel)
    (h0 : st.data.dmem.get? it = some 0) (ht : TopologyAt T st.data.dmem) (hT : T < 2 ^ 60)
    (hL : WordAt st.data.dmem (B + BitVec.ofNat 64 24) 8 L) (h63 : L ≤ 63) :
    Eventually (step1 Host.exe) (fun s => RunFlag B it (2 ^ L / 8) st.data s.data ∧
      ((s.pc = Host.addrOf (k + 605) ∧ 2 ≤ T) ∨ (s.pc = Host.addrOf (k + 717) ∧ (2 ^ L / 8 < 2 ∨ T = 1)))) st := by
  have hT0 : 1 ≤ T := by
    obtain ⟨_, _, -, -, -, rfl, h1⟩ := ht
    exact h1
  have hm0 : Match (fgEnv B it tb st.data) fgS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ ⟨rfl, trivial⟩ trivial ⟨?_, trivial⟩
    · show reg st.data .rsp = B + BitVec.ofInt 64 8
      exact hsp
    · exact hax
    · show tb + addrOf inTaskDtpoffLabel = it + BitVec.ofInt 64 0
      rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
      exact he.symm
  have hr0 : (fgEnv B it tb st.data).regions[0]? = some (B, 616) := rfl
  have hr2 : (fgEnv B it tb st.data).regions[2]? = some (it, 1) := rfl
  have l24 : (fgEnv B it tb st.data).load 0 24 8 = BitVec.ofNat 64 L := ProverX64V3Clmul.Trace.eval_load hL
  have hpw : 2 ^ L < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) (by omega)
  have eN : runN.eval (fgEnv B it tb st.data) = BitVec.ofNat 64 (2 ^ L / 8) := by
    show BinOp.apply .shr .W64 (BinOp.apply .shl .W64 (BitVec.ofNat 64 1) ((fgEnv B it tb st.data).load 0 24 8))
      (BitVec.ofNat 64 3) = _
    rw [l24, shl_nat (by omega) (by rw [Nat.one_mul]; exact hpw), Nat.one_mul, shr_nat (by decide) hpw,
      show (2 : Nat) ^ 3 = 8 from rfl]
  refine (flag_run hk wFlagRun (good := runGood) (by decide +kernel) hwf hpc hm0 h0 ht hT).mono fun s h' => ?_
  obtain ⟨lf, hg, hm, hpc', c1, c2⟩ := h'
  simp only [runGood, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hst, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩, g7⟩, g8⟩ := hg
  have hB : B.toNat + 616 ≤ 2 ^ 64 := hwf.noWrap 0 B 616 hr0
  have w64 := ProverX64V3Clmul.Trace.wordAt_of_bytesAt
    (hm.bytesAt_write hr0 (show 64 + 8 ≤ 616 by decide) (ProverX64V3Clmul.Runtime.wroteAt_get g6))
  have w320 := ProverX64V3Clmul.Trace.wordAt_of_bytesAt
    (hm.bytesAt_write hr0 (show 320 + 8 ≤ 616 by decide) (ProverX64V3Clmul.Runtime.wroteAt_get g7))
  rw [show itaS.eval (fgEnv B it tb st.data) = it from he.symm] at w64
  refine ⟨⟨hm.regs .rsp _ g1, fun r hr => hm.regs r _ (of_decide_eq_true (List.all_eq_true.mp g3 r hr)), ?_, hm.df,
    fun q hq => hm.kept_ro hwf q hq, fun q hq => ?_, w64, w320, ?_⟩, ?_⟩
  · rw [show reg s.data .r13 = _ from (hm.regs .r13 _ g2).trans eN, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hpw)]
  · by_cases hin : InRange B 616 q
    · obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange (hwf.noWrap 0 B 616 hr0) hin
      have h := hm.mem 0 B 616 hr0 i hi
      unfold memByte at h
      rw [ProverX64V3Clmul.Runtime.keepsOff_none g5 hi fun ab hab hx => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
        rcases hab with rfl | rfl
        · refine hq (.inl (.inl ((po_in (by decide) (by omega)).mpr ?_)))
          rw [po_add (by omega)]
          have hx : 64 ≤ i ∧ i < 72 := hx
          omega
        · refine hq (.inl (.inr ((po_in (by decide) (by omega)).mpr ?_)))
          rw [po_add (by omega)]
          have hx : 320 ≤ i ∧ i < 328 := hx
          omega] at h
      exact h
    · refine ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf g4 fun r hr b sz hb hin' => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · rw [hr0] at hb
        cases hb
        exact hin hin'
      · rw [hr2] at hb
        cases hb
        exact hq (.inr hin')
  · have h := hm.mem 2 it 1 hr2 0 (by decide)
    unfold memByte at h
    have hf := ProverX64V3Clmul.Runtime.wroteAt_get g8 0 (by decide)
    rw [Nat.add_zero] at hf
    rw [hf, show it + BitVec.ofNat 64 0 = it from BitVec.add_zero _] at h
    exact h.trans (congrArg some (show NativeRustcX64.Sym.byteOf (BitVec.ofNat 64 1) 0 = 1 by decide))
  · rcases hst with ⟨⟨h1, -⟩, h3⟩ | ⟨h1, h2⟩
    · rw [h1] at hpc'
      exact .inl ⟨hpc', by
        have := of_decide_eq_false (c2 _ h3)
        omega⟩
    · rw [h1] at hpc'
      refine .inr ⟨hpc', h2.imp (fun h => ?_) fun h => of_decide_eq_true (c2 _ h)⟩
      have h4 : CmpOp.apply .ult .W32 ((fgEnv B it tb st.data).load 0 24 8) (BitVec.ofNat 64 4) = true := c1 _ _ h
      rw [l24] at h4
      have key : ∀ L < 64, CmpOp.apply .ult .W32 (BitVec.ofNat 64 L) (BitVec.ofNat 64 4) = true → 2 ^ L / 8 < 2 := by
        decide
      exact key L (by omega) h4

/-- **The release of the pool's locks after `Rebuild::run`** (665 to 724). -/
theorem run_join (hk : NativeRustcX64.Placed code k) (hp : Pre runSite c) (hT : 2 ≤ c.T) (A : ArgOk c O)
    {Q : Claim → List (BitVec 64 × Nat) → DataMem → Prop} {s0 : MachineData} {st : MachineState}
    (h : Joined runSite c k O Q s0 st) {v : BitVec 64} (hv : WordAt c.m0.dmem (c.fr 616) 8 v.toNat) :
    Eventually (step1 Host.exe) (fun s => Released c.pool st.data.dmem s.data.dmem ∧
      s.pc = Host.addrOf (k + 724) ∧ rspOf s.data = c.fbase + 8#64 ∧
      s.data.df = false ∧ reg s.data .rbp = v ∧ reg s.data .r12 = reg s0 .r12 ∧ reg s.data .r14 = reg s0 .r14) st := by
  refine (join_run (rv := runRv) (stop := 724) hk wRunJoin (by decide +kernel) (h.joEnv_wf hp hT A) h.pc h.rsp h.pool
    (jo_load h.lockw) h.waitEnd).mono fun s ⟨h1, h2, h3, h4, h5⟩ => ?_
  have h12 := h4 (.r12, .reg .r12) (by simp [runRv])
  have hbp := h4 (.rbp, .load 4 0 8) (by simp [runRv])
  have h14 := h4 (.r14, .load 0 16 8) (by simp [runRv])
  exact ⟨h5, h1, h2, h3.trans h.df, hbp.trans (h.arg_load hp A hv), h12.trans (h.regs .r12 (by simp [runSite])),
    h14.trans (jo_load (h.saves (16, .r14) (by simp [runSite])))⟩

/-- **`IN_TASK` is cleared** (724 to 729). -/
theorem run_clear (hk : NativeRustcX64.Placed code k) (hp : Pre runSite c) (hi : TaskOk c) (hO : OutOk c x.Out)
    {d0 : MachineData} {st : MachineState} (h : RunAt c x k d0 st) :
    Eventually (step1 Host.exe) (RunEnd c x k d0) st := by
  have hB : c.fbase.toNat + 616 ≤ 2 ^ 64 := hp.fr_nw
  have l64 : (ceEnv c.fbase c.it st.data).load 0 64 8 = c.it := by
    rw [ProverX64V3Clmul.Trace.eval_load (env := ceEnv c.fbase c.it st.data) (r := 0) (off := 64) h.task,
      ProverX64V3Clmul.Trace.ofNat_toNat']
  have hm0 : Match (ceEnv c.fbase c.it st.data) ceRunS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show reg st.data .rsp = c.fbase + BitVec.ofInt 64 8
      exact h.rsp
    · show (ceEnv c.fbase c.it st.data).load 0 64 8 = c.it + BitVec.ofInt 64 0
      rw [l64, ProverX64V3Clmul.Trace.add_ofInt_zero]
  have hg : ceRunGood wRunClear.S0 = true := by decide +kernel
  simp only [ceRunGood, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩ := hg
  refine (clear_of hk wRunClear (by decide +kernel) hp hi hO rb_stable h.pc hm0 h.ended).mono
    fun s ⟨b1, hm, hs, b2⟩ => ⟨b1, hm.regs .rsp _ g1, hm.df.trans h.df, (hm.regs .rcx _ g2).trans (h.regs .r14
    (by simp)),
      (hm.regs .r14 _ g3).trans (h.regs .r12 (by simp)), (hm.regs .r12 _ g4).trans (h.regs .r12 (by simp)),
      (hm.regs .rbp _ g5).trans (h.regs .rbp (by simp)), h.r15.of_agree fun i hlt => hs _ fun hx => hi.frame hp ?_,
      h.task.of_agree fun i hlt => hs _ fun hx => hi.frame hp ?_, b2⟩
  · rw [show c.fr 320 + BitVec.ofNat 64 i = c.fbase + BitVec.ofNat 64 (320 + i) from po_off _ _ _] at hx
    rw [← ProverX64V3Clmul.Ntt.Transform.eq_one hx]
    exact ProverX64V3Clmul.Runtime.inRange_add (by decide) (by omega)
  · rw [show c.fr 64 + BitVec.ofNat 64 i = c.fbase + BitVec.ofNat 64 (64 + i) from po_off _ _ _] at hx
    rw [← ProverX64V3Clmul.Ntt.Transform.eq_one hx]
    exact ProverX64V3Clmul.Runtime.inRange_add (by decide) (by omega)

/-- **The head of `rows`' second dispatch** (583): the run is armed for the job, at the site's first directive with two
threads or more, else at the inline path with fewer than two batches or one thread. -/
theorem run_head (hk : NativeRustcX64.Placed code k) (hp : Pre runSite c) (hi : TaskOk c) (hh : HeadOk c)
    (J : RbJob runSite c x kb ka kf kr kl N0) (hO : OutOk c x.Out) (hSc : Sc + 608 ≤ c.S)
    (htls : TlsGetAddrSpec c.rt Sc (c.sc.tbs 0)) (hlib : LoneLib c.rt (c.sc.tbs 0)) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 583)) (hm : st.data.dmem = c.m0.dmem) (hsp : rspOf st.data = c.fbase + 8#64)
    (hdf : st.data.df = false) (hw : RunPre c x st.data) :
    Eventually (step1 Host.exe) (fun s1 => ∃ σ, Armed runSite c x.Out σ c.sc.lines s1.data ∧
      (reg s1.data .r13).toNat = 2 ^ x.ls / 8 ∧ WordAt s1.data.dmem (c.fr 64) 8 c.it.toNat ∧
      WordAt s1.data.dmem (c.fr 320) 8 (reg st.data .r15).toNat ∧
      (∀ r ∈ [Reg64.rbp, .r12, .r14, .r15], reg s1.data r = reg st.data r) ∧
      ((s1.pc = Host.addrOf (k + 605) ∧ 2 ≤ c.T) ∨ (s1.pc = Host.addrOf (k + 717) ∧ (c.n < 2 ∨ c.T = 1)))) st := by
  have L0 : c.Rec x.Out c.σ c.sc.lines st.data.dmem := by
    rw [hm]
    exact Call.Rec.base hp
  have h63 : x.ls ≤ 63 := by
    have := J.shape.dim
    unfold RbArgs.ls ProverAsm.Model.Ntt.Plan.logSub
    omega
  refine (tls_head hp hi hO hh hSc htls hlib.plt hm hdf (run_call hk (L0.tcEnv_wf hp) hpc hsp)).bind
    fun s2 ⟨p1, hax, σ, F⟩ => ?_
  have hlog : WordAt s2.data.dmem (c.fbase + BitVec.ofNat 64 24) 8 x.ls := hw.log.of_agree fun i hlt => by
    rw [show c.fr 24 + BitVec.ofNat 64 i = c.fr (24 + i) from po_off _ _ _]
    exact F.frame _ (by omega) (by omega)
  refine (run_flag hk (F.record.fgEnv_wf (tb := c.sc.tbs 0) hp hi hO) p1 F.rsp hax rfl F.zero
    (F.record.ready hp hi hO).1.1 hp.T_lt hlog h63).mono fun s1 ⟨T1, hdst⟩ => ?_
  have regs : ∀ r ∈ [Reg64.rbp, .r12, .r14, .r15], reg s1.data r = reg st.data r := fun r hr =>
    (T1.regs r hr).trans (F.regs r (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;> simp [Open.callee]))
  have R : Armed runSite c x.Out σ c.sc.lines s1.data := F.armed runSite_ok hp hi hm T1.rsp T1.df (T1.r13.trans J.cnt)
    T1.kept (T1.mem.mono fun q hq => hq.imp_left fun hq => by
      rcases hq with hq | hq
      · exact ⟨(64, 8), by simp [runSite], hq⟩
      · exact ⟨(320, 8), by simp [runSite], hq⟩) T1.set
  have w15 : WordAt s1.data.dmem (c.fr 320) 8 (reg st.data .r15).toNat := by
    rw [← F.regs .r15 (by simp [Open.callee])]
    exact T1.r15
  refine ⟨σ, R, T1.r13, T1.task, w15, regs, hdst.imp_right fun h => ?_⟩
  rw [← J.cnt]
  exact h

/-- **The store that opens the dispatch of `Rebuild::run`'s job is reached** from the head (583), with two batches and two
threads or more. -/
theorem run_opened (hk : NativeRustcX64.Placed code k) (hp : Pre runSite c) (hi : TaskOk c) (hh : HeadOk c)
    (J : RbJob runSite c x kb ka kf kr kl N0) (hO : OutOk c x.Out) (hr : OutRo c runSite x.Out) (hSc : Sc + 608 ≤ c.S)
    (htls : TlsGetAddrSpec c.rt Sc (c.sc.tbs 0)) (hlib : LoneLib c.rt (c.sc.tbs 0)) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 583)) (hm : st.data.dmem = c.m0.dmem) (hsp : rspOf st.data = c.fbase + 8#64)
    (hdf : st.data.df = false) (hw : RunPre c x st.data) (hT : 2 ≤ c.T) (hn : 2 ≤ c.n) :
    Eventually (step1 Host.exe) (fun o => ∃ σ m1, PoolSite runSite c c.sc.lines σ m1 ∧
      o.pc = Host.addrOf (k + runSite.opens) ∧ Opened runSite c m1 o.data) st := by
  refine (run_head hk hp hi hh J hO hSc htls hlib hpc hm hsp hdf hw).bind fun s1 ⟨σ, R, _, _, _, _, h⟩ => ?_
  rcases h with ⟨hpc1, -⟩ | ⟨-, h⟩
  · have hS := R.record.poolSite hp hi hO (fun q hq => ⟨hr.ro hT q hq, hr.vt q hq⟩) hT R.rsp R.df R.tasks
    exact (hS.opened hk runSite_ok hp hpc1).mono fun o h => ⟨σ, _, hS, h⟩
  · omega

/-- **`rows`' second dispatch**, from 583 to 729: `S` bytes of stack for a claim, `Sc` for `__tls_get_addr`. -/
theorem run_dispatch (hk : NativeRustcX64.Placed code k) (hp : Pre runSite c) (hi : TaskOk c) (hh : HeadOk c)
    (J : RbJob runSite c x kb ka kf kr kl N0) (hO : OutOk c x.Out) (hr : OutRo c runSite x.Out) (A : ArgOk c x.Out)
    (hSc : Sc + 608 ≤ c.S) (hS : S + 1368 ≤ c.S) (hrt : c.rt.budget + 448 ≤ S)
    (hN0 : c.rt.budget + N0 + 368 ≤ S) (hF : 504 ≤ S) (htls : TlsGetAddrSpec c.rt Sc (c.sc.tbs 0))
    (hlib : LoneLib c.rt (c.sc.tbs 0)) (hd : DrainSpecMachine c.rt S c.cell c.sc.off) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 583)) (hm : st.data.dmem = c.m0.dmem) (hsp : rspOf st.data = c.fbase + 8#64)
    (hdf : st.data.df = false) (hw : RunPre c x st.data) :
    Eventually (step1 Host.exe) (fun s => ClaimStop (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf) s ∨ RunEnd c x k st.data s) st := by
  have hn0 : 1 ≤ c.n := Nat.lt_of_le_of_lt (Nat.zero_le _) (J.batch 0)
  refine (run_head hk hp hi hh J hO hSc htls hlib hpc hm hsp hdf hw).bind
    fun s1 ⟨σ, R, h13, wt, w15, regs, hdst⟩ => ?_
  -- the head's two words at the job's end
  have words : ∀ d : DataMem, (∀ i, 8 ≤ i → i < 616 → (∀ w ∈ runSite.wr, i < w.1 ∨ w.1 + w.2 ≤ i) →
      d.get? (c.fr i) = s1.data.dmem.get? (c.fr i)) →
      WordAt d (c.fr 64) 8 c.it.toNat ∧ WordAt d (c.fr 320) 8 (reg st.data .r15).toNat := fun d hd => by
    have go : ∀ {o v : Nat}, o = 64 ∨ o = 320 → WordAt s1.data.dmem (c.fr o) 8 v → WordAt d (c.fr o) 8 v :=
      fun {o v} ho hw => hw.of_agree fun i hlt => by
        rw [show c.fr o + BitVec.ofNat 64 i = c.fr (o + i) from po_off _ _ _]
        refine hd _ (by omega) (by omega) fun w hw => ?_
        have hw : w ∈ [(0, 8), (16, 8), (216, 8), (136, 4)] := hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> simp only <;> omega
    exact ⟨go (.inl rfl) wt, go (.inr rfl) w15⟩
  have clear : ∀ s, RunAt c x k st.data s →
      Eventually (step1 Host.exe) (fun s => ClaimStop (ProverX64V3Clmul.Runtime.ReservePcsSeg.growCalls kf) s ∨ RunEnd c x k st.data s) s := fun s h =>
    (run_clear hk hp hi hO h).mono fun _ => .inr
  rcases hdst with ⟨hpc1, hT⟩ | ⟨hpc1, -⟩
  · -- the pool
    have hv : WordAt c.m0.dmem (c.fr 616) 8 (reg st.data .rbp).toNat := by
      rw [← hm]
      exact hw.rbp
    refine (J.pool R hk runSite_ok hp hi hO hr hT hS hrt hN0 hF hpc1 hd fun s2 h2 => run_join hk hp hT A h2 hv).bind
      fun s3 h3 => ?_
    rcases h3 with h3 | ⟨⟨b1, b2, b3, b4, b5, b6⟩, hE, hfr⟩
    · exact .done _ (.inl h3)
    refine clear s3 ⟨b1, b2, b3, fun r hr => ?_, (words _ hfr).1, (words _ hfr).2, hE⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl
    · exact b4
    · exact b5.trans (regs .r12 (by simp))
    · exact b6.trans (regs .r14 (by simp))
  · -- this thread
    have hne : (reg s1.data .r13).toNat ≠ 0 := by
      rw [h13, J.cnt]
      omega
    refine (inline_run hk (nR := .r13) (o := runSite.env) wRunTest (by decide +kernel) wRunCall (by decide +kernel)
      (by simp [Open.callee]) (R.record.tcEnv_wf hp) hpc1 R.rsp hne).bind
      fun s2 ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ => ?_
    refine (J.inline R runSite_ok hp hi hO hr hS hrt hN0 hF hlib hn0 a1 a3 a4 a5 a6 a8 a9 a10).bind fun s3 h3 => ?_
    rcases h3 with h3 | ⟨⟨b1, b2, b3, b4⟩, hE, hfr⟩
    · exact .done _ (.inl h3)
    have hfr' := words _ fun i h8 hlt _ => hfr i h8 hlt
    refine clear s3 ⟨b1.trans a2, b2, b3, fun r hr => ?_, hfr'.1, hfr'.2, hE⟩
    have h2 : calleeSaved r = true ∧ r ∈ Open.callee ∧ r ∈ [Reg64.rbp, .r12, .r14, .r15] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl <;> exact ⟨rfl, by simp [Open.callee], by simp⟩
    exact (b4 r h2.1).trans ((a7 r h2.2.1).trans (regs r h2.2.2))

end

end

#guard_axioms run_opened
#guard_axioms run_dispatch

end ProverX64V3Clmul.Ntt.RowsDisp
