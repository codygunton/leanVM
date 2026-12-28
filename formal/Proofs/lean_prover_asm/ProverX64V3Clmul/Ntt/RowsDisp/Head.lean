module

public import ProverX64V3Clmul.Ntt.RowsDisp.Rec
public import ProverX64V3Clmul.Ntt.Transform.HaSet
public import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Ntt.RowsDisp.Site
public meta import Elf.X64.Sym.WalkCmd
public meta import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Rows
import ProverAsm.Heavy

/-!
# The dispatches of `rows`: the code before a job is given to the pool

- `br1_call`: the call of `__tls_get_addr` for `IN_TASK` (1386), its return address in the frame.
- `flag_run`: the code after it. `IN_TASK` is `0`, the code sets it, reads `TOPOLOGY`, and compares the task count.
- `br1_flag`: from the return of the call (1388) to the dispatch (1402) with two tasks and two threads or more, else to
  the inline path (1518). RBX is the address of `IN_TASK`.
-/

namespace ProverX64V3Clmul.Ntt.RowsDisp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.AdditiveNttF64Rows (code)
open ProverX64V3Clmul.Runtime (keepsOff wroteAt)
open ProverX64V3Clmul.Ntt.Transform (cmp_ult)

set_option Elab.async false

@[expose] public section

/-! ## The call -/

/-- At the head: region `0` the frame (RSP its offset `8`). -/
def tcS : SState := initRo [] [616] [(.rsp, .ptr 0 8)] [] [] []

/-- **The state at the call**: the callee-saved registers kept, the return address alone written. -/
def tcGood (S : SState) : Bool :=
  decide (S.reg .rsp = some (.ptr 0 0)) && decide (S.reg .rdi = some (.label inTaskTlsIndexLabel)) &&
    Open.callee.all (fun r => decide (S.reg r = some (.reg r))) &&
    ProverX64V3Clmul.Trace.writesIn [0] S && keepsOff 0 616 [(0, 8)] S.mem

/-- The walk's memory at the head, the call's return at `ret`. -/
def tcEnv [Host] (k ret : Nat) (B : BitVec 64) (d : MachineData) : Env :=
  { Env.ofMachine d [(B, 616)] (fun _ => 0) (Host.addrOf (k + ret)).toBitVec with roRegions := [] }

/-- **At the call's entry**, `B` the frame's base: the return address, the arguments, the callee-saved registers. -/
structure TlsAt [Host] (k ret : Nat) (B : BitVec 64) (d : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! "__tls_get_addr@PLT"
  ret : retOf st.data = Host.addrOf (k + ret)
  rsp : rspOf st.data = B
  rdi : reg st.data .rdi = addrOf inTaskTlsIndexLabel
  regs : ∀ r ∈ Open.callee, reg st.data r = reg d r
  df : st.data.df = d.df
  kept : Kept d.dmem st.data.dmem
  mem : SameOutside d.dmem st.data.dmem (InRange B 8)

sym_walk wCallBr1 := run code jtD [] 1386 tcS

/-! ## The flag -/

/-- After the call: region `0` the frame, `1` `TOPOLOGY`'s 20 bytes (read-only), `2` the `IN_TASK` byte. RAX is the
thread's block. -/
def fgS : SState :=
  initRo [1] [616, 20, 1] [(.rsp, .ptr 0 8), (.rax, .var 47)] [(topologyLabel, 1)] []
    [(.bin .add .W64 (.var 47) (.label inTaskDtpoffLabel), 2, 0)]

/-- `IN_TASK`'s address. -/
def itaS : Sym := .bin .add .W64 (.var 47) (.label inTaskDtpoffLabel)

/-- The number of threads. -/
def thrS : Sym := .bin .add .W64 (.load 1 8 8) (.load 1 0 8)

/-- At most one thread. -/
def soloB : SBool := .or (.cmp .ult .W64 thrS (.lit 1)) (.cmp .eq .W64 thrS (.lit 1))

/-- The two stops' conditions: `IN_TASK` was set, `TOPOLOGY` is not in place. -/
def fgBad : List (SBool × Bool) :=
  [(.not (.cmp .eq .W8 (.load 2 0 1) (.lit 0)), true),
    (.not (.cmp .eq .W32 (.bin .and .W32 (.load 1 16 4) (.load 1 16 4)) (.lit 0)), true)]

/-- The walk's memory after the call, `tb` the thread's block, `it` `IN_TASK`'s byte. -/
def fgEnv [Kraken.Labels] (B it tb : BitVec 64) (d : MachineData) : Env :=
  { Env.ofMachine d [(B, 616), (addrOf topologyLabel, 20), (it, 1)] (fun _ => tb) with roRegions := [1] }

/-- At most one task of `br1`. -/
def oneBr1 : SBool := .cmp .ult .W64 (.reg .r12) (.lit 2)

/-- **The leaves of `br1`'s walk**: to the pool with two tasks and two threads or more, else to the inline path;
`IN_TASK` is set and its address is in RBX. -/
def br1Good (lf : Leaf) : Bool :=
  ((decide (lf.stop = .at 1402) && decide ((oneBr1, false) ∈ lf.conds) && decide ((soloB, false) ∈ lf.conds)) ||
      (decide (lf.stop = .at 1518) && (decide ((oneBr1, true) ∈ lf.conds) || decide ((soloB, true) ∈ lf.conds)))) &&
    decide (lf.S.reg .rsp = some (.ptr 0 8)) && decide (lf.S.reg .rbx = some itaS) &&
    [Reg64.rbp, .r12, .r13, .r14, .r15].all (fun r => decide (lf.S.reg r = some (.reg r))) &&
    ProverX64V3Clmul.Trace.writesIn [2] lf.S && wroteAt 2 0 1 (.lit 1) lf.S.mem

sym_walk wFlagBr1 := run code jtD [1402, 1518, 1594, 1602] 1388 fgS

/-- **After the flag**: `IN_TASK`'s byte, at `it`, is `1`, and nothing else has changed; the registers `rs` are as
before. -/
structure FlagAt (B it : BitVec 64) (rs : List Reg64) (d d' : MachineData) : Prop where
  rsp : rspOf d' = B + 8#64
  regs : ∀ r ∈ rs, reg d' r = reg d r
  df : d'.df = d.df
  kept : Kept d.dmem d'.dmem
  mem : SameOutside d.dmem d'.dmem (InRange it 1)
  set : d'.dmem.get? it = some 1

end

public section

section
variable [Host] {k : Nat} {B : BitVec 64}

/-- What a state at the call says of the machine. -/
theorem tlsAt_of {ret : Nat} {S : SState} {st st' : MachineState} (hg : tcGood S = true)
    (hwf : (tcEnv k ret B st.data).WFRo) (hm : Match (tcEnv k ret B st.data) S st'.data)
    (hpc : Stop.Ok (tcEnv k ret B st.data) k st' (.call "__tls_get_addr@PLT" ret)) : TlsAt k ret B st.data st' := by
  simp only [tcGood, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨g1, g2⟩, g3⟩, hwi⟩, hkp⟩ := hg
  have hb0 : (tcEnv k ret B st.data).regions[0]? = some (B, 616) := rfl
  refine ⟨hpc.1, hpc.2, (hm.regs .rsp _ g1).trans (ProverX64V3Clmul.Trace.add_ofInt_zero _), hm.regs .rdi _ g2,
    fun r hr => hm.regs r _ (of_decide_eq_true (List.all_eq_true.mp g3 r hr)), hm.df,
    fun q hq => hm.kept_ro hwf q hq, fun q hq => ?_⟩
  by_cases hin : InRange B 616 q
  · obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange (hwf.noWrap 0 B 616 hb0) hin
    have h := hm.mem 0 B 616 hb0 i hi
    unfold memByte at h
    rw [ProverX64V3Clmul.Runtime.keepsOff_none hkp hi fun ab hab => by
      obtain rfl := List.mem_singleton.mp hab
      exact fun hx => hq (ProverX64V3Clmul.Runtime.inRange_add (by decide) hx.2)] at h
    exact h
  · refine ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf hwi fun r hr b sz hb hin' => ?_
    obtain rfl := List.mem_singleton.mp hr
    rw [hb0] at hb
    cases hb
    exact hin hin'

/-- The machine at the head, in the walk's terms. -/
theorem tc_match {ret : Nat} {d : MachineData} (hsp : rspOf d = B + 8#64) : Match (tcEnv k ret B d) tcS d := by
  refine match_ofMachine_ro ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
  show reg d .rsp = B + BitVec.ofInt 64 8
  exact hsp

/-- **`br1`'s call of `__tls_get_addr`**, `B` the frame's base. -/
theorem br1_call (hk : NativeRustcX64.Placed code k) {st : MachineState} (hwf : (tcEnv k 1388 B st.data).WFRo)
    (hpc : st.pc = Host.addrOf (k + 1386)) (hsp : rspOf st.data = B + 8#64) :
    Eventually (step1 Host.exe) (TlsAt k 1388 B st.data) st :=
  walk_then hk wCallBr1 hwf ⟨rfl, trivial⟩ hpc (tc_match hsp)
    ⟨fun _ ⟨hm, _, hpc'⟩ => .done _ (tlsAt_of (by decide +kernel) hwf hm hpc'), trivial⟩

/-- **A walk after the call**, `it` `IN_TASK`'s byte, which is `0`: it ends at a good leaf, whose conditions hold; the
one on the threads says if there is one thread only. -/
theorem flag_run (hk : NativeRustcX64.Placed code k) {cuts : List Nat} {start : Nat} {S0 : SState}
    {good : Leaf → Bool} {lv : List Leaf} (hwk : run code jtD cuts start S0 = some lv)
    (hok : ProverX64V3Clmul.DispKit.leavesOk good fgBad lv = true) {st : MachineState} {it tb : BitVec 64}
    {T : Nat} (hwf : (fgEnv B it tb st.data).WFRo) (hpc : st.pc = Host.addrOf (k + start))
    (hm0 : Match (fgEnv B it tb st.data) S0 st.data)
    (h0 : st.data.dmem.get? it = some 0) (ht : TopologyAt T st.data.dmem) (hT : T < 2 ^ 60) :
    Eventually (step1 Host.exe) (fun s => ∃ lf, good lf = true ∧ Match (fgEnv B it tb st.data) lf.S s.data ∧
      Stop.Ok (fgEnv B it tb st.data) k s lf.stop ∧
      (∀ x b, (x, b) ∈ lf.conds → x.eval (fgEnv B it tb st.data) = b) ∧
      ∀ b, (soloB, b) ∈ lf.conds → decide (T = 1) = b) st := by
  obtain ⟨perf, eff, t0, t8, t16, rfl, t1⟩ := ht
  generalize hE : fgEnv B it tb st.data = E at hwf hm0 ⊢
  have hb1 : E.base 1 = addrOf topologyLabel := by rw [← hE]; rfl
  have hmem : E.mem0 = st.data.dmem := by rw [← hE]; rfl
  have ld : ∀ {o m v : Nat}, WordAt st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 o) m v →
      E.load 1 o m = BitVec.ofNat 64 v := fun hw =>
    ProverX64V3Clmul.Trace.eval_load (by rw [hmem, hb1]; exact hw)
  have l0 : E.load 1 0 8 = BitVec.ofNat 64 perf := ld (by
    rw [show addrOf topologyLabel + BitVec.ofNat 64 0 = addrOf topologyLabel from BitVec.add_zero _]
    exact t0)
  have l8 : E.load 1 8 8 = BitVec.ofNat 64 eff := ld t8
  have l16 : E.load 1 16 4 = BitVec.ofNat 64 0 := ld t16
  have li : E.load 2 0 1 = BitVec.ofNat 64 0 := by
    rw [← hE]
    exact ProverX64V3Clmul.Ntt.HandOver.load_byte (v := 0) (env := fgEnv B it tb st.data) (r := 2) (fun i hi => by
      obtain rfl : i = 0 := by simpa using hi
      rw [show ∀ a : BitVec 64, a + BitVec.ofNat 64 0 = a from BitVec.add_zero]
      exact h0) (by decide)
  have eT : thrS.eval E = BitVec.ofNat 64 (perf + eff) := by
    show BinOp.apply .add .W64 (E.load 1 8 8) (E.load 1 0 8) = _
    rw [l0, l8, ProverAsm.Commit.X64.Keep.add_nat, Nat.add_comm]
  have eSolo : soloB.eval E = decide (perf + eff = 1) := by
    show (CmpOp.apply .ult .W64 (thrS.eval E) (BitVec.ofNat 64 1) ||
      CmpOp.apply .eq .W64 (thrS.eval E) (BitVec.ofNat 64 1)) = _
    rw [eT, ProverAsm.Commit.X64.Keep.ult_nat (by omega) (by decide),
      ProverAsm.Commit.X64.Keep.eq_nat (by omega) (by decide), decide_eq_false (by omega), Bool.false_or]
  have ebad : ∀ x ∈ fgBad, x.1.eval E = !x.2 := by
    intro x hx
    simp only [fgBad, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · show (!CmpOp.apply .eq .W8 (E.load 2 0 1) (BitVec.ofNat 64 0)) = false
      rw [li]
      rfl
    · show (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (E.load 1 16 4) (E.load 1 16 4)) (BitVec.ofNat 64 0)) = false
      rw [l16]
      rfl
  refine walk_cases hk hwk hwf (ProverX64V3Clmul.DispKit.leavesOk_retOk hok) hpc hm0 fun lf hlf s h' => ?_
  obtain ⟨hm, hcs, hpc'⟩ := h'
  refine .done _ ⟨lf, ProverX64V3Clmul.DispKit.leaf_good hok ebad hlf hcs, hm, hpc', fun x b hb => mem_of_allOf hcs hb,
    fun b hb => ?_⟩
  rw [← eSolo]
  exact mem_of_allOf hcs hb

/-- The writes of a flag walk: `IN_TASK`'s byte alone, which is `1`. -/
theorem flag_mem {it tb : BitVec 64} {d d' : MachineData} {S : SState} (hwf : (fgEnv B it tb d).WFRo)
    (hm : Match (fgEnv B it tb d) S d') (hw : ProverX64V3Clmul.Trace.writesIn [2] S = true)
    (h1 : wroteAt 2 0 1 (.lit 1) S.mem = true) :
    Kept d.dmem d'.dmem ∧ SameOutside d.dmem d'.dmem (InRange it 1) ∧ d'.dmem.get? it = some 1 := by
  have hr2 : (fgEnv B it tb d).regions[2]? = some (it, 1) := rfl
  refine ⟨fun q hq => hm.kept_ro hwf q hq, fun q hq => ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf hw
      fun r hr b sz hb hin' => ?_, ?_⟩
  · obtain rfl := List.mem_singleton.mp hr
    rw [hr2] at hb
    cases hb
    exact hq hin'
  · have h := hm.mem 2 it 1 hr2 0 (by decide)
    unfold memByte at h
    have hf := ProverX64V3Clmul.Runtime.wroteAt_get h1 0 (by decide)
    rw [Nat.add_zero] at hf
    rw [hf, show it + BitVec.ofNat 64 0 = it from BitVec.add_zero _] at h
    exact h.trans (congrArg some (show NativeRustcX64.Sym.byteOf (BitVec.ofNat 64 1) 0 = 1 by decide))

/-- **From the return of the call to `br1`'s dispatch**, `it` `IN_TASK`'s byte, which is `0`: at 1402 with two tasks and
two threads or more, else at the inline path (1518). -/
theorem br1_flag (hk : NativeRustcX64.Placed code k) {st : MachineState} {it tb : BitVec 64}
    {T : Nat} (hwf : (fgEnv B it tb st.data).WFRo) (hpc : st.pc = Host.addrOf (k + 1388))
    (hsp : rspOf st.data = B + 8#64) (hax : reg st.data .rax = tb) (he : it = tb + addrOf inTaskDtpoffLabel)
    (h0 : st.data.dmem.get? it = some 0) (ht : TopologyAt T st.data.dmem) (hT : T < 2 ^ 60) :
    Eventually (step1 Host.exe) (fun s => FlagAt B it [.rbp, .r12, .r13, .r14, .r15] st.data s.data ∧
      reg s.data .rbx = it ∧
      ((s.pc = Host.addrOf (k + 1402) ∧ 2 ≤ (reg st.data .r12).toNat ∧ 2 ≤ T) ∨
        (s.pc = Host.addrOf (k + 1518) ∧ ((reg st.data .r12).toNat < 2 ∨ T = 1)))) st := by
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
  have eOne : oneBr1.eval (fgEnv B it tb st.data) = decide ((reg st.data .r12).toNat < 2) := by
    show CmpOp.apply .ult .W64 (reg st.data .r12) (BitVec.ofNat 64 2) = _
    rw [cmp_ult]
    rfl
  refine (flag_run hk wFlagBr1 (good := br1Good) (by decide +kernel) hwf hpc hm0 h0 ht hT).mono fun s h' => ?_
  obtain ⟨lf, hg, hm, hpc', c1, c2⟩ := h'
  simp only [br1Good, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨hst, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩ := hg
  obtain ⟨m1, m2, m3⟩ := flag_mem hwf hm g4 g5
  refine ⟨⟨hm.regs .rsp _ g1, fun r hr => hm.regs r _ (of_decide_eq_true (List.all_eq_true.mp g3 r hr)), hm.df, m1, m2,
    m3⟩, (hm.regs .rbx _ g2).trans he.symm, ?_⟩
  rcases hst with ⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2⟩
  · rw [h1] at hpc'
    exact .inl ⟨hpc', Nat.le_of_not_lt (of_decide_eq_false (eOne ▸ c1 _ _ h2)), by
      have := of_decide_eq_false (c2 _ h3)
      omega⟩
  · rw [h1] at hpc'
    exact .inr ⟨hpc', h2.imp (fun h2 => of_decide_eq_true (eOne ▸ c1 _ _ h2)) fun h2 => of_decide_eq_true (c2 _ h2)⟩

end

end

#guard_axioms br1_call
#guard_axioms br1_flag

end ProverX64V3Clmul.Ntt.RowsDisp
