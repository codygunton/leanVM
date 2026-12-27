module

public import ProverX64V3Clmul.Ntt.Transform.HaSet
public import ProverX64V3Clmul.Ntt.Transform.HaJoin
public meta import ProverX64V3Clmul.Ntt.Transform.PoJoin
public meta import ProverX64V3Clmul.Ntt.Transform.HaSetWalk
import ProverAsm.Heavy

/-!
# `transform`'s deep pass: the code around its job

- `deep_call`: the call of `__tls_get_addr` for `IN_TASK` (1021), its return address in the frame.
- `deep_flag`: from the return of `__tls_get_addr` (1022) to the dispatch (1036) with two tasks and two threads or more,
  else to the inline call (1149). `IN_TASK` is set, and its address is in RBX.
- `deep_join`: from the end of the wait (1097) to the job's end (1156), the pool's locks released.
- `deep_skip`: from the job's end (1156) to `transform`'s return code (1418). `IN_TASK` is cleared. The deep pass handed
  the rows over, so the code does not call `hand_over`.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Runtime (keepsOff wroteAt)

set_option Elab.async false

@[expose] public section

/-- At 1021: region `0` the frame (RSP its offset `8`), RDI the `tls_index`. -/
def dcS : SState := initRo [] [632] [(.rsp, .ptr 0 8), (.rdi, .label inTaskTlsIndexLabel)] [] [] []

sym_walk wCallD := run AdditiveNttF64Transform.code jt [] 1021 dcS

/-- **The state at the call**: the registers kept, the return address alone written. -/
def dcGood (S : SState) : Bool :=
  decide (S.reg .rsp = some (.ptr 0 0)) && decide (S.reg .rdi = some (.label inTaskTlsIndexLabel)) &&
    decide (S.reg .rbp = some (.reg .rbp)) && decide (S.reg .r14 = some (.reg .r14)) &&
    ProverX64V3Clmul.Trace.writesIn [0] S && keepsOff 0 632 [(0, 8)] S.mem

/-- The walk's memory at 1021. -/
def dcEnv [Host] (k : Nat) (B : BitVec 64) (d : MachineData) : Env :=
  { Env.ofMachine d [(B, 632)] (fun _ => 0) (Host.addrOf (k + 1022)).toBitVec with roRegions := [] }

sym_walk wFlagD := run AdditiveNttF64Transform.code jt [1036, 1149, 1497, 1617] 1022 hfS

/-- **The walk's leaves**: to the pool with two tasks and two threads or more, else to the inline call; `IN_TASK` set
and its address in RBX. -/
def dfGood (lf : Leaf) : Bool :=
  ((decide (lf.stop = .at 1036) && decide ((oneB, false) ∈ lf.conds) && decide ((soloB, false) ∈ lf.conds)) ||
      (decide (lf.stop = .at 1149) && (decide ((oneB, true) ∈ lf.conds) || decide ((soloB, true) ∈ lf.conds)))) &&
    decide (lf.S.reg .rsp = some (.ptr 0 8)) && decide (lf.S.reg .rbp = some (.reg .rbp)) &&
    decide (lf.S.reg .r14 = some (.reg .r14)) && decide (lf.S.reg .rbx = some itaS) &&
    ProverX64V3Clmul.Trace.writesIn [2] lf.S && wroteAt 2 0 1 (.lit 1) lf.S.mem

/-- The release's cuts: the job's end, the payload's path (1144) and the other slow paths. -/
def djCuts : List Nat := [1144, 1156, 1807, 1814, 1820, 1830, 1842, 1878, 1886]

sym_walk wJoinD := run AdditiveNttF64Transform.code jt djCuts 1097 (joinS .rbx (.load 0 16 8))

/-- At the job's end: region `0` the frame (RSP its offset `8`), `1` the `IN_TASK` byte, in RBX. -/
def deS : SState := initRo [] [632, 1] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)] [] [] []

sym_walk wSkipD := run AdditiveNttF64Transform.code jt [1165, 1418] 1156 deS

/-- The ways to `hand_over`: `deep_start = 0`, or no layer is left. -/
def deBad : List (SBool × Bool) :=
  [(.cmp .eq .W64 (.bin .and .W64 (.load 0 64 8) (.load 0 64 8)) (.lit 0), true),
    (.and (.not (.cmp .ult .W64 (.load 0 32 8) (.load 0 64 8))) (.not (.cmp .eq .W64 (.load 0 32 8) (.load 0 64 8))),
      false)]

/-- **The walk's leaf** at 1418: `deep_start` in RDX, `IN_TASK` cleared. -/
def deGood (lf : Leaf) : Bool :=
  decide (lf.stop = .at 1418) && decide (lf.S.reg .rsp = some (.ptr 0 8)) &&
    decide (lf.S.reg .rbp = some (.reg .rbp)) && decide (lf.S.reg .rdx = some (.load 0 64 8)) &&
    ProverX64V3Clmul.Trace.writesIn [1] lf.S && wroteAt 1 0 1 (.lit 0) lf.S.mem

end

public section

section
variable [Host] {k : Nat} {B : BitVec 64}

/-- **The call of `__tls_get_addr` at 1021**, `B` the frame's base. -/
theorem deep_call (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) {st : MachineState}
    (hwf : (dcEnv k B st.data).WFRo) (hpc : st.pc = Host.addrOf (k + 1021)) (hsp : rspOf st.data = B + 8#64)
    (hdi : reg st.data .rdi = addrOf inTaskTlsIndexLabel) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = Kraken.label! "__tls_get_addr@PLT" ∧
      retOf st'.data = Host.addrOf (k + 1022) ∧ rspOf st'.data = B ∧
      reg st'.data .rdi = addrOf inTaskTlsIndexLabel ∧ reg st'.data .rbp = reg st.data .rbp ∧
      reg st'.data .r14 = reg st.data .r14 ∧ st'.data.df = st.data.df ∧ Kept st.data.dmem st'.data.dmem ∧
      SameOutside st.data.dmem st'.data.dmem (InRange B 8)) st := by
  have hm0 : Match (dcEnv k B st.data) dcS st.data := by
    refine match_ofMachine_ro ⟨rfl, trivial⟩ ⟨?_, hdi, trivial⟩ trivial trivial trivial
    show reg st.data .rsp = B + BitVec.ofInt 64 8
    exact hsp
  have hg : dcGood wCallD.S0 = true := by decide +kernel
  simp only [dcGood, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, hwi⟩, hkp⟩ := hg
  refine walk_then hk wCallD hwf ⟨rfl, trivial⟩ hpc hm0 ⟨fun st' ⟨hm, _, hpc'⟩ => ?_, trivial⟩
  have hb0 : (dcEnv k B st.data).regions[0]? = some (B, 632) := rfl
  refine .done _ ⟨hpc'.1, hpc'.2, (hm.regs .rsp _ g1).trans ?_, hm.regs .rdi _ g2, hm.regs .rbp _ g3, hm.regs .r14 _ g4,
    hm.df, fun q hq => hm.kept_ro hwf q hq, fun q hq => ?_⟩
  · show B + BitVec.ofInt 64 0 = B
    exact ProverX64V3Clmul.Trace.add_ofInt_zero _
  · by_cases hin : InRange B 632 q
    · obtain ⟨i, hi, rfl⟩ := Fragment.off_of_inRange (hwf.noWrap 0 B 632 hb0) hin
      have h := hm.mem 0 B 632 hb0 i hi
      unfold memByte at h
      rw [ProverX64V3Clmul.Runtime.keepsOff_none hkp hi fun ab hab => by
        obtain rfl := List.mem_singleton.mp hab
        exact fun hx => hq (ProverX64V3Clmul.Runtime.inRange_add (by decide) hx.2)] at h
      exact h
    · refine ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf hwi fun r hr b sz hb hin' => ?_
      obtain rfl := List.mem_singleton.mp hr
      rw [hb0] at hb; cases hb; exact hin hin'

/-- **From the return of the call to the dispatch**, `it` `IN_TASK`'s byte, which is `0`: at 1036 with two tasks and two
threads or more, else at the inline call (1149). -/
theorem deep_flag (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) {st : MachineState} {it tb : BitVec 64}
    {T : Nat} (hwf : (hfEnv B it tb st.data).WFRo) (hpc : st.pc = Host.addrOf (k + 1022))
    (hsp : rspOf st.data = B + 8#64) (hax : reg st.data .rax = tb) (he : it = tb + addrOf inTaskDtpoffLabel)
    (h0 : st.data.dmem.get? it = some 0) (ht : TopologyAt T st.data.dmem) (hT : T < 2 ^ 60) :
    Eventually (step1 Host.exe) (fun st' => (rspOf st'.data = B + 8#64 ∧ reg st'.data .rbp = reg st.data .rbp ∧
        reg st'.data .r14 = reg st.data .r14 ∧ reg st'.data .rbx = it ∧ st'.data.df = st.data.df ∧
        Kept st.data.dmem st'.data.dmem ∧ SameOutside st.data.dmem st'.data.dmem (InRange it 1) ∧
        st'.data.dmem.get? it = some 1) ∧
      ((st'.pc = Host.addrOf (k + 1036) ∧ 2 ≤ (reg st.data .r14).toNat ∧ 2 ≤ T) ∨
        (st'.pc = Host.addrOf (k + 1149) ∧ ((reg st.data .r14).toNat < 2 ∨ T = 1)))) st := by
  have hr2 : (hfEnv B it tb st.data).regions[2]? = some (it, 1) := rfl
  have hT0 : 1 ≤ T := by
    obtain ⟨_, _, -, -, -, rfl, h1⟩ := ht
    exact h1
  refine (flag_run hk wFlagD (good := dfGood) (by decide +kernel) hwf hpc hsp hax he h0 ht hT).mono fun s h' => ?_
  obtain ⟨lf, hg, hm, hpc', c1, c2⟩ := h'
  simp only [dfGood, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨⟨hst, g1⟩, g2⟩, g3⟩, g4⟩, g5⟩, g6⟩ := hg
  refine ⟨⟨hm.regs .rsp _ g1, hm.regs .rbp _ g2, hm.regs .r14 _ g3, (hm.regs .rbx _ g4).trans he.symm, hm.df,
    fun q hq => hm.kept_ro hwf q hq, fun q hq => ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf g5
      fun r hr b sz hb hin' => ?_, ?_⟩, ?_⟩
  · obtain rfl := List.mem_singleton.mp hr
    rw [hr2] at hb; cases hb; exact hq hin'
  · have h := hm.mem 2 it 1 hr2 0 (by decide)
    unfold memByte at h
    have hf := ProverX64V3Clmul.Runtime.wroteAt_get g6 0 (by decide)
    rw [Nat.add_zero] at hf
    rw [hf, show it + BitVec.ofNat 64 0 = it from BitVec.add_zero _] at h
    exact h.trans (congrArg some (show NativeRustcX64.Sym.byteOf (BitVec.ofNat 64 1) 0 = 1 by decide))
  · rcases hst with ⟨⟨h1, h2⟩, h3⟩ | ⟨h1, h2⟩
    · rw [h1] at hpc'
      exact .inl ⟨hpc', Nat.le_of_not_lt (of_decide_eq_false (c1 _ h2)), by
        have := of_decide_eq_false (c2 _ h3)
        have := hT0
        omega⟩
    · rw [h1] at hpc'
      exact .inr ⟨hpc', h2.imp (fun h2 => of_decide_eq_true (c1 _ h2)) fun h2 => of_decide_eq_true (c2 _ h2)⟩

/-- **The release of the pool's locks after the deep pass**, `B` the frame's base, `it` `IN_TASK`'s byte: at the job's
end RBX is its address. -/
theorem deep_join (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) {st : MachineState} {p it : BitVec 64}
    (hwf : (poEnv B p st.data).WFRo) (hpc : st.pc = Host.addrOf (k + 1097)) (hsp : rspOf st.data = B + 8#64)
    (hbx : reg st.data .rbx = p) (hit : WordAt st.data.dmem (B + BitVec.ofNat 64 8) 8 it.toNat)
    (hlk : WordAt st.data.dmem (B + BitVec.ofNat 64 16) 8 (p + BitVec.ofNat 64 poolDispatchLock).toNat)
    (h : WaitEnd p st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + 1156) ∧ rspOf st'.data = B + 8#64 ∧
      st'.data.df = st.data.df ∧ reg st'.data .rbp = reg st.data .rbp ∧ reg st'.data .rbx = it ∧
      Released p st.data.dmem st'.data.dmem) st := by
  have load : ∀ {o : Nat} {v : BitVec 64}, WordAt st.data.dmem (B + BitVec.ofNat 64 o) 8 v.toNat →
      (poEnv B p st.data).load 0 o 8 = v := fun {o v} hw => by
    rw [ProverX64V3Clmul.Trace.eval_load (env := poEnv B p st.data) (r := 0) (off := o) hw,
      ProverX64V3Clmul.Trace.ofNat_toNat']
  refine (join_run (rv := [(.rbp, .reg .rbp), (.rbx, .load 0 8 8)]) (stop := 1156) hk wJoinD (by decide +kernel) hwf hpc
    hsp hbx (load hlk) h).mono fun st' ⟨h1, h2, h3, h4, h5⟩ => ⟨h1, h2, h3, h4 _ List.mem_cons_self,
      (h4 _ (List.mem_cons_of_mem _ List.mem_cons_self)).trans (load hit), h5⟩

/-- **From the job's end to 1418**, `it` `IN_TASK`'s byte, after a deep pass (`0 < deep_start < N`): it is cleared, and
RDX is `deep_start`. -/
theorem deep_skip (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) {st : MachineState} {it : BitVec 64}
    {n v : Nat} (hwf : (clearEnv B it st.data).WFRo) (hpc : st.pc = Host.addrOf (k + 1156))
    (hsp : rspOf st.data = B + 8#64) (hbx : reg st.data .rbx = it)
    (hN : WordAt st.data.dmem (B + BitVec.ofNat 64 32) 8 n) (hdx : WordAt st.data.dmem (B + BitVec.ofNat 64 64) 8 v)
    (h64 : n < 2 ^ 64) (h0 : 0 < v) (hlt : v < n) :
    Eventually (step1 Host.exe) (fun st' => st'.pc = Host.addrOf (k + 1418) ∧ rspOf st'.data = B + 8#64 ∧
      st'.data.df = st.data.df ∧ reg st'.data .rbp = reg st.data .rbp ∧ reg st'.data .rdx = BitVec.ofNat 64 v ∧
      Kept st.data.dmem st'.data.dmem ∧ SameOutside st.data.dmem st'.data.dmem (InRange it 1) ∧
      st'.data.dmem.get? it = some 0) st := by
  have hm0 : Match (clearEnv B it st.data) deS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial trivial
    · show reg st.data .rsp = B + BitVec.ofInt 64 8
      exact hsp
    · show reg st.data .rbx = it + BitVec.ofInt 64 0
      rw [hbx, ProverX64V3Clmul.Trace.add_ofInt_zero]
  have l32 : (clearEnv B it st.data).load 0 32 8 = BitVec.ofNat 64 n := ProverX64V3Clmul.Trace.eval_load hN
  have l64 : (clearEnv B it st.data).load 0 64 8 = BitVec.ofNat 64 v := ProverX64V3Clmul.Trace.eval_load hdx
  have ebad : ∀ x ∈ deBad, x.1.eval (clearEnv B it st.data) = !x.2 := by
    intro x hx
    simp only [deBad, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((clearEnv B it st.data).load 0 64 8)
        ((clearEnv B it st.data).load 0 64 8)) (BitVec.ofNat 64 0) = false
      rw [l64, cmp_eq_nat]
      simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hlt h64)]
      exact decide_eq_false (Nat.pos_iff_ne_zero.mp h0)
    · show (!CmpOp.apply .ult .W64 ((clearEnv B it st.data).load 0 32 8) ((clearEnv B it st.data).load 0 64 8) &&
        !CmpOp.apply .eq .W64 ((clearEnv B it st.data).load 0 32 8) ((clearEnv B it st.data).load 0 64 8)) = true
      rw [l32, l64, cmp_ult, cmp_eq_nat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h64,
        Nat.mod_eq_of_lt (Nat.lt_trans hlt h64), decide_eq_false (Nat.lt_asymm hlt),
        decide_eq_false (Nat.ne_of_gt hlt)]
      rfl
  obtain ⟨lv, hw, hok⟩ : ∃ lv, run AdditiveNttF64Transform.code jt [1165, 1418] 1156 deS = some lv ∧
      ProverX64V3Clmul.DispKit.leavesOk deGood deBad lv = true := ⟨_, wSkipD, by decide +kernel⟩
  refine walk_cases hk hw hwf (ProverX64V3Clmul.DispKit.leavesOk_retOk hok) hpc hm0 fun lf hlf st' h' => ?_
  obtain ⟨hm, hcs, hpc'⟩ := h'
  have hg := ProverX64V3Clmul.DispKit.leaf_good hok ebad hlf hcs
  simp only [deGood, Bool.and_eq_true, decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨⟨hstop, g1⟩, g2⟩, g3⟩, hwi⟩, w1⟩ := hg
  rw [hstop] at hpc'
  have hb1 : (clearEnv B it st.data).regions[1]? = some (it, 1) := rfl
  refine .done _ ⟨hpc', hm.regs .rsp _ g1, hm.df, hm.regs .rbp _ g2, (hm.regs .rdx _ g3).trans l64,
    fun q hq => hm.kept_ro hwf q hq, fun q hq => ProverX64V3Clmul.Trace.get?_of_unwritten hm hwf hwi
      fun r hr b sz hb hin' => ?_, ?_⟩
  · obtain rfl := List.mem_singleton.mp hr
    rw [hb1] at hb; cases hb; exact hq hin'
  · have h := hm.mem 1 it 1 hb1 0 (by decide)
    unfold memByte at h
    have hf := ProverX64V3Clmul.Runtime.wroteAt_get w1 0 (by decide)
    rw [Nat.add_zero] at hf
    rw [hf, show it + BitVec.ofNat 64 0 = it from BitVec.add_zero _] at h
    exact h.trans (congrArg some (show NativeRustcX64.Sym.byteOf (BitVec.ofNat 64 0) 0 = 0 by decide))

end

end

#guard_axioms deep_call
#guard_axioms deep_flag
#guard_axioms deep_join
#guard_axioms deep_skip

end ProverX64V3Clmul.Ntt.Transform
