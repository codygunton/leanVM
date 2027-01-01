module

public import ProverX64V3Clmul.Execute.ExecOnce.PlanJob.Enter
public meta import ProverX64V3Clmul.Execute.ExecOnce.Disp
import ProverX64V3Clmul.Execute.ExecOnce.DispHead
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the walks of `Plan::new`'s inline path (371) and of the clear (378)

- `inl_walk`: with no task to the clear, memory as it was; else at the closure's entry on all tasks, the return address at the frame's base;
- `clear_walk`: `IN_TASK` cleared, to 381.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce.PlanJob

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverX64V3Clmul.DispKit
open ProverX64V3Clmul.Runtime (wroteAt wroteAt_get)
open ProverX64V3Clmul.Pool.GPowers (keepsAll reg_of_keepsAll)
open ProverX64V3Clmul.Trace (writesIn get?_of_unwritten eval_load)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.ExecOnce.Disp (eoK eoI lvOf)

@[expose] public section

/-- **At the closure's entry on the caller's thread**, on all `n` tasks, from the state `s0` at the inline path's head. -/
structure AtOne [Host] (k : Nat) (B : BitVec 64) (n : Nat) (s0 : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Kraken.label! ProverX64V3Clmul.Execute.ExecutePlanClosure0.entryLabel
  rsp : rspOf st.data = B + 8#64
  ret : retOf st.data = Host.addrOf (k + 378)
  rdi : reg st.data .rdi = B + BitVec.ofNat 64 608
  rsi : reg st.data .rsi = 0#64
  rdx : reg st.data .rdx = BitVec.ofNat 64 n
  pos : 0 < n
  df : st.data.df = false
  kept : Kept s0.dmem st.data.dmem
  same : SameOutside s0.dmem st.data.dmem (InRange (B + 8#64) 8)
  regs : ∀ x ∈ ([.rbx, .rbp, .r13] : List Reg64), reg st.data x = reg s0 x

/-- **The clear's leaves**: `IN_TASK`'s byte `0`, nothing else written, RBX, RBP and R13 kept. -/
def clearOk (lv : List Leaf) : Bool :=
  lv.all fun lf ↦ decide (lf.stop = .at 381) && decide (lf.S.reg .rsp = some (.ptr 0 16)) && wroteAt 1 0 1 (.lit 0) lf.S.mem && writesIn [1] lf.S &&
    keepsAll lf.S [.rbx, .rbp, .r13]

set_option Elab.async false in
sym_walk dClear := run code jt (Disp.dCuts [378, 381]) 378 (clrS eoK [])

end

public section

theorem ok_dClear : clearOk (lvOf (run code jt (Disp.dCuts [378, 381]) 378 (clrS eoK []))) = true := by
  rw [dClear]; decide +kernel

variable [Host] {k n : Nat} {B it : BitVec 64} {st : MachineState}

/-- **The inline path.** -/
theorem inl_walk (hp : Placed code k) (hnw : NoWrap B 2912) (hmap : Mapped st.data.dmem B 2912) (hpc : st.pc = Host.addrOf (k + 371))
    (hrsp : rspOf st.data = B + 16#64) (hdf : st.data.df = false) (hrbx : reg st.data .rbx = BitVec.ofNat 64 n)
    (hflag : ((reg st.data .r14).toNat % 256 = 0) = ¬ n = 0) :
    Eventually (step1 Host.exe) (fun st' ↦ AtOne k B n st.data st' ∨ n = 0 ∧ st'.pc = Host.addrOf (k + 378) ∧ rspOf st'.data = B + 16#64 ∧
      st'.data.df = false ∧ st'.data.dmem = st.data.dmem ∧ ∀ x ∈ ([.rbx, .rbp, .r13] : List Reg64), reg st'.data x = reg st.data x) st := by
  let env : Env := Env.ofMachine st.data [(B, 2912)] (fun _ ↦ 0) (Host.addrOf (k + 378)).toBitVec
  have hwf : env.WFRo := (Env.wf_of (env := env) ⟨⟨hmap, hnw⟩, trivial⟩ (List.pairwise_singleton _ _)).toWFRo
  have hm0 : Match env (inlS 2912) st.data := match_ofMachine ⟨rfl, trivial⟩ ⟨by
    show reg st.data .rsp = B + BitVec.ofInt 64 16
    exact hrsp, trivial⟩ trivial trivial trivial
  have hb0 : env.regions[0]? = some (B, 2912) := rfl
  have hcZ : eoK.cI.eval env = decide (n = 0) := by
    show (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (reg st.data .r14) (reg st.data .r14)) (BitVec.ofNat 64 0)) = _
    rw [eq8_and_self]
    by_cases h0 : n = 0
    · rw [decide_eq_false (by rw [hflag]; exact fun h ↦ h h0), decide_eq_true h0]
      rfl
    · rw [decide_eq_true (by rw [hflag]; exact h0), decide_eq_false h0]
      rfl
  have hok := eoI.okI
  refine walk_cases hp eoI.wI hwf (fun lf hlf ↦ ?_) hpc hm0 fun lf hlf st' h' ↦ ?_
  · have := List.all_eq_true.mp hok lf hlf
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at this
    rcases this with ⟨⟨⟨⟨hs, -⟩, -⟩, -⟩, -⟩ | h''
    · rw [hs]; trivial
    · rw [h''.1.1.1.1.1.1.1.1]; rfl
  obtain ⟨hm', hcs, hpc'⟩ := h'
  have hl := List.all_eq_true.mp hok lf hlf
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hl
  rcases hl with ⟨⟨⟨⟨hst, hc⟩, hmem⟩, hsp⟩, hkeep⟩ | ⟨⟨⟨⟨⟨⟨⟨⟨hst, hc⟩, hdi⟩, hsi⟩, hdx⟩, hsp⟩, hmem⟩, hwi⟩, hkeep⟩
  · have hz := mem_of_allOf hcs hc
    rw [hcZ] at hz
    rw [hst] at hpc'
    exact .done _ (.inr ⟨of_decide_eq_true hz, hpc', (hm'.regs .rsp _ hsp).trans (by
        show B + BitVec.ofInt 64 16 = B + 16#64; rfl), hm'.df.trans hdf, hm'.dmem_eq_ro hwf hmem,
      fun x hx ↦ reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hkeep hx⟩)
  · have hz := mem_of_allOf hcs hc
    rw [hcZ] at hz
    rw [hst] at hpc'
    obtain ⟨hpc1, hret1⟩ := hpc'
    have hs : SameOutside st.data.dmem st'.data.dmem (InRange (B + 8#64) 8) := fun q hq ↦ by
      by_cases hin : InRange B 2912 q
      · obtain ⟨j, hj, rfl⟩ := range_exists hin
        have := hm'.mem 0 B 2912 hb0 j hj
        unfold memByte at this
        rw [hmem] at this
        have hj16 : ¬ (8 ≤ j ∧ j < 8 + 8) := fun h' ↦ hq (by
          have e : B + BitVec.ofNat 64 j = B + 8#64 + BitVec.ofNat 64 (j - 8) := by
            rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addr_add, show 8 + (j - 8) = j by omega]
          rw [e]
          exact ProverAsm.Runtime.inRange_add (by omega))
        simp only [findWrite, true_and, hj16, ite_false] at this
        exact this
      · exact get?_of_unwritten hm' hwf hwi fun r hr b sz hb hin' ↦ by
          rw [List.mem_singleton] at hr; subst hr; rw [hb0] at hb; cases hb; exact hin hin'
    exact .done _ (.inl
      { pc := hpc1
        rsp := (hm'.regs .rsp _ hsp).trans (by show B + BitVec.ofInt 64 8 = B + 8#64; rfl)
        ret := hret1
        rdi := (hm'.regs .rdi _ hdi).trans (by show B + BitVec.ofInt 64 608 = _; rfl)
        rsi := (hm'.regs .rsi _ hsi).trans rfl
        rdx := (hm'.regs .rdx _ hdx).trans hrbx
        pos := Nat.pos_of_ne_zero (of_decide_eq_false hz)
        df := hm'.df.trans hdf
        kept := hm'.kept_ro hwf
        same := hs
        regs := fun x hx ↦ reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hkeep (List.mem_append_right _ hx) })

/-- **The clear of `IN_TASK`.** -/
theorem clear_walk (hp : Placed code k) (hnw : NoWrap B 2912) (hmap : Mapped st.data.dmem B 2912) (hpc : st.pc = Host.addrOf (k + 378))
    (hrsp : rspOf st.data = B + 16#64) (hit : (st.data.dmem.get? it).isSome) (hoff : ¬ InRange B 2912 it)
    (hw : WordAt st.data.dmem (B + BitVec.ofNat 64 24) 8 it.toNat) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 381) ∧ rspOf st'.data = B + 16#64 ∧ st'.data.df = st.data.df ∧
      (∀ x ∈ ([.rbx, .rbp, .r13] : List Reg64), reg st'.data x = reg st.data x) ∧ st'.data.dmem.get? it = some 0 ∧
      ∀ q, q ≠ it → st'.data.dmem.get? q = st.data.dmem.get? q) st := by
  let env : Env := { Env.ofMachine st.data [(B, 2912), (it, 1)] with roRegions := [] }
  have h01 : Apart B 2912 it 1 := ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ by
    obtain rfl : i = 0 := by omega
    rw [BitVec.add_zero] at hin
    exact hoff hin
  have hwf : env.WFRo :=
    (Env.wf_of (env := env) ⟨⟨hmap, hnw⟩, ⟨fun i hi ↦ by
        obtain rfl : i = 0 := by omega
        rw [BitVec.add_zero]
        exact hit, by unfold NoWrap; have := it.isLt; omega⟩,
      trivial⟩ (List.pairwise_pair.mpr h01)).toWFRo
  have hb0 : env.regions[0]? = some (B, 2912) := rfl
  have hb1 : env.regions[1]? = some (it, 1) := rfl
  have hLit : env.load 0 24 8 = it := by
    rw [eval_load (v := it.toNat) hw, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hm0 : Match env (clrS eoK []) st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial ⟨?_, trivial⟩
    · show reg st.data .rsp = B + BitVec.ofInt 64 16
      exact hrsp
    · show env.load 0 24 8 = it + BitVec.ofInt 64 0
      rw [hLit]
      exact (BitVec.add_zero _).symm
  refine walk_cases hp (lv := lvOf (run code jt (Disp.dCuts [378, 381]) 378 (clrS eoK []))) (dClear.trans (by rw [dClear]; rfl)) hwf (fun lf hlf ↦ ?_) hpc hm0
    fun lf hlf st' h' ↦ ?_
  · have := List.all_eq_true.mp ok_dClear lf hlf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    rw [this.1.1.1.1]
    trivial
  obtain ⟨hm', -, hpc'⟩ := h'
  have hl := List.all_eq_true.mp ok_dClear lf hlf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
  obtain ⟨⟨⟨⟨hst, hsp⟩, hz⟩, hwi⟩, hkeep⟩ := hl
  rw [hst] at hpc'
  refine .done _ ⟨hpc', (hm'.regs .rsp _ hsp).trans (by show B + BitVec.ofInt 64 16 = B + 16#64; rfl), hm'.df,
    fun x hx ↦ reg_of_keepsAll (fun r v h ↦ hm'.regs r v h) hkeep hx, ?_, fun q hq ↦ get?_of_unwritten hm' hwf hwi fun r hr b sz hb hin ↦ ?_⟩
  · have := hm'.bytesAt_write hb1 (o := 0) (n := 1) (by decide) (wroteAt_get hz) 0 (by simp)
    simp only [BitVec.add_zero] at this
    rw [this, List.getElem_map, List.getElem_range]
    show some (Sym.byteOf (BitVec.ofNat 64 0) 0) = some 0
    decide
  · rw [List.mem_singleton] at hr
    subst hr
    rw [hb1] at hb
    cases hb
    exact hq (ProverX64V3Clmul.Runtime.eq_of_inRange_one hin)

end

#guard_axioms inl_walk
#guard_axioms clear_walk

end ProverX64V3Clmul.Execute.ExecOnce.PlanJob
