module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Step
public meta import ProverX64V3Clmul.KeccakGkr.ProveLayer.Step
public meta import Bridge.ProverX64V3Clmul.Code.KeccakGkr.ProverProveLayer
import ProverAsm.Heavy

/-!
# `prove_layer`'s prologue (x86-64)

`prologue`: from the entry through the pushes, the realignment to `32`, the stack probe's `18` pages and the frame's reservation to directive `19`, where `Body` holds and the arguments are in their registers.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Contract.Prove.Cut (Saved)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.Runtime (wroteAt wroteAt_get)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.Trace (writesIn get?_of_unwritten)
open ProverX64V3Clmul.KeccakGkr.Rows (LayerArgs lf)
open ProverAsm.Contract.Bus.Rows (rbpSlots)

set_option Elab.async false

@[expose] public section

/-- The entry: the `48` bytes that the pushes write. -/
def pgA : SState := init [48] [(.rsp, .ptr 0 48)]

/-- After the realignment: the frame, RSP at its last `32` bytes. -/
def pgB : SState := init [74480] [(.rsp, .ptr 0 74448)]

/-- The arguments' registers. -/
abbrev argRegs : List Reg64 := [.rdi, .rsi, .rdx, .rcx, .r8, .r9]

/-- At `10`. -/
def okPA (lf : Leaf) : Bool :=
  decide (lf.stop = .at 10) && writesIn [0] lf.S && decide (lf.S.reg .rsp = some (.bin .sub .W64 (.bin .and .W64 (.ptr 0 0) (.lit 18446744073709551584)) (.lit 32))) &&
    decide (lf.S.reg .rbp = some (.ptr 0 40)) && keepR argRegs lf.S && wroteAt 0 0 8 (.reg .rbx) lf.S.mem && wroteAt 0 8 8 (.reg .r12) lf.S.mem && wroteAt 0 16 8 (.reg .r13) lf.S.mem &&
    wroteAt 0 24 8 (.reg .r14) lf.S.mem && wroteAt 0 32 8 (.reg .r15) lf.S.mem && wroteAt 0 40 8 (.reg .rbp) lf.S.mem

/-- At `19`. -/
def toPB : To where
  stop := .at 19
  regs := (.rbp :: argRegs).map fun r ↦ (r, .reg r)
  fr := [(0, 74480)]

end

public section

sym_walk kPA := run code jumpTargets [10] 0 pgA
sym_walk kPB := run code jumpTargets [19] 10 pgB

theorem okPA_run : ∃ lv, run code jumpTargets [10] 0 pgA = some lv ∧ lv.all okPA = true := ⟨_, kPA, by heavy_decide⟩
theorem okPB_run : ∃ lv, run code jumpTargets [19] 10 pgB = some lv ∧ lv.all (fun lf ↦ [toPB].any (·.ok lf)) = true := ⟨_, kPB, by heavy_decide⟩

variable [Host] {k : Nat} {c : LCall}

/-- **The prologue.** -/
theorem prologue (hp : Placed code k) (he : LEntry c) {st : MachineState} (h0 : st.data = c.m0) (hpc : st.pc = Host.addrOf (k + 0)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 19) ∧ LRun c c.lines [] c.sp c.pf c.h.proof c.σ st'.data ∧ rspOf st'.data = c.l + 16#64 ∧ st'.data.df = false ∧
      Saved (rbpSlots c.m0) c.m0 st'.data.dmem ∧ reg st'.data .rbp = rspOf c.m0 - 8#64 ∧ ∀ r ∈ argRegs, reg st'.data r = reg c.m0 r) st := by
  obtain ⟨d, pc⟩ := st
  obtain rfl : d = c.m0 := h0
  obtain ⟨r1, r2, r3, r4, r5⟩ := he.rsp_toNat
  have hst : ∀ q, InRange c.base 48 q → scratch c.m0 c.N q := fun q hq ↦ by
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hq
    exact (ProverX64V3Clmul.KeccakGkr.scratch_iff r1).mpr (by omega)
  have h1 : ∀ {r : Nat} {b : BitVec 64} {n : Nat}, (Env.ofMachine c.m0 [(c.base, 48)]).regions[r]? = some (b, n) → r = 0 ∧ b = c.base ∧ n = 48 := fun {r b n} h ↦ by
    cases r with
    | zero => cases h; exact ⟨rfl, rfl, rfl⟩
    | succ r => cases h
  have hwf : (Env.ofMachine c.m0 [(c.base, 48)]).WFRo := by
    refine Env.WF.toWFRo ⟨fun r b n hb ↦ ?_, fun r b n hb i hi ↦ ?_, fun r r' b b' n n' hne hb hb' ↦ ?_⟩
    · obtain ⟨-, rfl, rfl⟩ := h1 hb
      omega
    · obtain ⟨-, rfl, rfl⟩ := h1 hb
      exact he.stack_mapped (scratch_ret (hst _ (inRange_of_lt _ hi)))
    · exact absurd ((h1 hb).1.trans (h1 hb').1.symm) hne
  have hrsp : rspOf c.m0 = c.base + 48#64 := (BitVec.sub_add_cancel _ _).symm
  have hm0 : Match (Env.ofMachine c.m0 [(c.base, 48)]) pgA c.m0 := match_ofMachine ⟨rfl, trivial⟩ ⟨hrsp, trivial⟩ trivial trivial trivial
  obtain ⟨lv, hw, hall⟩ := okPA_run
  refine walk_cases hp hw hwf (fun lf hlf ↦ ?_) hpc hm0 fun lf hlf st1 ⟨hm1, _, hpc1⟩ ↦ ?_
  · have := List.all_eq_true.mp hall lf hlf
    simp only [okPA, Bool.and_eq_true, decide_eq_true_eq] at this
    rw [this.1.1.1.1.1.1.1.1.1.1]; trivial
  have hl := List.all_eq_true.mp hall lf hlf
  simp only [okPA, Bool.and_eq_true, decide_eq_true_eq] at hl
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, w1⟩, w2⟩, w3⟩, w4⟩, w5⟩, w6⟩ := hl
  rw [h1] at hpc1
  have hk := hm1.kept_ro hwf
  have R1 : LRun c c.lines [] c.sp c.pf c.h.proof c.σ st1.data := (LRun.entry he).write he hk (Wk := InRange c.base 48) (fun q hq ↦ get?_of_unwritten hm1 hwf h2 fun r hr b sz hb hin ↦ by
    rw [List.mem_singleton] at hr; subst hr; cases hb; exact hq hin) fun q hq ↦ .inl (hst q hq)
  have hbase : ∀ o : Nat, (Env.ofMachine c.m0 [(c.base, 48)]).base 0 + BitVec.ofNat 64 o = c.base + BitVec.ofNat 64 o := fun _ ↦ rfl
  have word : ∀ {o : Nat} {r : Reg64}, o + 8 ≤ 48 → wroteAt 0 o 8 (.reg r) lf.S.mem = true → WordAt st1.data.dmem (c.base + BitVec.ofNat 64 o) 8 (reg c.m0 r).toNat := fun ho hw ↦
    ProverX64V3Clmul.Trace.wordAt_of_bytesAt (hm1.bytesAt_write rfl ho (wroteAt_get hw))
  have hr1 : rspOf st1.data = c.l + BitVec.ofNat 64 74448 := by
    refine (hm1.regs .rsp _ h3).trans ?_
    show ((c.base + BitVec.ofInt 64 0) &&& BitVec.ofNat 64 18446744073709551584) - BitVec.ofNat 64 32 = _
    unfold LCall.l Rows.lf
    rw [show BitVec.ofNat 64 18446744073709551584 = BitVec.ofInt 64 (-32) by decide, show BitVec.ofInt 64 0 = 0#64 by decide, BitVec.add_zero]
    generalize (c.base &&& BitVec.ofInt 64 (-32)) = x
    bv_omega
  have hdf1 : st1.data.df = false := hm1.df.trans he.df
  have L1 := R1.lst he hr1 hdf1
  have kr1 := keepR_get h5 hm1 (m := c.m0) fun _ ↦ rfl
  refine R1.go hp he hr1 hdf1 hpc1 (rs := []) (ro := []) (ret := 0) (L1.wf (by simp) (by simp)) (S0 := pgB) (match_ofMachine ⟨rfl, trivial⟩ ⟨hr1, trivial⟩ trivial trivial trivial) okPB_run
    (fun T hT ↦ by rw [List.mem_singleton.mp hT]; trivial) (fun T hT q ⟨x, hx, _⟩ ↦ by rw [List.mem_singleton.mp hT] at hx; cases hx) fun T hT st2 W ↦ ?_
  obtain rfl := List.mem_singleton.mp hT
  have hg : ∀ r ∈ Reg64.rbp :: argRegs, reg st2.data r = reg st1.data r := fun r hr ↦ W.regs (r, .reg r) (List.mem_map_of_mem (f := fun r ↦ (r, Sym.reg r)) hr)
  have hsv : ∀ {o : Nat} {r : Reg64} {a : BitVec 64}, o + 8 ≤ 48 → wroteAt 0 o 8 (.reg r) lf.S.mem = true → a = c.base + BitVec.ofNat 64 o → WordAt st2.data.dmem a 8 (reg c.m0 r).toNat := fun {o r a} ho hw e ↦ by
    subst e
    refine W.lst.wordX (fun i hi ↦ ?_) (word ho hw)
    have hin : InRange c.base 48 (c.base + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := by rw [add_add_ofNat]; exact inRange_of_lt _ (by omega)
    have hs := hst _ hin
    refine ⟨⟨hk _ (he.stack_mapped (scratch_ret hs)), fun ho ↦ he.rt.2.2.2.1 _ (scratch_ret hs) ho, fun hq ↦ ?_⟩, id, fun ⟨x, hx, _⟩ ↦ by cases hx⟩
    rw [he.stk_iff] at hq
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)] at hin
    have := he.l_ok.2.2.1
    omega
  refine .done _ ⟨W.stop, W.run, W.lst.rsp, W.lst.df, fun p hp' ↦ ?_, (hg .rbp (by simp)).trans ((hm1.regs .rbp _ h4).trans ?_), fun r hr ↦ (hg r (List.mem_cons_of_mem _ hr)).trans (kr1 r hr)⟩
  · simp only [rbpSlots, List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hsv (by decide) w1 (by show _ - _ = _ - _ + _; bv_omega)
    · exact hsv (by decide) w2 (by show _ - _ = _ - _ + _; bv_omega)
    · exact hsv (by decide) w3 (by show _ - _ = _ - _ + _; bv_omega)
    · exact hsv (by decide) w4 (by show _ - _ = _ - _ + _; bv_omega)
    · exact hsv (by decide) w5 (by show _ - _ = _ - _ + _; bv_omega)
    · exact hsv (by decide) w6 (by show _ - _ = _ - _ + _; bv_omega)
  · show rspOf c.m0 - 48#64 + BitVec.ofInt 64 40 = _
    rw [show BitVec.ofInt 64 40 = 40#64 by decide]
    bv_omega

end

end ProverX64V3Clmul.KeccakGkr.ProveLayer

#guard_axioms ProverX64V3Clmul.KeccakGkr.ProveLayer.prologue
