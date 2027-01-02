module

public import ProverX64V3Clmul.Runtime.EachState
public import ProverAsm.Runtime.X64.MaskedCall
public import Bridge.ProverX64V3Clmul.Code.Isa.RawVecHandleError
public import Bridge.ProverX64V3Clmul.Code.Isa.AllocHandleAllocError
public import Bridge.ProverX64V3Clmul.Code.Isa.RustcRustAllocErrorHandler
public import Bridge.ProverX64V3Clmul.Code.Isa.AllocRustOom
import ProverAsm.Runtime.X64.TlsPair
import Elf.X64.Sym.Lemmas
import Elf.X64.Sym.Cfg.Step1
import all Kraken.X64.Semantics
import all Kraken.X64.OmniSemantics
import all Kraken.Mem
import ProverAsm.Heavy

/-!
# The run after a failed allocation (x86-64)

The pinned `raw_vec::handle_error` calls `handle_alloc_error`, this calls `__rust_alloc_error_handler`, and this `rust_oom`, which calls std's `__rust_end_short_backtrace`. That one has no ingested code; here a loop stands in its place (`backCode`).

**`abort_runs`**: each state of a run from the entry of one of the first four is at an instruction of the four, or in the loop, and only the 64 bytes below the first RSP are written. The entry of `raw_vec::handle_error` is with RDI not `0`; else it is a capacity
overflow. Nothing is asked of the stack: where it is not mapped the run has no next step.
-/

namespace ProverAsm.Witness.Abort

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.DispKit
open Kraken.X64.Parser

@[expose] public section

/-- std's `__rust_end_short_backtrace` for `rust_oom`. -/
def backL : Label := "_RINvNtNtCs8ZKwes1zzDd_3std3sys9backtrace26___rust_end_short_backtraceNCNvNtB6_5alloc8rust_oom0zEB6_"

/-- **A loop** in its place. -/
def backCode : List Directive := .label backL :: ⸨prog|
.Lcw_halt:
  jmp .Lcw_halt ⸩

/-- The five functions, in the order of the calls. -/
def chain : List (List Directive) :=
  [ProverX64V3Clmul.Isa.RawVecHandleError.code, ProverX64V3Clmul.Isa.AllocHandleAllocError.code, ProverX64V3Clmul.Isa.RustcRustAllocErrorHandler.code, ProverX64V3Clmul.Isa.AllocRustOom.code, backCode]

/-- **The five functions are placed.** -/
structure ChainPlaced [Host] (k0 k1 k2 k3 k4 : Nat) : Prop where
  error : Placed ProverX64V3Clmul.Isa.RawVecHandleError.code k0
  alloc : Placed ProverX64V3Clmul.Isa.AllocHandleAllocError.code k1
  handler : Placed ProverX64V3Clmul.Isa.RustcRustAllocErrorHandler.code k2
  oom : Placed ProverX64V3Clmul.Isa.AllocRustOom.code k3
  back : Placed backCode k4

/-- RSP is at most `o` bytes below `r`, and only the 64 bytes below `r` are not as in `d`. -/
def Low (r : BitVec 64) (d : DataMem) (o : Nat) (m : MachineData) : Prop := (∃ j ≤ o, rspOf m = r - BitVec.ofNat 64 j) ∧ SameOutside d m.dmem (InRange (r - 64#64) 64)

/-- **A state of the chain**, but for the entry of the first function, after a state with RSP `r` and the data memory `d`. -/
inductive In [Host] (k0 k1 k2 k3 k4 : Nat) (r : BitVec 64) (d : DataMem) : MachineState → Prop
  | error {i : Nat} {m : MachineData} (h1 : 2 ≤ i) (h2 : i < 5) (h3 : i < 4 → reg m .rdi ≠ 0) (h4 : i = 4 → m.status.zf = false) (hl : Low r d 8 m) : In k0 k1 k2 k3 k4 r d ⟨m, Host.addrOf (k0 + i)⟩
  | call {m : MachineData} (hl : Low r d 8 m) : In k0 k1 k2 k3 k4 r d ⟨m, Host.addrOf (k0 + 7)⟩
  | alloc {i : Nat} {m : MachineData} (h1 : 1 ≤ i) (h2 : i < 7) (hl : Low r d (if i = 1 then 16 else 24) m) : In k0 k1 k2 k3 k4 r d ⟨m, Host.addrOf (k1 + i)⟩
  | handler {i : Nat} {m : MachineData} (h1 : 1 ≤ i) (h2 : i < 7) (hl : Low r d (if i = 1 then 32 else 40) m) : In k0 k1 k2 k3 k4 r d ⟨m, Host.addrOf (k2 + i)⟩
  | oom {i : Nat} {m : MachineData} (h1 : 1 ≤ i) (h2 : i < 4) (hl : Low r d (if i = 1 then 48 else 56) m) : In k0 k1 k2 k3 k4 r d ⟨m, Host.addrOf (k3 + i)⟩
  | back {m : MachineData} (hl : Low r d 64 m) : In k0 k1 k2 k3 k4 r d ⟨m, Host.addrOf (k4 + 2)⟩

end

public section

section
variable [Host] {k : Nat} {m : MachineData} {Q : MachineState → Prop}

omit [Host] in
private theorem get_rsp (g : Reg64s) (v : BitVec 64) : (g.set64 .rsp v).get64 .rsp = v := Sym.get64_set64_self g .rsp v

/-- **A push that is a step** writes the 8 bytes below RSP. -/
theorem push_step {r : Reg64} (hd : Host.prog[k]? = some (.instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low r .W64)))))))
    (h : Host.step ⟨m, Host.addrOf k⟩ Q) :
    Host.step ⟨m, Host.addrOf k⟩ fun s ↦ s.pc = Host.addrOf (k + 1) ∧ rspOf s.data = rspOf m - 8#64 ∧ reg s.data .rdi = reg m .rdi ∧ SameOutside m.dmem s.data.dmem (InRange (rspOf m - 8#64) 8) := by
  have hz := Sym.instr_size_pos hd
  have h := (step_at hd hz).1 (h.resolve_left fun h ↦ Sym.instr_off hd h.1).2
  refine .inr ⟨Sym.instr_off hd, (step_at hd hz).2 ?_⟩
  simp only [Directives.interp, Directive.interp, Instr.interp, Kraken.X64.Operation.interp, Operand.interp, RegOrMem.interp, MachineData.store, Kraken.require_access] at h ⊢
  revert h
  have hn := (Host.addrOf_succ hd).symm
  split
  all_goals
    simp only [Kraken.Effects.All]
    cases Mem.loadInt m.dmem (m.regs.get64 Reg64.rsp - Width.W64.bytesv) Width.W64.bytes with
    | none => exact False.elim
    | some v => exact fun _ ↦ ⟨hn, get_rsp _ _, rfl, TlsPair.sameOutside_storeInt _ _ _⟩

/-- **A call that is a step** goes to its label and writes the 8 bytes below RSP. -/
theorem call_step {l : Label} (hd : Host.prog[k]? = some (.instr (.regular .W64 .W64 (.call (.rel (.sub (.label l) .after_current_instruction))))))
    (h : Host.step ⟨m, Host.addrOf k⟩ Q) :
    Host.step ⟨m, Host.addrOf k⟩ fun s ↦ s.pc = Kraken.label! l ∧ rspOf s.data = rspOf m - 8#64 ∧ reg s.data .rdi = reg m .rdi ∧ SameOutside m.dmem s.data.dmem (InRange (rspOf m - 8#64) 8) := by
  have hz := Sym.instr_size_pos hd
  have h := (step_at hd hz).1 (h.resolve_left fun h ↦ Sym.instr_off hd h.1).2
  refine .inr ⟨Sym.instr_off hd, (step_at hd hz).2 ?_⟩
  simp only [Directives.interp, Directive.interp, Instr.interp, Kraken.X64.Operation.interp, RelRegOrMem.interp, MachineData.store, Kraken.require_access] at h ⊢
  revert h
  have e : ∀ a b : Int64, Int64.ofBitVec (b + (a - b)).toBitVec = a := fun a b ↦ by rw [Int64.add_comm, Int64.sub_add_cancel, Int64.ofBitVec_toBitVec]
  split
  all_goals
    simp only [Kraken.Effects.All]
    cases Mem.loadInt m.dmem (m.regs.get64 Reg64.rsp - Width.W64.bytesv) Width.W64.bytes with
    | none => exact False.elim
    | some v => exact fun _ ↦ ⟨e _ _, get_rsp _ _, rfl, TlsPair.sameOutside_storeInt _ _ _⟩

/-- **A move between registers**, not to RSP. -/
theorem mov_step {d s : Reg64} (hd : Host.prog[k]? = some (.instr (.regular .W64 .W64 (.mov (.reg (.low d .W64)) (.regOrMem (.reg (.low s .W64))))))) (hr : d ≠ .rsp) :
    Host.step ⟨m, Host.addrOf k⟩ fun st ↦ st.pc = Host.addrOf (k + 1) ∧ rspOf st.data = rspOf m ∧ (d ≠ .rdi → reg st.data .rdi = reg m .rdi) ∧ st.data.dmem = m.dmem := by
  have hz := Sym.instr_size_pos hd
  refine .inr ⟨Sym.instr_off hd, (step_at hd hz).2 ?_⟩
  simp only [Directives.interp, Directive.interp, Instr.interp, Kraken.X64.Operation.interp, Operand.interp, RegOrMem.interp, MachineData.set, MachineData.setReg, Kraken.Effects.All]
  exact ⟨(Host.addrOf_succ hd).symm, Sym.get64_set64_ne _ _ hr, fun h ↦ Sym.get64_set64_ne _ _ h, trivial⟩

/-- **A test of a register with itself.** -/
theorem test_step {r : Reg64} (hd : Host.prog[k]? = some (.instr (.regular .W64 .W64 (.test (.reg (.low r .W64)) (.regOrMem (.reg (.low r .W64))))))) (h0 : reg m r ≠ 0) :
    Host.step ⟨m, Host.addrOf k⟩ fun s ↦ s.pc = Host.addrOf (k + 1) ∧ s.data.dmem = m.dmem ∧ s.data.regs = m.regs ∧ s.data.status.zf = false := by
  have hz := Sym.instr_size_pos hd
  refine .inr ⟨Sym.instr_off hd, (step_at hd hz).2 ?_⟩
  simp only [Directives.interp, Directive.interp, Instr.interp, Kraken.X64.Operation.interp, Operand.interp, RegOrMem.interp, Kraken.Effects.All]
  refine fun v ↦ ⟨(Host.addrOf_succ hd).symm, trivial, trivial, ?_⟩
  rw [BitVec.and_self, Sym.get_low]
  show (Sym.low .W64 (m.regs.get64 r) == 0#64) = false
  rw [Sym.low_W64]
  exact beq_eq_false_iff_ne.2 h0

/-- **A jump that is taken.** -/
theorem jnz_step {l : Label} (hd : Host.prog[k]? = some (.instr (.regular .W64 .W64 (.jcc .nz l)))) (h0 : m.status.zf = false) :
    Host.step ⟨m, Host.addrOf k⟩ (· = ⟨m, Kraken.label! l⟩) := by
  have hz := Sym.instr_size_pos hd
  refine .inr ⟨Sym.instr_off hd, (step_at hd hz).2 ?_⟩
  simp only [Directives.interp, Directive.interp, Instr.interp, Kraken.X64.Operation.interp, CondCode.interp, h0, Bool.not_false, ↓reduceIte, Kraken.Effects.All]

theorem at_index {F : List Directive} {e : Nat} {d : Directive} (hp : Placed F k) (h : F[e]? = some d) : Host.prog[k + e]? = some d := by
  obtain ⟨he, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact List.isInfixAt_iff_getElem?.1 hp.1 e he

/-- A label has the address of the next directive. -/
theorem label_next {G : List Directive} {e : Nat} {l : Label} (hG : Placed G k) (h : G[e]? = some (.label l)) : Kraken.label! l = Host.addrOf (k + (e + 1)) := by
  have h0 : Host.layout.size (k + e) = 0 := by simp only [Kraken.Layout.size, at_index hG h]
  have h1 := Host.addrOf_succ (at_index hG h)
  rw [h0] at h1
  exact (hG.label h).trans (h1.trans (by simp)).symm

/-- **The loop does not leave its state.** -/
theorem back_step (hp : Placed backCode k) (m : MachineData) : Host.step ⟨m, Host.addrOf (k + 2)⟩ (· = ⟨m, Host.addrOf (k + 2)⟩) := by
  have hd := at_index hp (e := 2) rfl
  have h2 : Kraken.label! ".Lcw_halt" = Host.addrOf (k + 2) := label_next hp (e := 1) rfl
  rw [← h2]
  rw [h2]
  refine .inr ⟨Sym.instr_off hd, (step_at hd (Sym.instr_size_pos hd)).2 ?_⟩
  have e : ∀ a b : Int64, Int64.ofBitVec (b + (a - b)).toBitVec = a := fun a b ↦ by rw [Int64.add_comm, Int64.sub_add_cancel, Int64.ofBitVec_toBitVec]
  exact congrArg (fun x ↦ (⟨m, x⟩ : MachineState)) ((e (Kraken.label! ".Lcw_halt") (Host.addrOf (k + 2) + Int64.ofNat (Host.layout.size (k + 2)))).trans h2)

/-- The entry of `backL` is the loop. -/
theorem back_addr (hp : Placed backCode k) : Kraken.label! backL = Host.addrOf (k + 2) := by
  rw [label_next hp (e := 0) rfl, ← hp.label (j := 1) rfl]
  exact label_next hp (e := 1) rfl

section
omit [Host]
variable {r : BitVec 64} {d : DataMem} {o o' : Nat} {m' : MachineData}

theorem Low.le (h : Low r d o m) (ho : o ≤ o') : Low r d o' m := let ⟨⟨j, h1, h2⟩, h3⟩ := h; ⟨⟨j, Nat.le_trans h1 ho, h2⟩, h3⟩

/-- A store of the 8 bytes below RSP. -/
theorem Low.push (h : Low r d o m) (ho : o + 8 ≤ 64) (h1 : rspOf m' = rspOf m - 8#64) (h2 : SameOutside m.dmem m'.dmem (InRange (rspOf m - 8#64) 8)) : Low r d (o + 8) m' := by
  obtain ⟨⟨j, hj, e⟩, hs⟩ := h
  refine ⟨⟨j + 8, by omega, by rw [h1, e, BitVec.ofNat_add, BitVec.sub_sub]⟩, fun p hp ↦ (h2 p fun hx ↦ hp ?_).trans (hs p hp)⟩
  unfold InRange at hx ⊢
  rw [e] at hx
  have e1 : p - (r - 64#64) = p - (r - BitVec.ofNat 64 j - 8#64) + BitVec.ofNat 64 (56 - j) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  rw [e1, BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

theorem Low.keep (h : Low r d o m) (h1 : rspOf m' = rspOf m) (h2 : m'.dmem = m.dmem) : Low r d o m' := ⟨by rw [h1]; exact h.1, by rw [h2]; exact h.2⟩

end

variable {k0 k1 k2 k3 k4 : Nat} {r : BitVec 64} {d : DataMem} {a b : MachineState}

/-- **One step of the chain.** -/
theorem In.step (hp : ChainPlaced k0 k1 k2 k3 k4) (h : In k0 k1 k2 k3 k4 r d a) (hq : ∃ Q, Host.step a Q) (hs : StepTo Host.exe a b) : In k0 k1 k2 k3 k4 r d b := by
  obtain ⟨Q, hq⟩ := hq
  obtain ⟨mb, pb⟩ := b
  cases h with
  | @error i m h1 h2 h3 h4 hl =>
    obtain rfl | rfl | rfl : i = 2 ∨ i = 3 ∨ i = 4 := by omega
    · obtain ⟨e, h5, h6, h7⟩ := hs _ (mov_step (at_index hp.error (e := 2) rfl) (by decide))
      cases e
      exact .error (i := 3) (by decide) (by decide) (fun _ ↦ by rw [h6 (by decide)]; exact h3 (by decide)) (fun h ↦ absurd h (by decide)) (hl.keep h5 h7)
    · obtain ⟨e, h5, h6, h7⟩ := hs _ (test_step (at_index hp.error (e := 3) rfl) (h3 (by decide)))
      cases e
      exact .error (i := 4) (by decide) (by decide) (fun h ↦ absurd h (by decide)) (fun _ ↦ h7) (hl.keep (congrArg (·.get64 .rsp) h6) h5)
    · have e := hs _ (jnz_step (at_index hp.error (e := 4) rfl) (h4 rfl))
      cases e
      rw [label_next hp.error (e := 6) rfl]
      exact .call hl
  | call hl =>
    obtain ⟨e, h5, -, h7⟩ := hs _ (call_step (at_index hp.error (e := 7) rfl) hq)
    simp only at e
    subst e
    rw [label_next hp.alloc (e := 0) rfl]
    exact .alloc (by decide) (by decide) (hl.push (by decide) h5 h7)
  | @alloc i m h1 h2 hl =>
    obtain rfl | rfl | rfl | rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    · obtain ⟨e, h5, -, h7⟩ := hs _ (push_step (at_index hp.alloc (e := 1) rfl) hq)
      cases e
      exact .alloc (i := 2) (by decide) (by decide) (hl.push (by decide) h5 h7)
    · obtain ⟨e, h5, -, h7⟩ := hs _ (mov_step (at_index hp.alloc (e := 2) rfl) (by decide))
      cases e
      exact .alloc (i := 3) (by decide) (by decide) (hl.keep h5 h7)
    · obtain ⟨e, h5, -, h7⟩ := hs _ (mov_step (at_index hp.alloc (e := 3) rfl) (by decide))
      cases e
      exact .alloc (i := 4) (by decide) (by decide) (hl.keep h5 h7)
    · obtain ⟨e, h5, -, h7⟩ := hs _ (mov_step (at_index hp.alloc (e := 4) rfl) (by decide))
      cases e
      exact .alloc (i := 5) (by decide) (by decide) (hl.keep h5 h7)
    · obtain ⟨e, h5, -, h7⟩ := hs _ (mov_step (at_index hp.alloc (e := 5) rfl) (by decide))
      cases e
      exact .alloc (i := 6) (by decide) (by decide) (hl.keep h5 h7)
    · obtain ⟨e, h5, -, h7⟩ := hs _ (call_step (at_index hp.alloc (e := 6) rfl) hq)
      simp only at e
      subst e
      rw [label_next hp.handler (e := 0) rfl]
      exact .handler (by decide) (by decide) (hl.push (by decide) h5 h7)
  | @handler i m h1 h2 hl =>
    obtain rfl | rfl | rfl | rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    · obtain ⟨e, h5, -, h7⟩ := hs _ (push_step (at_index hp.handler (e := 1) rfl) hq)
      cases e
      exact .handler (i := 2) (by decide) (by decide) (hl.push (by decide) h5 h7)
    · obtain ⟨e, h5, -, h7⟩ := hs _ (mov_step (at_index hp.handler (e := 2) rfl) (by decide))
      cases e
      exact .handler (i := 3) (by decide) (by decide) (hl.keep h5 h7)
    · obtain ⟨e, h5, -, h7⟩ := hs _ (mov_step (at_index hp.handler (e := 3) rfl) (by decide))
      cases e
      exact .handler (i := 4) (by decide) (by decide) (hl.keep h5 h7)
    · obtain ⟨e, h5, -, h7⟩ := hs _ (mov_step (at_index hp.handler (e := 4) rfl) (by decide))
      cases e
      exact .handler (i := 5) (by decide) (by decide) (hl.keep h5 h7)
    · obtain ⟨e, h5, -, h7⟩ := hs _ (mov_step (at_index hp.handler (e := 5) rfl) (by decide))
      cases e
      exact .handler (i := 6) (by decide) (by decide) (hl.keep h5 h7)
    · obtain ⟨e, h5, -, h7⟩ := hs _ (call_step (at_index hp.handler (e := 6) rfl) hq)
      simp only at e
      subst e
      rw [label_next hp.oom (e := 0) rfl]
      exact .oom (by decide) (by decide) (hl.push (by decide) h5 h7)
  | @oom i m h1 h2 hl =>
    obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    · obtain ⟨e, h5, -, h7⟩ := hs _ (push_step (at_index hp.oom (e := 1) rfl) hq)
      cases e
      exact .oom (i := 2) (by decide) (by decide) (hl.push (by decide) h5 h7)
    · obtain ⟨e, h5, -, h7⟩ := hs _ (mov_step (at_index hp.oom (e := 2) rfl) (by decide))
      cases e
      exact .oom (i := 3) (by decide) (by decide) (hl.keep h5 h7)
    · obtain ⟨e, h5, -, h7⟩ := hs _ (call_step (at_index hp.oom (e := 3) rfl) hq)
      simp only at e
      subst e
      erw [back_addr hp.back]
      exact .back (hl.push (by decide) h5 h7)
  | back hl =>
    have e := hs _ (back_step hp.back _)
    rw [e]
    exact .back hl

/-- **The states of a run from a failed allocation**: at the entry `p` of one of the four functions, or in the chain. For `raw_vec::handle_error`, RDI is not `0`. `ha`, `ha'`, `ha''`: std's `process::abort` and `abort_internal` and the C library's `abort` are at other addresses. -/
theorem abort_runs (hp : ChainPlaced k0 k1 k2 k3 k4) (ha : Kraken.label! "_RNvNtCs8ZKwes1zzDd_3std7process5abort" ≠ Kraken.label! rawVecHandleErrorLabel) (ha' : Kraken.label! "abort" ≠ Kraken.label! rawVecHandleErrorLabel)
    (ha'' : Kraken.label! "_RNvNtNtNtCs8ZKwes1zzDd_3std3sys3pal4unix14abort_internal" ≠ Kraken.label! rawVecHandleErrorLabel) {p st : MachineState}
    (h : ProverX64V3Clmul.Runtime.AllocAbort p) (hr : Runs Host.exe p st) : st = p ∨ In k0 k1 k2 k3 k4 (rspOf p.data) p.data.dmem st := by
  have hl : ∀ o, Low (rspOf p.data) p.data.dmem o p.data := fun o ↦ ⟨⟨0, Nat.zero_le _, by simp⟩, fun _ _ ↦ rfl⟩
  have go : ∀ {a b : MachineState}, Runs Host.exe a b → In k0 k1 k2 k3 k4 (rspOf p.data) p.data.dmem a → In k0 k1 k2 k3 k4 (rspOf p.data) p.data.dmem b := fun hr ↦ by
    induction hr with
    | refl => exact id
    | step _ h2 h3 _ ih => exact fun h ↦ ih (h.step hp h2 h3)
  obtain ⟨m, pc⟩ := p
  have h1 : pc = Kraken.label! "_RNvNtCsgFX3jaOk65H_5alloc5alloc18handle_alloc_error" → In k0 k1 k2 k3 k4 (rspOf m) m.dmem st := fun e ↦ by
    subst e
    refine go hr ?_
    rw [label_next hp.alloc (e := 0) rfl]
    exact .alloc (by decide) (by decide) (hl _)
  have h2 : pc = Kraken.label! "_RNvCs5fGHjzWXRav_7___rustc26___rust_alloc_error_handler" → In k0 k1 k2 k3 k4 (rspOf m) m.dmem st := fun e ↦ by
    subst e
    refine go hr ?_
    rw [label_next hp.handler (e := 0) rfl]
    exact .handler (by decide) (by decide) (hl _)
  have h3 : pc = Kraken.label! "_RNvNtCs8ZKwes1zzDd_3std5alloc8rust_oom" → In k0 k1 k2 k3 k4 (rspOf m) m.dmem st := fun e ↦ by
    subst e
    refine go hr ?_
    rw [label_next hp.oom (e := 0) rfl]
    exact .oom (by decide) (by decide) (hl _)
  obtain ⟨l, hm, e⟩ := h.1
  simp only [ProverAsm.Statement.allocFailureEntries, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact .inr (h1 e)
  · exact .inr (h2 e)
  · exact .inr (h3 e)
  rcases h.2 with ⟨l, hm, e'⟩ | ⟨-, h0⟩
  · simp only [abortEntries, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · exact .inr (h1 e')
    · exact .inr (h2 e')
    · exact .inr (h3 e')
    · exact absurd (e'.symm.trans e) ha
    · exact absurd (e'.symm.trans e) ha''
    · exact absurd (e'.symm.trans e) ha'
  · simp only at e
    subst e
    cases hr with
    | refl => exact .inl rfl
    | @step _ b _ _ h2 h3 h4 =>
      refine .inr (go h4 ?_)
      obtain ⟨Q, h2⟩ := h2
      rw [label_next hp.error (e := 0) rfl] at h2 h3
      obtain ⟨mb, pb⟩ := b
      obtain ⟨e, h5, h6, h7⟩ := h3 _ (push_step (at_index hp.error (e := 1) rfl) h2)
      cases e
      exact .error (i := 2) (by decide) (by decide) (fun _ ↦ by rw [h6]; exact h0) (fun h ↦ absurd h (by decide)) ((hl 0).push (by decide) h5 h7)

/-- **An instruction of a placed function of the chain** that is not the first of `raw_vec::handle_error`. -/
private theorem spot (hp : Placed ProverX64V3Clmul.Isa.RawVecHandleError.code k0) {F : List Directive} {k i : Nat} {j : Instr} (hF : F ∈ chain) (hk : Placed F k) (h : F[i]? = some (.instr j)) (hn : k + i ≠ k0 + 1) :
    (∃ G ∈ chain, ∃ b, Placed G b ∧ ∃ e < G.length, 0 < Host.layout.size (b + e) ∧ Host.addrOf (k + i) = Host.addrOf (b + e)) ∧ Host.addrOf (k + i) ≠ Host.addrOf (k0 + 1) :=
  ⟨⟨F, hF, k, hk, i, (List.getElem?_eq_some_iff.1 h).1, Sym.instr_size_pos (at_index hk h), rfl⟩,
    fun e ↦ hn (addr_unique (Sym.instr_size_pos (at_index hk h)) (Sym.instr_size_pos (at_index hp (e := 1) rfl)) e)⟩

/-- **What the other parts of the program ask of a state of the chain**: its address is that of an instruction of one of the five functions, and not the first of `raw_vec::handle_error`; and only the 64 bytes below the first RSP are written. -/
theorem In.at (hp : ChainPlaced k0 k1 k2 k3 k4) (h : In k0 k1 k2 k3 k4 r d a) :
    ((∃ F ∈ chain, ∃ k, Placed F k ∧ ∃ i < F.length, 0 < Host.layout.size (k + i) ∧ a.pc = Host.addrOf (k + i)) ∧ a.pc ≠ Host.addrOf (k0 + 1)) ∧ SameOutside d a.data.dmem (InRange (r - 64#64) 64) := by
  have off : ∀ {F : List Directive} {k i : Nat}, Placed F k → apart F ProverX64V3Clmul.Isa.RawVecHandleError.code = true → i < F.length → k + i ≠ k0 + 1 := fun hk ha hi ↦ off_of_apart hk hp.error ha (j := 1) (by decide) _ hi
  cases h with
  | @error i m h1 h2 h3 h4 hl =>
    refine ⟨?_, hl.2⟩
    obtain rfl | rfl | rfl : i = 2 ∨ i = 3 ∨ i = 4 := by omega
    all_goals exact spot hp.error (by simp [chain]) hp.error rfl (by omega)
  | call hl => exact ⟨spot hp.error (by simp [chain]) hp.error (i := 7) rfl (by omega), hl.2⟩
  | @alloc i m h1 h2 hl =>
    refine ⟨?_, hl.2⟩
    have hn := off hp.alloc (by decide +kernel) (i := i) (Nat.lt_of_lt_of_le h2 (by decide))
    obtain rfl | rfl | rfl | rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    all_goals exact spot hp.error (by simp [chain]) hp.alloc rfl hn
  | @handler i m h1 h2 hl =>
    refine ⟨?_, hl.2⟩
    have hn := off hp.handler (by decide +kernel) (i := i) (Nat.lt_of_lt_of_le h2 (by decide))
    obtain rfl | rfl | rfl | rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
    all_goals exact spot hp.error (by simp [chain]) hp.handler rfl hn
  | @oom i m h1 h2 hl =>
    refine ⟨?_, hl.2⟩
    have hn := off hp.oom (by decide +kernel) (i := i) (Nat.lt_of_lt_of_le h2 (by decide))
    obtain rfl | rfl | rfl : i = 1 ∨ i = 2 ∨ i = 3 := by omega
    all_goals exact spot hp.error (by simp [chain]) hp.oom rfl hn
  | back hl => exact ⟨spot hp.error (by simp [chain]) hp.back (i := 2) rfl (off hp.back (by decide +kernel) (by decide)), hl.2⟩

end

end

#guard_axioms abort_runs
#guard_axioms In.at

end ProverAsm.Witness.Abort
