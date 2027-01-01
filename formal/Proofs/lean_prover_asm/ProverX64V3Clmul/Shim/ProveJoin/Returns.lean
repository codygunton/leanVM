import ProverX64V3Clmul.Shim.ProveJoin.ErrorReturns
import ProverX64V3Clmul.Execute.ExecOnce.CallRet
import ProverX64V3Clmul.Shim.Drop.Prog.Spec
import ProverAsm.Commit.X64.Ood.Entry.Data
import ProverAsm.Contract.Prove.Handoff.FromProve
import ProverAsm.Heavy

/-!
# C11.06 and C11.07 for Prove, the whole call, from the part that is open (x86-64)

**The middle of the prover has no proof yet.** It is here as two premises on one execution:

- **`BuildToOod`**: from the build's start (118 of `prove_execution`) to the end of `ood_sample` (3748). Its parts are proved, but not yet on one given execution;
- **`OodToReturn`**: from 3748 to the return of `cpu::prove`, with a proof or with the error of the grind. This is the bus, the tables, KECCAK, the opening and `into_proof`.

With them, **`ProveReturnsClassified`** (C11.06) and **`ProveAbiFrame`** (C11.07) say of each execution of a legal call that Prove returns with a cause and keeps the caller's state, or that it is at an end with a name.

**A premise is no proof**: the two rows are open until both premises have one. What `ErrorReturns.lean` lists as open is open here too.

**Each premise speaks of a place of an execution that started at Prove's entry**, and not of any state with the facts that are listed. So a fact that is missing in the list makes a premise harder to prove, but not false.

**Few threads** (`FewOn`): the count of threads is below `2 ^ 56` at each place. No contract bounds it, and for more threads the code can stop at an overflow of a capacity, which is none of the ends of `StopAt`. So this is a premise on the process, of both parts and of both theorems.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement LeanVM.Prover
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Contract.Prove.Handoff
open ProverAsm.Model.End (HeapBlock EntryTypes fieldOf errTag proveBytes)
open ProverAsm.Model.End.Repr (shimRepr)
open ProverAsm.Model.Orch (Callees)
open ProverAsm.Runtime.Hrk (Seen)
open ProverX64V3Clmul.DispKit (BackFrom)
open ProverX64V3Clmul.Execute.ExecOnce
open ProverX64V3Clmul.Hints (GPowHdr)

@[expose] public section

/-- **The end of `ood_sample` at the place `j`**, on an execution that was at the build's start at `z`: `r` is at 3748 of `prove_execution`, after it was at 3267, the start of the commitment, and the packet is as `OodStop` says: the stack's words, the transcript with the root and the value of the point, and the process. -/
structure OodPlace [Host] (r : Nat → MachineState) (b : Ctx) (x : Input) (R M : BitVec 64 → Prop) (t : Option GPowHdr) (tb : BitVec 64) (off kp ke i c : Nat) (σ : RtState)
    (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock) (m : MachineData) (z j : Nat) : Prop where
  build : BuildPlace r b x R M t tb off kp ke i c σ program bl m z
  order : z ≤ j
  pc : (r j).pc = Host.addrOf (ke + 3748)
  packet : ∃ q S σ' T pool wp sc msg sponge proof, z ≤ q ∧ q ≤ j ∧ (r q).pc = Host.addrOf (ke + 3267) ∧
    ProverAsm.Commit.X64.Ood.Entry.OodStop b.rt S σ' T pool wp (tb + addrOf workerIdDtpoffLabel) sc msg sponge proof (r q).data (r j).data

/-- **`cpu::prove`, called with the data `m`, came back in the state `f`** from a run whose stack fits: with some proof, or with the error of the grind, and then the specification's prover makes no proof. `C`: a model of the callees whose result this is. `CpuSharedRet`: the result's words, and the process as a call that dispatches leaves it.
**That the proof is the specification's is not said** (C11.09, C11.10). -/
def CoreBack [Host] (b : Ctx) (tb : BitVec 64) (off : Nat) (M : BitVec 64 → Prop) (t : Option GPowHdr) (x : Input) (σ : RtState) (program : ProverAsm.Model.Shim.Program) (m : MachineData) (f : MachineState) : Prop :=
  BackFrom m f ∧ ∃ C : Callees (EntryTypes RunTrace Unit),
    ((∃ bytes, proveBytes C x.prog x.input program program.decoded.witness x.rho = .ok bytes) ∨ proveBytes C x.prog x.input program program.decoded.witness x.rho = .error .grindFailed ∧ x.proof = none) ∧
    CpuSharedRet (publishVocab tb off σ m m.dmem) C b.rt b.S (callMine b.S m) x program x.rho σ (callMem tb M t m.dmem) m f.data

/-- **The process has few threads**: wherever `TOPOLOGY` is set up on `r`, its count is below `2 ^ 56`. -/
def FewOn [Host] (r : Nat → MachineState) : Prop := ∀ p T, TopologyAt T (r p).data.dmem → ProverAsm.Runtime.FewThreads T

/-- **Premise 1, open on one execution: from the build's start to the end of `ood_sample`**, or to an end with a name. -/
def BuildToOod [Host] : Prop :=
  ∀ r b x R M t tb off Sw S Sc kp ke V eno, ProveRun r b x R M t tb off Sw S Sc kp ke V eno → FewOn r → ∀ i c σ program bl m z, BuildPlace r b x R M t tb off kp ke i c σ program bl m z →
    ∃ j, z ≤ j ∧ (OodPlace r b x R M t tb off kp ke i c σ program bl m z j ∨ StopAt r b tb off V eno j)

/-- **Premise 2, open: from the end of `ood_sample` to the return of `cpu::prove`**, or to an end with a name. -/
def OodToReturn [Host] : Prop :=
  ∀ r b x R M t tb off Sw S Sc kp ke V eno, ProveRun r b x R M t tb off Sw S Sc kp ke V eno → FewOn r → ∀ i c σ program bl m z j, OodPlace r b x R M t tb off kp ke i c σ program bl m z j →
    ∃ f, j ≤ f ∧ (CoreBack b tb off M t x σ program m (r f) ∨ StopAt r b tb off V eno f)

/-- **Why Prove returned at the place `n`, after a run whose stack fits.** -/
inductive LateWay [Host] (r : Nat → MachineState) (b : Ctx) (x : Input) (n : Nat) : Prop
  /-- 19: a grind found no nonce, and the specification's prover makes no proof. -/
  | grind {c f : Nat} {m : MachineData} (core : CoreCall r b c f n m) (taken : x.RateOk) (halts : ∃ ex, x.execution = .ok ex) (none : x.proof = none) (tag : fieldOf (r f).data.dmem (reg m .rdi) 0 = errTag 4)
      (status : status (r n).data = 19) (written : OutputWritten (r n).data.dmem b.outp 0 0)
  /-- 0 with the proof, or 3 with its length only. That the buffer is then as at the entry is C11.04. -/
  | proof {c f : Nat} {m : MachineData} {bytes : List UInt8} (core : CoreCall r b c f n m) (taken : x.RateOk) (halts : ∃ ex, x.execution = .ok ex)
      (tag : fieldOf (r f).data.dmem (reg m .rdi) 0 = 2 ^ 64 - 1 ∧ fieldOf (r f).data.dmem (reg m .rdi) 3 = bytes.length)
      (written : OutputWritten (r n).data.dmem b.outp bytes.length 0 ∧ if b.cap < bytes.length then status (r n).data = 3 else status (r n).data = 0 ∧ BytesAt (r n).data.dmem b.buf bytes)

/-- C11.06, Prove · **Each execution of a legal call comes to a return with its cause, or to an end with a name.** No way has the status 1 or 2. -/
def ProveReturnsClassified [Host] : Prop :=
  ∀ r b x R M t tb off Sw S Sc kp ke V eno, ProveRun r b x R M t tb off Sw S Sc kp ke V eno → FewOn r →
    ∃ n, (BackFrom b.m0 (r n) ∧ (ErrorWay r b tb x n ∨ LateWay r b x n)) ∨ StopAt r b tb off V eno n

/-- C11.07, Prove · **Each execution of a legal call comes to a return that keeps the caller's state, or to an end with a name.** -/
def ProveAbiFrame [Host] : Prop :=
  ∀ r b x R M t tb off Sw S Sc kp ke V eno, ProveRun r b x R M t tb off Sw S Sc kp ke V eno → FewOn r → ∃ n, ProveReturned b tb off M t (r n) ∨ StopAt r b tb off V eno n

end

public section

section
variable [Host] {r : Nat → MachineState} {b : Ctx} {x : Input} {R M : BitVec 64 → Prop} {t : Option GPowHdr} {tb : BitVec 64} {off Sw S Sc kp ke i c : Nat} {V : Seen} {eno : BitVec 64} {σ : RtState}
  {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock} {m : MachineData} {z j f : Nat}

/-- **From `cpu::prove`'s return after 3748 to Prove's.** -/
private theorem core_to_return (P : ProveRun r b x R M t tb off Sw S Sc kp ke V eno) (B : BuildPlace r b x R M t tb off kp ke i c σ program bl m z) (hz : z ≤ f) (h : CoreBack b tb off M t x σ program m (r f)) :
    ∃ n, LateWay r b x n ∧ ProveReturned b tb off M t (r n) := by
  obtain ⟨⟨f1, f2⟩, C, hres, hf⟩ := h
  have hl := P.listed
  have L := P.library
  have b1 := L.build
  have hlib' := contracts_up L.contracts.1 (show b.rt.budget ≤ b.S by omega)
  have hlib0 := contracts_up L.contracts.1 (Nat.le_refl _)
  obtain ⟨kd, hkd⟩ := isa_placed hl 31 rfl
  obtain ⟨kh, hkh⟩ := isa_placed hl 19 rfl
  obtain ⟨_, _, _, _, _, ex, _, _, hx, -⟩ := B.start
  have hc := B.call.entry
  have tag : ∃ rbl, ProverAsm.Model.End.ResultAt (fun e : (EntryTypes RunTrace Unit).ExecError ↦ e.pc) (fun e : (EntryTypes RunTrace Unit).ExecError ↦ e.fault) (fieldOf (r f).data.dmem (reg m .rdi)) (r f).data.dmem
      (proveBytes C x.prog x.input program program.decoded.witness x.rho) rbl := by
    obtain ⟨_, _, _, _, _, _, _, -, -, -, rbl, hr, -⟩ := hf
    exact ⟨rbl, hr⟩
  obtain ⟨A, a7, hld, a9, σ', m1', m0', L', d', Z, hM, hup, hnew, hfr⟩ := B.call.known
  obtain ⟨n, hfn, ⟨h1, h2, h3, h4, -, h6⟩, ⟨hrate, hb, r', rfl, hr, hw⟩, ⟨_, _, _, k⟩, -, -⟩ := (return_from_ret_kept (Q := fun _ ↦ True) P.legal P.objects P.link.path P.entry hlib'.2.2.2.2.2.2.2.2.1 hlib0.2.2.2.2.2.2.2.2.1
    (fun rt hf ↦ ProverX64V3Clmul.Shim.Drop.Prog.programDrop_spec (S := b.S) shimRepr hkd hkh hf (by omega)) hlib'.1
    Z hM hup hnew hfr A ⟨tabled_start (vocab_restart A.shared.shared.1), A.shared.shared.2⟩ hld a9 (fun h ↦ ⟨h, trivial⟩) ⟨f1, f2, hf⟩).along_trace P.trace rfl
  have core : CoreCall r b c f n m := ⟨⟨B.order.trans hz, hfn⟩, hc, B.call.ret, f1, f2⟩
  refine ⟨n, ?_, ⟨h1, h2⟩, h3, h4, h6, _, _, _, k.rt, k.own, k.kept, fun c hc hn ↦ (k.blocks c hc hn).1, k.kept.laterCalls P.legal P.objects k.rt.2.1 k.rt.2.2⟩
  obtain ⟨rbl, tag⟩ := tag
  rcases hres with ⟨bytes, hres⟩ | ⟨hres, hnone⟩
  · rw [hres] at tag
    refine .proof core B.taken ⟨ex, hx⟩ ⟨tag.1, tag.2.1⟩ ?_
    have hW : r'.W C b x = if b.cap < bytes.length then ⟨ProverAsm.Model.Shim.statusBufferTooSmall, bytes.length, 0, none⟩ else ⟨ProverAsm.Model.Shim.statusOk, bytes.length, 0, some bytes⟩ := by
      rw [Run.W_eq hrate, show r'.cpu C x = .ok bytes from hres]
      unfold ProverAsm.Model.Shim.proveWrites
      simp only [hb, ↓reduceIte]
    by_cases h : b.cap < bytes.length
    · rw [ite_eq_left h] at hW
      rw [hW] at hr
      exact ⟨hr.2, by rw [ite_eq_left h]; exact hr.1⟩
    · rw [ite_eq_right h] at hW
      rw [hW] at hr
      exact ⟨hr.2, by rw [ite_eq_right h]; exact ⟨hr.1, hw bytes (by rw [hW])⟩⟩
  · rw [hres] at tag
    have hW : r'.W C b x = ⟨ProverAsm.Model.Shim.statusGrindFailed, 0, 0, none⟩ := by
      rw [Run.W_eq hrate, show r'.cpu C x = .error .grindFailed from hres]
      unfold ProverAsm.Model.Shim.proveWrites
      simp only [hb, ↓reduceIte]
    rw [hW] at hr
    exact .grind core B.taken ⟨ex, hx⟩ hnone tag.1 hr.1 hr.2

/-- **Both halves at one place, from the two premises.** -/
theorem prove_returns (h1 : BuildToOod) (h2 : OodToReturn) (P : ProveRun r b x R M t tb off Sw S Sc kp ke V eno) (F : FewOn r) :
    ∃ n, ((ErrorWay r b tb x n ∨ LateWay r b x n) ∧ ProveReturned b tb off M t (r n)) ∨ StopAt r b tb off V eno n := by
  rcases prove_errors P with ⟨n, h | h | ⟨i, c, σ, program, bl, m, B⟩⟩
  · exact ⟨n, .inl ⟨.inl h.1, h.2⟩⟩
  · exact ⟨n, .inr h⟩
  obtain ⟨j, hj, O | h⟩ := h1 r b x R M t tb off Sw S Sc kp ke V eno P F i c σ program bl m n B
  swap
  · exact ⟨j, .inr h⟩
  obtain ⟨f, hf, h | h⟩ := h2 r b x R M t tb off Sw S Sc kp ke V eno P F i c σ program bl m n j O
  · obtain ⟨n', w, k⟩ := core_to_return P B (hj.trans hf) h
    exact ⟨n', .inl ⟨.inr w, k⟩⟩
  · exact ⟨f, .inr h⟩

end

theorem proveReturnsClassified_of_middle [Host] (h1 : BuildToOod) (h2 : OodToReturn) : ProveReturnsClassified := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P F ↦
  let ⟨n, h⟩ := prove_returns h1 h2 P F; ⟨n, h.imp_left fun ⟨w, k⟩ ↦ ⟨k.back, w⟩⟩

theorem proveAbiFrame_of_middle [Host] (h1 : BuildToOod) (h2 : OodToReturn) : ProveAbiFrame := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ P F ↦
  let ⟨n, h⟩ := prove_returns h1 h2 P F; ⟨n, h.imp_left And.right⟩

end

end ProverX64V3Clmul.Shim.ProveJoin

#guard_axioms ProverX64V3Clmul.Shim.ProveJoin.proveReturnsClassified_of_middle
#guard_axioms ProverX64V3Clmul.Shim.ProveJoin.proveAbiFrame_of_middle
