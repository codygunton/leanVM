module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.Frees

/-!
# `open` from its entry to the inputs' step sums (x86-64)

- `StartLib`: what this part of `open` calls, and its jobs' code;
- `open_start`: from the entry to the cut of directive `737` (`SumsCut`), or a named call was refused memory.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (DuplexSpec)
open ProverAsm.Runtime.X64.GrowOneKg (growOneSym)
open ProverX64V3Clmul.Runtime (GrowOneAbortFor)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.OpenOpen
open ProverX64V3Clmul.Mle.FillTab (stackFor)
open ProverX64V3Clmul.Mle.EqTab (frameSize)
open ProverX64V3Clmul.KeccakGkr.SlotWeights (frameBytes)
open ProverX64V3Clmul.KeccakGkr.StepSums (FoldsPlaced stackRoom L1)

set_option Elab.async false

@[expose] public section

/-- **What `open` needs up to the step sums**, for its frame at directive `k`: the C library and the runtime with `S` bytes of stack, `slot_weights` with `Sw`, the two dispatches' claims with `Sj`. -/
structure StartLib [Host] (k : Nat) (c : OCall) (S Sw Sc Sj Sb kf kn kg ks k3 : Nat) : Prop where
  code : Placed openCode k
  lib : Lib c S
  realloc : ReallocSpec c.rt S
  grow : GrowOneAbortFor growOneSym 24 8 c.rt S
  rustAlloc : RustAllocSpec c.rt S
  tls : TlsGetAddrSpec c.rt S c.X.tb
  plt : PltJmp "__tls_get_addr"
  duplex : DuplexSpec
  weights : SlotWeightsAbort c.rt Sw Sc c.X
  room : 160 ≤ Sc ∧ frameSize + stackFor 1 Sc ≤ Sw ∧ Fits c (Sw + frameBytes)
  site : SiteLib c Sj
  jobs : JobsAt kf kn kg ks
  sums : Placed OpenStepSumsClosure03.code k3
  groups : FoldsPlaced
  claims : 216 + ProverX64V3Clmul.BitFold.newStack Sb ≤ Sj ∧ c.rt.budget ≤ Sb ∧ stackRoom L1 c.rt.budget Sj
  vts : NoWrap (addrOf foldK.vt) (vtableCall + 8) ∧ NoWrap (addrOf sumK.vt) (vtableCall + 8)

end

public section

variable [Host] {k S Sw Sc Sj Sb kf kn kg ks k3 : Nat} {c : OCall} {st : MachineState}

/-- **`open` from its entry to the step sums.** -/
theorem open_start (L : StartLib k c S Sw Sc Sj Sb kf kn kg ks k3) (he : OEntry c) (h0 : st.data = c.m0) (hpc : st.pc = Host.addrOf (k + 0)) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ st'.pc = Host.addrOf (k + 737) ∧ ∃ lines inP suP σ, SumsCut c lines inP suP c.gam c.sp1 c.pf c.h.proof σ st'.data) st := by
  have hp := L.code
  refine bindR (((prologue hp he h0 hpc).bind fun _ h ↦ gamma_run L.duplex hp he h).mono fun _ h ↦ .inl h) fun s1 h1 _ ↦ ?_
  refine bindR (slotOne_run L.weights L.room.1 L.room.2.1 L.room.2.2 hp he h1) fun s2 ⟨lines, inP, σ2, h2⟩ _ ↦ ?_
  refine bindR (A := fun st' ↦ At100 k c lines inP σ2 st' ∨ ∃ s, At250 k c lines inP s σ2 st') ((first_scan hp he 63 (s := 0) rfl h2.in_ ⟨h2.r8, h2.r15, h2.rbx, h2.rax, h2.rcx, h2.r14⟩ h2.vec rfl).mono fun _ h ↦ .inl h) fun s3 h3 _ ↦ ?_
  refine bindR (A := fun st' ↦ ∃ σ, At100 k c lines inP σ st' ∨ ∃ vP C, At368 k c lines inP vP C σ st') (h3.elim (fun h ↦ .done _ (.inl ⟨_, .inl h⟩)) fun ⟨s, h⟩ ↦
    bindR (push_first L.lib hp he h) fun t1 ⟨vP, σ, g⟩ _ ↦ g.elim (fun g ↦ .done _ (.inl ⟨_, .inr ⟨_, _, g⟩⟩)) fun g ↦
      bindR ((to_286 hp he g).mono fun _ h ↦ .inl h) fun t2 g2 _ ↦ (scan_rest L.lib L.realloc hp he (64 - (s + 1)) (by have := g2.lt; omega) g2).mono fun _ h ↦ h.imp_left fun ⟨vP, C, σ, h⟩ ↦ ⟨σ, .inr ⟨vP, C, h⟩⟩) fun s4 ⟨σ4, h4⟩ _ ↦ ?_
  refine bindR (folds_head L.grow L.lib.fits L.rustAlloc L.tls L.plt L.lib.fits hp he h4) fun s5 ⟨hs, hd, ho, gs, σ5, h5⟩ _ ↦ ?_
  refine bindR (folds_run hp he L.vts.1 L.site L.jobs L.claims.1 L.claims.2.1 h5) fun s6 ⟨lines6, σ6, tn, h6⟩ _ ↦ ?_
  refine bindR (sums_head L.lib hp he h6) fun s7 ⟨suP, σ7, h7⟩ _ ↦ ?_
  refine ((sums_run hp he L.vts.2 L.site L.sums L.groups L.claims.2.2 h7).bind fun s8 ⟨lines8, σ8, h8⟩ ↦ sums_cut hp L.lib he h8).mono fun _ ⟨h, lines9, σ9, h9⟩ ↦ .inl ⟨h, lines9, inP, suP, σ9, h9⟩

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.open_start
