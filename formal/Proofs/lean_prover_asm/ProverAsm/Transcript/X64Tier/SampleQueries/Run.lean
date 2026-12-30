module

public import ProverAsm.Transcript.X64Tier.SampleQueries.Head
public import ProverAsm.Transcript.X64Tier.SampleQueries.Inner
public import ProverAsm.Heavy

/-!
# `whir::sample_queries_ordered` on x86-64

**`sampleQueries_spec`**: `sample_queries_ordered`, placed anywhere in the program, with `malloc` and `duplex` meeting
their contracts, meets `CallSpec`: from `CallPre` it returns as `CallPost`, or it stops at `handle_error` after a null
`malloc`. The panics (a division by zero, a capacity overflow, two bounds checks) and `grow_one` are not reached.

The loops are a table of three cuts (`node`): the outer head, after the challenge, the inner head. The measure is three
times the positions left, plus the cut's place.
-/

namespace ProverAsm.Transcript.X64Tier.SampleQueries

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Whir.WhirSampleQueriesOrdered
open LeanVM.Protocol.Compile

set_option Elab.async false

public section

section
variable [Host] {k : Nat} {rt : Runtime} {Sm N D : Nat} {σ : RtState} {sp : Sponge} {pf : List UInt8}
  {os : List (List UInt8)} {ph : PsHeap} {m0 : MachineData}

/-- The loops' cuts. -/
def node : Nat → Cut2
  | 0 => hI
  | 1 => dC
  | _ => hO

/-- The facts at each cut. -/
def fact [Kraken.Labels] (rt : Runtime) (Sm N : Nat) (σ : RtState) (sp : Sponge) (pf : List UInt8) (D : Nat)
    (m0 : MachineData) : Nat → (Nat → BitVec 64) → MachineData → Prop
  | 0 => PI rt Sm N σ sp pf D m0
  | 1 => PD rt Sm N σ sp pf D m0
  | _ => PO rt Sm N σ sp pf D m0

/-- Three times the positions left, plus the cut's place. -/
def left (m0 : MachineData) (j : Nat) (g : Nat → BitVec 64) (_ : MachineData) : Nat :=
  3 * (nOf m0 - (g 28).toNat) + min j 2

/-- **The loops**: from the outer head to the return. -/
theorem loop_spec (h : CallPre rt N σ sp pf os ph D m0) (hSm : Sm + frameSize ≤ N) (hD : DuplexSpec)
    (hND : duplexStack + frameSize ≤ N) (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize (OutQ N σ m0) Hh hO (PO rt Sm N σ sp pf D m0) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (Done rt N σ sp pf os ph D m0) st := by
  have hN : frameSize ≤ N := by omega
  refine Cfg.spec2 node (fun _ ↦ Hh) (fact rt Sm N σ sp pf D m0) (left m0) (fun j g st h' ↦ ?_) (j := 2) hA
  match j, h' with
  | 0, h' =>
    refine (edgeI h hSm hp h').mono fun _ h'' ↦ h''.imp id fun h4 ↦ h4.elim
      (fun ⟨g', h3, hl1, hl2⟩ ↦ ⟨0, g', h3, ?_⟩) fun ⟨g', h3, hl1, hl2⟩ ↦ ⟨2, g', h3, ?_⟩ <;>
      simp only [left] <;> omega
  | 1, h' =>
    exact (edgeD h hN hp h').mono fun _ ⟨g', h3, he⟩ ↦ .inr ⟨0, g', h3, by simp only [left, he]; omega⟩
  | j + 2, h' =>
    exact (edgeO h hSm hD hND hp h').mono fun _ ⟨g', h3, he⟩ ↦ .inr ⟨1, g', h3, by simp only [left, he]; omega⟩

/-- **`sample_queries_ordered`'s run.** -/
theorem sampleQueries_run (hp : Placed code k) (hmal : MallocSpec rt Sm) (hD : DuplexSpec) (hSm : Sm + frameSize ≤ N)
    (hND : duplexStack + frameSize ≤ N) (h : CallPre rt N σ sp pf os ph D m0) :
    Eventually (step1 Host.exe) (fun st ↦ Done rt N σ sp pf os ph D m0 st ∨ AllocStop st)
      ⟨m0, Kraken.label! sampleQueriesSym⟩ := by
  have hl : Kraken.label! sampleQueriesSym = Host.addrOf k := hp.label (j := 0) rfl
  rw [hl]
  refine Eventually.bind (edgeE h hSm hp hmal) fun _ ⟨_, hM⟩ ↦ ?_
  exact Eventually.bind (edgeM h (by omega) hp hM) fun _ hO ↦ hO.elim (fun hf ↦ .done _ (.inr hf)) fun ⟨_, hO⟩ ↦
    (loop_spec h hSm hD hND hp hO).mono fun _ hd ↦ .inl hd

/-- **`sample_queries_ordered` meets its contract**, `malloc` and `duplex` meeting theirs. -/
theorem sampleQueries_spec (hp : Placed code k) (hmal : MallocSpec rt Sm) (hD : DuplexSpec)
    (hSm : Sm + frameSize ≤ N) (hND : duplexStack + frameSize ≤ N) : CallSpec rt N := fun _ _ _ _ _ _ _ h ↦
  sampleQueries_run hp hmal hD hSm hND h

end

#guard_axioms ProverAsm.Transcript.X64Tier.SampleQueries.sampleQueries_spec

end

end ProverAsm.Transcript.X64Tier.SampleQueries
