module

public import ProverX64V3Clmul.Shim.ProgramNew.Iface
public import ProverAsm.Heavy

/-!
# `Program::new`'s contract, from its phases' steps

`program_new_spec`: the steps of `Iface.lean` give `ProgramNewSpec`. The encode loop ends by
induction on the instructions left (`PArm`'s `pc < n`), the blocks' loop on the blocks left
(`PChunk`'s and `PColl`'s `cj < nBlk n`); every other step moves to a later phase.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew

open ProverAsm.Statement (AtAllocFailure allocFailureEntries)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime
open ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- A stop entry ends the run. -/
theorem done_of_stop {st : MachineState} (h : AtAllocFailure st) :
    Eventually (step1 Host.exe) (r.Done rt S) st :=
  Eventually.done _ (Or.inr h)

/-- **From `fin`, a `chunk` or `coll`**: by induction on the blocks left. -/
theorem from_chunk (h4 : ChunkStep rt S) (h5 : CollStep rt S) (h6 : FinStep rt S)
    (hr : r.Ok rt S) {cj : Nat} {st : MachineState} (h : r.In S chunk (PChunk rt r cj) st) :
    Eventually (step1 Host.exe) (r.Done rt S) st := by
  suffices H : ∀ b cj st, nBlk r.prog.length - cj ≤ b → r.In S chunk (PChunk rt r cj) st →
      Eventually (step1 Host.exe) (r.Done rt S) st from H _ cj st le_rfl h
  intro b
  induction b with
  | zero =>
    rintro cj st hb ⟨g, hA⟩
    obtain ⟨-, hlt, -⟩ := hA.p
    omega
  | succ b ih =>
    rintro cj st hb ⟨g, hA⟩
    obtain ⟨-, hlt, -⟩ := hA.p
    refine Eventually.bind (h4 r hr cj g st hA) fun st1 h1 => ?_
    rcases h1 with hs | ⟨g1, hB⟩
    · exact done_of_stop hs
    refine Eventually.bind (h5 r hr cj g1 st1 hB) fun st2 h2 => ?_
    rcases h2 with hs | hc | ⟨g2, hF⟩
    · exact done_of_stop hs
    · exact ih (cj + 1) st2 (by omega) hc
    · exact h6 r hr g2 st2 hF

/-- **From an instruction's arm**: by induction on the instructions left. -/
theorem from_arm (h1 : EncStep rt S) (h2 : ValidStep rt S) (h3 : IvStep rt S)
    (h4 : ChunkStep rt S) (h5 : CollStep rt S) (h6 : FinStep rt S) (h7 : ErrStep rt S)
    (h8 : Err87Step rt S) (hr : r.Ok rt S) {pc j : Nat} {st : MachineState}
    (h : r.In S (arm j) (PArm rt r pc j) st) : Eventually (step1 Host.exe) (r.Done rt S) st := by
  suffices H : ∀ b pc j st, r.prog.length - pc ≤ b → r.In S (arm j) (PArm rt r pc j) st →
      Eventually (step1 Host.exe) (r.Done rt S) st from H _ pc j st le_rfl h
  intro b
  induction b with
  | zero =>
    rintro pc j st hb ⟨g, hA⟩
    obtain ⟨hlt, -⟩ := hA.p
    omega
  | succ b ih =>
    rintro pc j st hb ⟨g, hA⟩
    obtain ⟨hlt, -⟩ := hA.p
    refine Eventually.bind (h1 r hr pc j g st hA) fun st1 hs1 => ?_
    rcases hs1 with hs | ⟨j', ha⟩ | ⟨g1, hV⟩ | ⟨g1, hE⟩
    · exact done_of_stop hs
    · exact ih (pc + 1) j' st1 (by omega) ha
    · refine Eventually.bind (h2 r hr g1 st1 hV) fun st2 hs2 => ?_
      rcases hs2 with hs | ⟨g2, hI⟩ | ⟨g2, hE⟩
      · exact done_of_stop hs
      · refine Eventually.bind (h3 r hr g2 st2 hI) fun st3 hs3 => ?_
        rcases hs3 with hs | hc
        · exact done_of_stop hs
        · exact from_chunk h4 h5 h6 hr hc
      · exact h7 r hr g2 st2 hE
    · exact h8 r hr g1 st1 hE

/-- **`Program::new` meets its contract**, given its phases' steps. -/
theorem program_new_spec {k : Nat} (hp : Placed code k) (h0 : EntryStep rt S)
    (h1 : EncStep rt S) (h2 : ValidStep rt S) (h3 : IvStep rt S) (h4 : ChunkStep rt S)
    (h5 : CollStep rt S) (h6 : FinStep rt S) (h7 : ErrStep rt S) (h8 : Err87Step rt S) :
    ProgramNewSpec rt S := by
  intro σ0 cbs prog hints cbl m0 hpre
  let r : Run := ⟨k, σ0, cbs, prog, hints, cbl, m0⟩
  have hr : r.Ok rt S := ⟨hp, hpre⟩
  have hl : Kraken.label! programNewLabel = Host.addrOf (k + 0) := hp.label (j := 0) rfl
  rw [hl, Nat.add_zero]
  change Eventually (step1 Host.exe) (r.Done rt S) ⟨r.m0, Host.addrOf r.k⟩
  refine Eventually.bind (h0 r hr) fun st hs => ?_
  rcases hs with hs | ⟨j, ha⟩ | ⟨g, hE⟩
  · exact done_of_stop hs
  · exact from_arm h1 h2 h3 h4 h5 h6 h7 h8 hr ha
  · exact h7 r hr g st hE

end

end

#guard_axioms program_new_spec

end ProverX64V3Clmul.Shim.ProgramNew
