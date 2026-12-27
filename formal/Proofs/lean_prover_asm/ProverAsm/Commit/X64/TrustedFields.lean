module

public import ProverAsm.Commit.X64.Keep.CommitCode
public import ProverAsm.Commit.X64.Ood.Placed
public import ProverAsm.Commit.X64.StandardSpec
public import ProverAsm.Commit.X64.TwiddleCorrect
public import ProverAsm.Contract.Commit.Equiv
public import ProverAsm.Runtime.SegQuiet
public import ProverX64V3Clmul.Field.Inv
public import ProverX64V3Clmul.Ntt.GatheredRun.Closed
import ProverAsm.Heavy

/-!
# The fields of the trusted `Commit.X64.Theorems` that are proved

One premise places the code (`CodePlaced commitCode`). The runtime's contracts are the trusted `Contracts`.

- `twiddle_field`: the field `twiddle`, as stated.
- `standard_field`: the field `standard`, as stated, from `6648 + max S0 invStack` bytes of stack.
- `ood_field`: the field `ood`, with `RuntimeContracts` in place of `Contracts`. `ood_sample` dispatches a job whose
  claims need `claimStack S0` bytes, more than the `S0` bytes of the C library's functions. `Contracts` has `drain`'s
  contract at `S0` only.
- `runLayers_field`: the field `runLayers` for a call without a list of live rows, with premises that `RunLayersPre`
does not have (`LayersMore`), and with the contract of `bcmp` that says that the direction flag is clear at the return.
  `BcmpSpec` in `Contracts` does not say so.

**The fields `transform`, `rows` and `commit` have no proof here.**
-/

namespace ProverAsm.Commit.X64

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters ProverAsm.Model.Ntt
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Absorb (CodePlaced)
open ProverAsm.Commit.X64.Keep (commitCode CommitCode)
open ProverAsm.Statement.TranscriptTier (duplexStack)
open ProverAsm.Transcript.X64Tier.SampleVec (frameSize)
open ProverX64V3Clmul.Field.Inv (invStack)
open ProverX64V3Clmul.Mle.EvalPar (claimStack closedStack)
open ProverX64V3Clmul.Ntt.GatheredRun (RunLayersWide RunLayersWidePre layersWide lanesOf)

set_option Elab.async false

public section

section
variable [Kraken.Labels]

/-- **What `run_layers` needs and `RunLayersPre` does not say**, for a call without a list of live rows:

- `got`, `gotOff`: `memcpy`'s GOT slot holds its address, off the stack and off the buffer. The code calls `memcpy`
  through the slot;
- `args`: the return address and the stack arguments do not wrap around, and the arguments are apart from the buffer.
  The code reads them again in each sweep, after it has written the buffer. -/
structure LayersMore (S : Nat) (a : RunLayersArgs) (m : MachineData) : Prop where
  live : a.live = none
  got : ProverAsm.Runtime.WordAt m.dmem (gotAddr "memcpy") 8 (Kraken.label! "memcpy").toBitVec.toNat ∧
    NoWrap (gotAddr "memcpy") 8
  gotOff : ∀ q, InRange (gotAddr "memcpy") 8 q → ¬ scratchRet m S q ∧ ¬ InRange a.bufPtr (8 * a.buf.length) q
  args : NoWrap (rspOf m) 56 ∧ Apart (off (rspOf m) 8) 48 a.bufPtr (8 * a.buf.length)

end

section
variable [Host] {rt : Runtime} {S0 Sw : Nat} {tb cell : BitVec 64} {off : Nat}

/-- **`twiddle`'s field.** -/
theorem twiddle_field (hP : CodePlaced commitCode) : TwiddleSpec :=
  (CommitCode.of_placed hP).twiddle.elim fun _ h => twiddle_correct h

/-- **`standard`'s field.** -/
theorem standard_field (hP : CodePlaced commitCode) (hC : Contracts rt S0 tb cell off) {S : Nat}
    (hS : 6648 + max S0 invStack ≤ S) : StandardSpec rt S := by
  have C := CommitCode.of_placed hP
  obtain ⟨_, hpS⟩ := C.standard
  obtain ⟨_, hpI⟩ := C.f64Inv
  obtain ⟨_, hpG⟩ := C.frobenius
  obtain ⟨-, -, hmc, -, hms, -, hmal, -, -, -, hfree, -⟩ := hC
  have hi : S0 ≤ max S0 invStack := Nat.le_max_left _ _
  exact Standard.standard_spec hpS hS (Nat.le_max_right _ _) (hmal.up hi) (hmc.up hi) (hms.up hi)
    (ProverX64V3Clmul.Field.Inv.inv_spec hpI hpG) (hfree.up (by omega))

/-- **`ood_sample`'s field**, `prove_execution` placed at `k`, for workers with a stack `Sw` that holds a claim. -/
theorem ood_field (hP : CodePlaced commitCode) {k : Nat}
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k)
    (hC : RuntimeContracts rt S0 Sw tb cell off) (hSw : claimStack S0 ≤ Sw) {S : Nat}
    (hS : max (closedStack S0) (duplexStack + frameSize) + 8 ≤ S) :
    OodSpec rt S cell tb off (Host.addrOf (k + 3677)) (Host.addrOf (k + 3748)) proveOodLoc := by
  have C := CommitCode.of_placed hP
  obtain ⟨_, hpv⟩ := C.sampleVec
  obtain ⟨_, hpx⟩ := C.duplex
  obtain ⟨_, hpg⟩ := C.reserveBytes
  obtain ⟨_, hph⟩ := C.finishGrowBytes
  obtain ⟨_, hpm⟩ := C.evalPar
  obtain ⟨_, hpt⟩ := C.claimShim
  obtain ⟨_, hpr⟩ := C.evalParRow
  obtain ⟨_, hpe⟩ := C.eval
  obtain ⟨_, hpp⟩ := C.packedEq
  obtain ⟨_, hpl⟩ := C.foldLadder
  obtain ⟨_, hpf⟩ := C.fillEqTable
  obtain ⟨_, hpd⟩ := C.fillEqDoubling
  obtain ⟨_, hpj⟩ := C.claimShim2
  exact Ood.ood_spec_placed hp hpv hpx hpg hph hpm hpt hpr hpe hpp hpl hpf hpd hpj hC hSw (Nat.le_max_left _ _)
    (Nat.le_max_right _ _) hS

/-- **A run of a segment's steps is a run of the program**, from the contracts of the memory functions. -/
theorem quiet_run {rt : Runtime} (hM : MemSpecs rt.budget) {Rd Wr : BitVec 64 → Prop} {P : MachineState → Prop}
    {st : MachineState} (h : Eventually (RunStepIn Host.exe rt Rd Wr) P st) : Eventually (step1 Host.exe) P st := by
  induction h with
  | done s h => exact .done _ h
  | step s mid h _ ih =>
    rcases h with h | h
    · exact .step _ _ (Kraken.Effects.AllAcc.all (step1Acc_iff.mpr (step1In_writes h))) fun s1 hm => ih s1 hm.1
    · exact (memCall_step1 hM h).bindR fun s1 hm => ih s1 hm.1

/-- `RunLayersPre` with `LayersMore` is the entry of the proved contract, the table's dimension the last layer. -/
theorem widePre_of {S : Nat} {a : RunLayersArgs} {m : MachineData} (h : RunLayersPre S a m) (hM : LayersMore S a m) :
    ∃ ev tb, RunLayersWidePre S a.N ev tb a m := by
  obtain ⟨hdf, hal, hst, htab, htoff, ⟨ev, tb, hN, hNo, hNb⟩, hsi, hdx, hbuf, hbo, hlen, hpos, hsrc, hr9, h1, h2, h3,
    h4, hlive, hmap, ho, hf, hN63, hs⟩ := h
  refine ⟨ev, tb, ?_⟩
  rw [hM.live] at hlive
  exact {
    df := hdf, align := hal, stack := hst, tables := htab, tablesOff := htoff, got := hM.got, gotOff := hM.gotOff,
    ntt := hN, nttOff := fun r hr => ⟨hNo r hr, hNb r hr⟩, rsi := hsi, rdx := hdx, buf := hbuf, bufOff := hbo,
    len := hlen, pos := hpos, src := hsrc, r9 := hr9, args := ⟨h1, h2, h3, h4, hlive⟩, live := hM.live, argsMap := hmap,
    argsOff := hM.args, layers := ⟨ho, hf, Nat.le_refl _, hN63, hs⟩ }

omit [Host] in
/-- The rows of the proved contract are the trusted ones, the table's dimension the last layer. -/
theorem layersWide_eq {a : RunLayersArgs} (hN : a.N ≤ 63) (ho : a.outer ≤ a.first) (hf : a.first ≤ a.N)
    (hs : a.sub < 2 ^ a.outer) {r l : Nat} (hr : r < 2 ^ (a.N - a.outer)) (hl : l < a.numNtts) :
    layersWide a.N a r l =
      runLayersAt a.N a.numNtts a.first a.outer a.sub (a.src.elim a.buf (·.2)) r l := by
  refine ProverAsm.Contract.Commit.Equiv.runLayersSub_eq a.N a.numNtts a.first a.outer a.sub hN ho hf hs _ _ _
    (fun i _ j hj => ?_) r hr l hl
  cases a.src with
  | none => exact ite_eq_left hj
  | some s => exact ite_eq_left hj

/-- **`run_layers`' field for a call without a list of live rows**, with `LayersMore`, and with the direction flag
in `bcmp`'s contract. -/
theorem runLayers_field (hP : CodePlaced commitCode) (hC : Contracts rt S0 tb cell off)
    (hcmp : Spec (Kraken.label! "bcmp") (fun m => BcmpPre S0 m ∧ m.df = false)
      fun m m' => BcmpPost S0 m m' ∧ m'.df = false) {S : Nat} (hS : S0 + 1824 ≤ S) (a : RunLayersArgs) :
    SpecOrStop (Kraken.label! runLayersLabel) (fun m => RunLayersPre S a m ∧ LayersMore S a m) (RunLayersPost S a) := by
  have C := CommitCode.of_placed hP
  have hM : MemSpecs S0 := ⟨hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2.1, hcmp⟩
  obtain ⟨_, hpk⟩ := C.fill
  obtain ⟨_, hpl⟩ := C.runLayers
  obtain ⟨_, hp0⟩ := C.oct
  obtain ⟨_, hp1⟩ := C.quad
  obtain ⟨_, hp2⟩ := C.lone
  obtain ⟨_, hpt⟩ := C.twiddle
  obtain ⟨N0, rfl⟩ := Nat.exists_eq_add_of_le hS
  have hW : RunLayersWide (1824 + N0) :=
    ProverX64V3Clmul.Ntt.GatheredRun.NumPlaced.wide ⟨hpk, hpl, hp0, hp1, hp2, hpt⟩ (Nat.le_add_right _ _)
  rw [Nat.add_assoc]
  intro m ⟨h, hX⟩
  obtain ⟨ev, tb, hpre⟩ := widePre_of h hX
  -- the steps read the runtime's budget only: here the memory functions' stack
  refine (quiet_run (rt := { rt with budget := S0 }) hM (hW a.N ev tb a { rt with budget := S0 }
    (fun _ => True) (fun _ => True) m hpre (fun _ _ => trivial) fun _ _ => trivial)).mono fun st h => ?_
  rcases h with h | ⟨hpc, hsp, hpost⟩
  · exact .inr h
  · obtain ⟨ho, hf, -, hN, hs⟩ := hpre.layers
    refine .inl ⟨hpc, hsp, fun r hr l hl => ?_, hpost.same, hpost.saved⟩
    have hr' : r < 2 ^ (a.N - a.outer) := by
      unfold RunLayersArgs.rowsOut at hr
      rw [hX.live] at hr
      exact List.mem_range.mp hr
    rw [← layersWide_eq hN ho hf hs hr' hl]
    exact hpost.rows r hr' l hl

end

end

#guard_axioms twiddle_field
#guard_axioms standard_field
#guard_axioms ood_field
#guard_axioms runLayers_field

end ProverAsm.Commit.X64
