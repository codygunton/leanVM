module

public import ProverAsm.Commit.X64.Keep.CommitCode
public import ProverAsm.Commit.X64.Ood.Placed
public import ProverAsm.Commit.X64.RunLayers.LiveRun
public import ProverAsm.Commit.X64.StandardSpec
public import ProverAsm.Commit.X64.TwiddleCorrect
public import ProverAsm.Contract.Commit.Equiv
public import ProverAsm.Runtime.SegQuiet
public import ProverX64V3Clmul.Field.Inv
public import ProverX64V3Clmul.Ntt.GatheredRun.Closed
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Heavy
import ProverAsm.Runtime.Bytes
import ProverAsm.Runtime.Fragment
import ProverAsm.Runtime.Ranges

/-!
# The fields of the trusted `Commit.X64.Theorems` that are proved

One premise places the code (`CodePlaced commitCode`). The runtime's contracts are the trusted `Contracts`.

- `twiddle_field`: the field `twiddle`, as stated.
- `standard_field`: the field `standard`, as stated, from `6648 + max S0 invStack` bytes of stack.
- `ood_field`: the field `ood`, with `RuntimeContracts` in place of `Contracts`. `ood_sample` dispatches a job whose
  claims need `claimStack S0` bytes, more than the `S0` bytes of the C library's functions. `Contracts` has `drain`'s
  contract at `S0` only.
- `runLayers_field`: the field `runLayers`, with and without a list of live rows, with premises in the form of the
  proved contract (`LayersMore`), and with the contract of `bcmp` that says that the direction flag is clear at the
  return (`BcmpSpecDf`). `BcmpSpec` in `Contracts` does not say so. `layersMore_of`: `RunLayersPre` gives `LayersMore`;
  `runLayers_spec_field`: so the field holds with `RunLayersPre` alone, with `BcmpSpecDf`.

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
open ProverX64V3Clmul.Ntt.GatheredRun (layersWide lanesOf oct_in quad_in lone_in)
open ProverAsm.Commit.X64.RunLayers.Wide (RunLayersLive RunLayersLivePre run_layers_live)

set_option Elab.async false

public section

section
variable [Kraken.Labels]

/-- **What `run_layers` needs of `memcpy`'s GOT slot and of its stack arguments**, as the proved contract states it
(`layersMore_of` gives it from `RunLayersPre`):

- `got`, `gotOff`: `memcpy`'s GOT slot holds its address, off the stack and off the buffer. The code calls `memcpy`
  through the slot;
- `args`: the return address and the stack arguments do not wrap around, and the arguments are apart from the buffer.
  The code reads them again in each sweep, after it has written the buffer. -/
structure LayersMore (S : Nat) (a : RunLayersArgs) (m : MachineData) : Prop where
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
theorem quiet_run {rt : Runtime} (hM : MemSpecs rt rt.budget) {Rd Wr : BitVec 64 → Prop} {P : MachineState → Prop}
    {st : MachineState} (h : Eventually (RunStepIn Host.exe rt.loose Rd Wr) P st) : Eventually (step1 Host.exe) P st := by
  induction h with
  | done s h => exact .done _ h
  | step s mid h _ ih =>
    rcases h with h | h
    · exact .step _ _ (Kraken.Effects.AllAcc.all (step1Acc_iff.mpr (step1In_writes h))) fun s1 hm => ih s1 hm.1
    · exact (memCall_step1 hM h).bindR fun s1 hm => ih s1 hm.1

/-- `RunLayersPre` with `LayersMore` is the entry of the proved contract, the table's dimension the last layer. -/
theorem livePre_of {S : Nat} {a : RunLayersArgs} {m : MachineData} (h : RunLayersPre rt S a m) (hM : LayersMore S a m) :
    ∃ ev tb, RunLayersLivePre S a.N ev tb a m := by
  obtain ⟨hdf, hal, hst, htab, htoff, -, ⟨ev, tb, hN, hNo, hNb⟩, hsi, hdx, hbuf, hbo, hlen, hpos, hsrc, hr9, h1, h2,
    h3, h4, hlive, hmap, -, -, ho, hf, hN63, hs⟩ := h
  exact ⟨ev, tb, {
    df := hdf, align := hal, stack := hst, tables := htab, tablesOff := htoff, got := hM.got, gotOff := hM.gotOff,
    ntt := hN, nttOff := fun r hr => ⟨hNo r hr, hNb r hr⟩, rsi := hsi, rdx := hdx, buf := hbuf, bufOff := hbo,
    len := hlen, pos := hpos, src := hsrc, r9 := hr9, args := ⟨h1, h2, h3, h4⟩, live := hlive, argsMap := hmap,
    argsOff := hM.args, layers := ⟨ho, hf, Nat.le_refl _, hN63, hs⟩ }⟩

omit [Host] in
/-- **`RunLayersPre` gives `LayersMore`**: its `GotAt` holds `memcpy`'s address in the slot, off the stack and the
buffer, and its last clauses are the stack arguments' `NoWrap` and `Apart`. -/
theorem layersMore_of [Kraken.Labels] {S : Nat} {a : RunLayersArgs} {m : MachineData} (h : RunLayersPre rt S a m) :
    LayersMore S a m := by
  obtain ⟨-, -, hst, -, -, ⟨hg, -⟩, -, -, -, -, hbo, -, -, -, -, -, -, -, -, -, -, hnw, hap, -⟩ := h
  obtain ⟨hb, hn, hs, har⟩ := hg "memcpy" (List.mem_singleton_self _)
  have hbuf := har _ (List.mem_cons_self ..)
  exact ⟨⟨gotWord_of_bytes hb, hn⟩, fun q hq => ⟨Fragment.not_scratchRet_of_offStack hst ⟨hn, hs⟩ hq,
    fun hq' => not_inRange_both hbuf hn hbo.1 hq hq'⟩, ⟨hnw, hap⟩⟩

omit [Host] in
/-- The rows that a call must leave right are rows of the sub-block. -/
theorem rowsOut_lt [Kraken.Labels] {S D : Nat} {ev tb : BitVec 64} {a : RunLayersArgs} {m : MachineData}
    (h : RunLayersLivePre S D ev tb a m) {r : Nat} (hr : r ∈ a.rowsOut) : r < 2 ^ (a.N - a.outer) := by
  have hl := h.live
  unfold RunLayersArgs.rowsOut at hr
  cases e : a.live with
  | none =>
    rw [e] at hr
    exact List.mem_range.mp hr
  | some s =>
    rw [e] at hr hl
    obtain ⟨-, -, -, -, -, hlt, -⟩ := hl
    exact hlt r hr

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

/-- **`run_layers`' field**, with `LayersMore`, and with the direction flag in `bcmp`'s contract. -/
theorem runLayers_field (hP : CodePlaced commitCode) (hC : Contracts rt S0 tb cell off) (hcmp : BcmpSpecDf S0) {S : Nat}
    (hS : S0 + 1824 ≤ S) (a : RunLayersArgs) :
    SpecOrStop (Kraken.label! runLayersLabel) (fun m => RunLayersPre rt S a m ∧ LayersMore S a m) (RunLayersPost S a) := by
  have C := CommitCode.of_placed hP
  obtain ⟨_, hpl⟩ := C.runLayers
  obtain ⟨_, hp0⟩ := C.oct
  obtain ⟨_, hp1⟩ := C.quad
  obtain ⟨_, hp2⟩ := C.lone
  obtain ⟨_, hpt⟩ := C.twiddle
  obtain ⟨N0, rfl⟩ := Nat.exists_eq_add_of_le hS
  have hL : RunLayersLive (1824 + N0) := run_layers_live (NL := 1600) hpl (oct_in hp0 hpt (Nat.le_refl _))
    (quad_in hp1 hpt (by omega)) (lone_in hp2 hpt (by omega)) (by omega)
  rw [Nat.add_assoc]
  intro m ⟨h, hX⟩
  obtain ⟨ev, tb, hpre⟩ := livePre_of h hX
  -- the steps read the runtime's budget only: here the memory functions' stack
  refine (quiet_run (rt := { rt with budget := S0 })
    (MemSpecs.of_inv (rt := rt) (S := S0) (fun σ d h => ⟨σ, d, h, fun _ hq => ⟨hq, rfl⟩⟩) (.of_contracts hC hcmp)) (hL a.N ev tb a { rt with budget := S0 }
    (fun _ => True) (fun _ => True) m hpre (fun _ _ => trivial) fun _ _ => trivial)).mono fun st h => ?_
  obtain ⟨hpc, hsp, hpost⟩ := h
  · obtain ⟨ho, hf, -, hN, hs⟩ := hpre.layers
    refine .inl ⟨hpc, hsp, fun r hr l hl => ?_, hpost.same, hpost.saved⟩
    rw [← layersWide_eq hN ho hf hs (rowsOut_lt hpre hr) hl]
    exact hpost.rows r hr l hl

/-- **`run_layers`' field from `RunLayersPre` alone**, with the direction flag in `bcmp`'s contract: `LayersMore` is
`layersMore_of`. -/
theorem runLayers_spec_field (hP : CodePlaced commitCode) (hC : Contracts rt S0 tb cell off) (hcmp : BcmpSpecDf S0)
    {S : Nat} (hS : S0 + 1824 ≤ S) : RunLayersSpec rt S := fun a m h =>
  runLayers_field hP hC hcmp hS a m ⟨h, layersMore_of h⟩

end

end

#guard_axioms twiddle_field
#guard_axioms standard_field
#guard_axioms ood_field
#guard_axioms runLayers_field
#guard_axioms layersMore_of
#guard_axioms runLayers_spec_field

end ProverAsm.Commit.X64
