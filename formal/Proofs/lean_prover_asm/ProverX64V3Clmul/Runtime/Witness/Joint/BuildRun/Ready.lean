import ProverX64V3Clmul.Runtime.Witness.Joint.BuildRun.Cold
import ProverX64V3Clmul.Runtime.Witness.Joint.FixedTogether
import ProverAsm.Contract.Prove.RunLibs
import ProverAsm.Heavy

/-!
# The premises of the build's rows at 118 hold together, with a pool of two threads and a run with a row in each table

On the model host `host2`, where the library is code (`LibcWitness`), at the state of `Start.lean`: a ready pool of two threads, the second worker in the runtime's state.

- **`stops_premises_run`**: all premises of `buildStops` (C7.08:stopsAfter1856, part 1).
- **`build_premises_run`**: the placed code, the library's contracts from the one model library (`BuildCalls`), the stacks, `StopFacts` and `BuildPre`, with the pool's placement and `TausFit`. They are all
  premises of C7.08 (the build's return from 118), and the premises at 118 of C7.03 to C7.07, whose cuts are in `Cuts.lean`.

**What it does not show**: that a run of the prover comes to this state. Nothing here says where the library's code is.
-/

namespace ProverX64V3Clmul.Runtime.Witness.BuildRun

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness hiding pl off
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Layout ProverAsm.Contract.Bus.LayoutDrop
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.EntryProve
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Witness.WarmProve (ThreadFacts scW cellW)
open ProverAsm.Witness.LaterCall (σL)
open ProverAsm.Witness.WarmState (Seed piA heldS)
open ProverAsm.Witness.ImageWindows (proveLabels)
open ProverAsm.Witness.WriterStart (apartLabels constLabels labels_in labels_ne label_apart regionsRo_split)
open ProverAsm.Layout.X64.Build ProverAsm.Contract.Prove.PlacedCode
open ProverAsm.Witness.X64.Tramp.Run (runCalls)
open Deployment.C7.Target (BuildCalls BuildStack)

/-- The arguments, the bytes that they are read from as the start's facts name them. -/
noncomputable def argsF (s : Seed) (d : DataMem) : BuildArgs := onFoot argsS (mS s d)

section
variable [Host] [End] {G C : Label → Nat} {S B : Nat} {σ : RtState} {d : DataMem} {s : Seed}

/-- **`BuildPre` at the start**, from the image's addresses and `WarmStart`. -/
theorem pre_of_grown (H : Grown G C σ d) (hF : HostFacts G C) (hT : ThreadFacts C) (h8 : 8 ≤ S) (hS : S ≤ 0x40000) :
    BuildPre (wrt B) S σ 2 pE wE cellW tbP (scW C) proveBuildLoc (argsF s d) (mS s d) := by
  have F := warm_of_grown (s := s) (B := B) H hF hT h8 hS
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hA, hdet, h12, h13, h14, h⟩ := F.buildPre
  have hL : (argsF s d).LanesHeld := (by decide : lanesA ≠ 0)
  have ev : ProverAsm.Statement.vtableRegions buildVtables ++ ProverAsm.Statement.tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ [(ProverAsm.Statement.TranscriptTier.rcAddr, ProverAsm.Statement.TranscriptTier.rcSize)] =
      apartLabels.map fun x ↦ (addrOf x.1, x.2) := by
    rw [apartLabels, List.map_append, List.append_assoc]
    rfl
  have ec : ProverAsm.Statement.tableRegions (buildTables ++ blockLanesTables ++ runRodata ++ ProverAsm.Statement.Keccak.linearTables ++ tableFillTables ++ keccakPaddingTables) ++ [(addrOf gPowersConst, 16)] =
      constLabels.map fun x ↦ (addrOf x.1, x.2) := by
    rw [constLabels, List.map_append, List.map_map]
    rfl
  have iv : ∀ x ∈ apartLabels, x.1 ∈ proveLabels ∧ x.2 ≤ 0x4000 := fun x hx ↦ labels_in x (List.mem_append_left _ hx)
  have ic : ∀ x ∈ constLabels, x.1 ∈ proveLabels ∧ x.2 ≤ 0x4000 := fun x hx ↦ labels_in x (List.mem_append_right _ hx)
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hA.toAt hL, hdet hL, h12, h13, regionsRo_split h14 ?_ fun t ht r hr ↦ ?_, h⟩
  · rw [ev, List.pairwise_map]
    exact labels_ne.1.imp_of_mem fun hx hy hne ↦ label_apart hF (iv _ hx) (iv _ hy) hne
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (ec ▸ ht)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (ev ▸ hr)
    exact label_apart hF (ic x hx) (iv y hy) (labels_ne.2 x hx y hy)

omit [Host] [End] in
/-- **The arguments refute the build's panics.** -/
theorem stop_facts : StopFacts (argsF s d) :=
  let f := stopFacts_of_run (rows_run (P := placesN) (inputs := argsS.inputs)) layout_run admitted_run (by rw [span_run]; decide)
  ⟨f.span, f.memLen, f.rows, f.len, f.height, f.heightLt, f.window, f.memory, f.ops⟩

omit [Host] [End] in
theorem taus_fit : TausFit (argsF s d).layout := by
  have h := admitted_run (P := placesN) (inputs := argsS.inputs)
  have e := layout_run (P := placesN) (inputs := argsS.inputs)
  show TausFit (argsN placesN argsS.inputs).layout
  rw [e] at h ⊢
  exact tausFit_of_layoutOf h

end

/-! ## On the host -/

open ProverAsm.Witness.ColdLib ProverAsm.Witness.CallLabels ProverAsm.Witness.PlaceCells ProverAsm.Witness.SeqHost
open ProverAsm.Witness.Place ProverAsm.Witness.Place.All

section

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

theorem build_stack {B : Nat} (hB : B ≤ 0x10000) : BuildStack (wrt B) 0x40000 := by
  have e1 : ProverAsm.Statement.Keccak.linearStack = 40984 := rfl
  have e2 : drainFrame = 128 := rfl
  have e3 : (wrt B).budget = B := rfl
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- **The premises at 118 of the build's rows hold together**, for each seed: all premises of C7.08 (`WitnessBuildReturn`) are among them. -/
theorem build_premises_run : ∃ (rt : Runtime) (S Sw : Nat) (pool wp cell tb : BitVec 64) (k : Nat) (σ : RtState) (T : Nat) (sc : Scratches) (a : BuildArgs) (m : MachineData),
    2 ≤ T ∧ Placed ProverX64V3Clmul.Prove.CpuProveExecution.code k ∧ BuildCalls rt Sw tb cell sc.off ∧ BuildStack rt S ∧ StopFacts a ∧ TausFit a.layout ∧
      PoolPlaced σ T pool wp cell sc m.dmem ∧ sc.tbs 0 = tb ∧ BuildPre rt S σ T pool wp cell tb sc proveBuildLoc a m := by
  obtain ⟨_⟩ := ProverAsm.Witness.WarmProve.end_exists
  obtain ⟨B, Sw, hB, hc, k, hk⟩ := Cold.build_calls
  obtain ⟨σ, d, H⟩ := grown hostFacts2
  exact ⟨wrt B, 0x40000, Sw, pE, wE, cellW, tbP, k, σ, 2, scW (startOf cellsAt), argsF (default, default) d, mS (default, default) d, Nat.le_refl 2, hk, hc, build_stack hB, stop_facts, taus_fit,
    placedE H hostFacts2 ProverAsm.Witness.ColdFill.threads2, rfl, pre_of_grown H hostFacts2 ProverAsm.Witness.ColdFill.threads2 (by decide) (Nat.le_refl _)⟩

/-- **The premises of `buildStops` hold together**, for each seed, with a row in each table, a page and the lanes of a `KECCAK`. -/
theorem stops_premises_run (s : Seed) : ∃ (rt : Runtime) (S Sr Sd S2 Sm Si : Nat) (σ : RtState) (tb : BitVec 64) (off' : Nat) (a : BuildArgs) (pool wp : BitVec 64) (m : MachineData)
    (cd kt kj ka kr kf kb kl kn kR kL kc km T : Nat) (sc : Scratches) (w : BitVec 64) (hold : List (BitVec 64 × Nat)),
    2 ≤ T ∧ WarmStart rt S σ tb off' progN imgN stepsN a T pool wp sc m ∧ a.LanesHeld ∧ a.run.span < 2 ^ 60 ∧ ColdLibsDf rt S Sr Sd S2 Sm Si tb off' ∧
      BuildCode cd kt kj kR kL kn kc km ∧ Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka ∧ S4.FillsCode ∧ Callees1856 kr kf kb kl kn ∧
      SeedIn S σ T pool wp tb sc s.1 s.2 w m ∧ (1 ≤ (reg m .r13).toNat ∧ (reg m .r13).toNat ≤ 4) ∧ hold ≠ [] ∧
      ProverAsm.Contract.Prove.EntryImage.Keeps σ T pool wp sc a hold m ∧
      ∀ b ∈ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m), b ∉ traceBlocks m.dmem (off (proveBuildLoc.exec m) 56) := by
  obtain ⟨_⟩ := ProverAsm.Witness.WarmProve.end_exists
  obtain ⟨B, Sw, h1, h2, hl, ⟨cd, hp⟩, hdk, hoff, hrc⟩ := ProverAsm.Witness.ColdFill.library_together
  have K := runCode hl more2 hp
  obtain ⟨kt, kj, kR, kL, kn, kc, km, kr, kf, kb, kl, hc, hcs⟩ := K.build
  obtain ⟨ka, hka⟩ := K.alloc
  obtain ⟨σ, m, W, W1, W2, W3, W4, W5, W6⟩ := warm_all_run (B := B) (S := B + 124488) s hostFacts2 ProverAsm.Witness.ColdFill.threads2 (by omega) (by omega)
  exact ⟨wrt B, B + 124488, _, _, _, _, _, σ, _, _, argsS, pE, wE, m, cd, kt, kj, ka, kr, kf, kb, kl, kn, kR, kL, kc, km, 2, _, piA, heldS, Nat.le_refl 2, W, W1, W2,
    ColdLibsDf.of_contracts hrc hdk (Nat.le_refl _) h2, hc, hka, K.fills, hcs, W3, W4, List.cons_ne_nil _ _, W5, W6⟩

end

#guard_axioms build_premises_run
#guard_axioms stops_premises_run

end ProverX64V3Clmul.Runtime.Witness.BuildRun
