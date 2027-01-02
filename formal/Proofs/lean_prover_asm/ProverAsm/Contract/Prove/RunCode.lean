module

public import Bridge.ProverAsm.StatementX64.Functions
public import ProverAsm.Commit.X64.Keep.CommitCode
public import ProverAsm.Contract.Prove.LayoutPlaced
public import ProverAsm.Layout.X64.Frag.FrontPlaced
public import ProverAsm.Layout.X64.Build.Run
public import ProverAsm.Layout.X64.Build.S3.Fail
public import ProverAsm.Layout.X64.Build.S4.Fills
public import ProverX64V3Clmul.Shim.Drop.Trace.Exec
import ProverAsm.Heavy

/-!
# The placed code of the run, from the list of the ingested functions

`ListPlaced`: each function of `ProverAsm.Statement.X64.proverFunctions` is in the program. `runCode`: then every
premise on placed code of the run from Prove's entry to the commitment holds (`RunCode`): the calls to
`prove_execution`, the build, its callees, the tables' methods, `layout_of`, the drops and the commitment.

**`layout_of` also runs code that the list does not have**: the drop of a `BTreeMap<usize, u64>` and the sort of its
pairs. Their placement is a premise of its own, `MorePlaced`, on the small list `proverFunctionsMore`. The two premises
and the code of `layout_of` from them are in `LayoutPlaced`.

Each function is found by its two places in the list, so the kernel compares no names.
-/

namespace ProverAsm.Contract.Prove.PlacedCode

open NativeRustcX64 ProverAsm.Statement.X64
open ProverAsm.Bus.X64.Sort.IpnP (SortPlaced)
open ProverAsm.Commit.X64.Absorb (CodePlaced absorbCode)
open ProverAsm.Commit.X64.Keep (commitCode commitOnlyCode)
open ProverAsm.Contract.Prove.EntryImage (LayoutCode)
open ProverAsm.Layout.X64.Build

set_option Elab.async false

@[expose] public section

/-- **The premises on placed code of the run from Prove's entry to the commitment**, with `prove_execution` at `cd`.
`build` has one place of `Keccak.WitnessXor` for the two records that name it. The first three are the functions that
call `prove_execution`; the last three are the drops of the trace, of the layout and of its coordinates. -/
structure RunCode [Host] (cd : Nat) : Prop where
  entry : ∃ k, Placed ProverX64V3Clmul.Prove.LeanvmProverProve.code k
  cpuProve : ∃ k, Placed ProverX64V3Clmul.Prove.CpuProve.code k
  executeWith : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code k
  build : ∃ kt kj kR kL kn kc km kr kf kb kl, BuildCode cd kt kj kR kL kn kc km ∧ Callees1856 kr kf kb kl kn
  alloc : ∃ ka, Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka
  fills : S4.FillsCode
  layout : LayoutCode
  commit : CodePlaced commitCode
  dropTrace : ∃ k, Placed ProverX64V3Clmul.Shim.Drop.Trace.code1.code k
  dropLayout : ∃ k, Placed ProverX64V3Clmul.Witness.LayoutLayoutLayout.code k
  dropCoords : ∃ k, Placed ProverX64V3Clmul.Bus.LeafCoordVec3.code k

/-- **The premises on placed code of the run from `cpu::prove`'s entry to the build's start (118), or to its return with an error**, with `prove_execution` at `cd`. This run does not come to the instructions of `backSites` (`FrontPlaced`), so it is the same at a host with data at one of
them. -/
structure FrontCode [Host] (cd : Nat) : Prop where
  main : ProverAsm.Layout.X64.Frag.FrontPlaced cd
  cpuProve : ∃ k, Placed ProverX64V3Clmul.Prove.CpuProve.code k
  executeWith : ∃ k, Placed ProverX64V3Clmul.Execute.ExecuteExecuteWith.code k
  layout : LayoutCode
  dropTrace : ∃ k, Placed ProverX64V3Clmul.Shim.Drop.Trace.code1.code k
  dropLayout : ∃ k, Placed ProverX64V3Clmul.Witness.LayoutLayoutLayout.code k
  dropCoords : ∃ k, Placed ProverX64V3Clmul.Bus.LeafCoordVec3.code k

end

public section

variable [Host]

/-- The function at place `b` of the directory at place `a`. -/
private theorem placed_at (h : ListPlaced) (a : Nat) {b : Nat} {dir : List (String × Program)} {l : String}
    {F : Program} (ha : proverDirs[a]? = some dir) (hb : dir[b]? = some (l, F)) : ∃ k, Placed F k :=
  h (l, F) (List.mem_flatten.mpr ⟨dir, List.mem_of_getElem? ha, List.mem_of_getElem? hb⟩)

private theorem forall_cons {F : List Directive} {Fs : List (List Directive)} (h : ∃ k, Placed F k)
    (hs : CodePlaced Fs) : CodePlaced (F :: Fs) := List.forall_mem_cons.mpr ⟨h, hs⟩

private theorem busAt (h : ListPlaced) (b : Nat) {l : String} {F : Program} (hb : busFns[b]? = some (l, F)) :
    ∃ k, Placed F k := placed_at h 0 rfl hb

private theorem commitAt (h : ListPlaced) (b : Nat) {l : String} {F : Program} (hb : commitFns[b]? = some (l, F)) :
    ∃ k, Placed F k := placed_at h 1 rfl hb

private theorem executeAt (h : ListPlaced) (b : Nat) {l : String} {F : Program} (hb : executeFns[b]? = some (l, F)) :
    ∃ k, Placed F k := placed_at h 2 rfl hb

private theorem fieldAt (h : ListPlaced) (b : Nat) {l : String} {F : Program} (hb : fieldFns[b]? = some (l, F)) :
    ∃ k, Placed F k := placed_at h 3 rfl hb

private theorem isaAt (h : ListPlaced) (b : Nat) {l : String} {F : Program} (hb : isaFns[b]? = some (l, F)) :
    ∃ k, Placed F k := placed_at h 4 rfl hb

private theorem keccakAt (h : ListPlaced) (b : Nat) {l : String} {F : Program} (hb : keccakFns[b]? = some (l, F)) :
    ∃ k, Placed F k := placed_at h 5 rfl hb

private theorem keccakGkrAt (h : ListPlaced) (b : Nat) {l : String} {F : Program} (hb : keccakGkrFns[b]? = some (l, F))
    :
    ∃ k, Placed F k := placed_at h 6 rfl hb

private theorem nttAt (h : ListPlaced) (b : Nat) {l : String} {F : Program} (hb : nttFns[b]? = some (l, F)) :
    ∃ k, Placed F k := placed_at h 7 rfl hb

private theorem poolAt (h : ListPlaced) (b : Nat) {l : String} {F : Program} (hb : poolFns[b]? = some (l, F)) :
    ∃ k, Placed F k := placed_at h 8 rfl hb

private theorem proveAt (h : ListPlaced) (b : Nat) {l : String} {F : Program} (hb : proveFns[b]? = some (l, F)) :
    ∃ k, Placed F k := placed_at h 9 rfl hb

private theorem runtimeAt (h : ListPlaced) (b : Nat) {l : String} {F : Program} (hb : runtimeFns[b]? = some (l, F)) :
    ∃ k, Placed F k := placed_at h 10 rfl hb

private theorem stdAt (h : ListPlaced) (b : Nat) {l : String} {F : Program} (hb : stdFns[b]? = some (l, F)) :
    ∃ k, Placed F k := placed_at h 11 rfl hb

private theorem transcriptAt (h : ListPlaced) (b : Nat) {l : String} {F : Program} (hb : transcriptFns[b]? = some
    (l, F)) :
    ∃ k, Placed F k := placed_at h 12 rfl hb

private theorem verifierAt (h : ListPlaced) (b : Nat) {l : String} {F : Program} (hb : verifierFns[b]? = some (l, F)) :
    ∃ k, Placed F k := placed_at h 13 rfl hb

private theorem whirAt (h : ListPlaced) (b : Nat) {l : String} {F : Program} (hb : whirFns[b]? = some (l, F)) :
    ∃ k, Placed F k := placed_at h 14 rfl hb

private theorem witnessAt (h : ListPlaced) (b : Nat) {l : String} {F : Program} (hb : witnessFns[b]? = some (l, F)) :
    ∃ k, Placed F k := placed_at h 15 rfl hb

/-- **The functions of `ipnsort`** from the list. -/
theorem sortPlaced (h : ListPlaced) : SortPlaced where
  ipn := witnessAt h 18 rfl
  quick := witnessAt h 22 rfl
  small := witnessAt h 20 rfl
  heap := witnessAt h 21 rfl
  median := witnessAt h 19 rfl

/-- **The tables' methods** from the list. -/
theorem fillsCode (h : ListPlaced) : S4.FillsCode where
  setF := witnessAt h 30 rfl
  derefF := witnessAt h 31 rfl
  jumpF := witnessAt h 32 rfl
  keccakF := witnessAt h 33 rfl
  arithF := witnessAt h 34 rfl
  setT := witnessAt h 7 rfl
  derefT := witnessAt h 8 rfl
  jumpT := witnessAt h 10 rfl
  arithT := witnessAt h 9 rfl
  keccakT := witnessAt h 6 rfl
  perm := keccakAt h 0 rfl
  clmul := verifierAt h 3 rfl
  inv := fieldAt h 3 rfl
  frob := fieldAt h 8 rfl
  pad := ⟨witnessAt h 42 rfl, witnessAt h 43 rfl, witnessAt h 41 rfl, witnessAt h 44 rfl, witnessAt h 40 rfl⟩
  count := ⟨witnessAt h 39 rfl, witnessAt h 35 rfl, witnessAt h 36 rfl, witnessAt h 37 rfl, witnessAt h 38 rfl⟩

/-- The codes of the commitment's sink. -/
private theorem absorb_placed (h : ListPlaced) : CodePlaced absorbCode :=
  forall_cons (commitAt h 3 rfl)
    <| forall_cons (commitAt h 7 rfl)
    <| forall_cons (commitAt h 8 rfl)
    <| forall_cons (commitAt h 2 rfl)
    <| forall_cons (keccakAt h 2 rfl)
    <| forall_cons (keccakAt h 0 rfl)
    <| forall_cons (commitAt h 4 rfl)
    <| forall_cons (keccakAt h 1 rfl)
    <| forall_cons (whirAt h 18 rfl)
    <| forall_cons (isaAt h 27 rfl)
    <| fun _ h ↦ absurd h List.not_mem_nil

/-- The other codes of the commitment. -/
private theorem commitOnly_placed (h : ListPlaced) : CodePlaced commitOnlyCode :=
  forall_cons (proveAt h 1 rfl)
    <| forall_cons (commitAt h 6 rfl)
    <| forall_cons (commitAt h 5 rfl)
    <| forall_cons (commitAt h 9 rfl)
    <| forall_cons (nttAt h 2 rfl)
    <| forall_cons (fieldAt h 3 rfl)
    <| forall_cons (fieldAt h 8 rfl)
    <| forall_cons (nttAt h 3 rfl)
    <| forall_cons (nttAt h 27 rfl)
    <| forall_cons (nttAt h 19 rfl)
    <| forall_cons (nttAt h 25 rfl)
    <| forall_cons (nttAt h 17 rfl)
    <| forall_cons (nttAt h 8 rfl)
    <| forall_cons (nttAt h 29 rfl)
    <| forall_cons (nttAt h 26 rfl)
    <| forall_cons (nttAt h 1 rfl)
    <| forall_cons (nttAt h 21 rfl)
    <| forall_cons (nttAt h 22 rfl)
    <| forall_cons (nttAt h 23 rfl)
    <| forall_cons (nttAt h 4 rfl)
    <| forall_cons (runtimeAt h 45 rfl)
    <| forall_cons (stdAt h 1 rfl)
    <| forall_cons (stdAt h 31 rfl)
    <| forall_cons (runtimeAt h 48 rfl)
    <| forall_cons (runtimeAt h 14 rfl)
    <| forall_cons (transcriptAt h 5 rfl)
    <| forall_cons (transcriptAt h 9 rfl)
    <| forall_cons (transcriptAt h 2 rfl)
    <| forall_cons (fieldAt h 30 rfl)
    <| forall_cons (fieldAt h 22 rfl)
    <| forall_cons (fieldAt h 29 rfl)
    <| forall_cons (fieldAt h 31 rfl)
    <| forall_cons (fieldAt h 28 rfl)
    <| forall_cons (fieldAt h 27 rfl)
    <| forall_cons (fieldAt h 26 rfl)
    <| forall_cons (poolAt h 5 rfl)
    <| forall_cons (poolAt h 4 rfl)
    <| fun _ h ↦ absurd h List.not_mem_nil

/-- **The codes of the commitment and of `ood_sample`** from the list. -/
theorem commitPlaced (h : ListPlaced) : CodePlaced commitCode := fun F hF ↦
  (List.mem_append.mp hF).elim (absorb_placed h F) (commitOnly_placed h F)

/-- **Every placed-code premise of the run to the commitment** from the list, for each place `cd` of
`prove_execution`. The list lacks the functions of `MorePlaced`. -/
theorem runCode (h : ListPlaced) (e : MorePlaced) {cd : Nat}
    (hp : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd) : RunCode cd :=
  let ⟨kt, h1⟩ := poolAt h 3 rfl
  let ⟨kj, h2⟩ := witnessAt h 23 rfl
  let ⟨kR, h3⟩ := keccakGkrAt h 43 rfl
  let ⟨kL, h4⟩ := keccakGkrAt h 3 rfl
  let ⟨kn, h5⟩ := keccakAt h 3 rfl
  let ⟨kc, h6⟩ := witnessAt h 12 rfl
  let ⟨km, h7⟩ := witnessAt h 11 rfl
  let ⟨kr, c1⟩ := runtimeAt h 47 rfl
  let ⟨kf, c2⟩ := runtimeAt h 13 rfl
  let ⟨kb, c3⟩ := keccakGkrAt h 54 rfl
  let ⟨kl, c4⟩ := keccakGkrAt h 1 rfl
  { entry := proveAt h 10 rfl
    cpuProve := proveAt h 0 rfl
    executeWith := executeAt h 9 rfl
    build := ⟨kt, kj, kR, kL, kn, kc, km, kr, kf, kb, kl, ⟨hp, h1, h2, h3, h4, h5, h6, h7⟩,
      ⟨c1, c2, sortPlaced h, c3, c4, h5⟩⟩
    alloc := isaAt h 42 rfl
    fills := fillsCode h
    layout := layoutCode h e.layout
    commit := commitPlaced h
    dropTrace := executeAt h 85 rfl
    dropLayout := witnessAt h 14 rfl
    dropCoords := busAt h 61 rfl }

/-- **The placed code up to the build's start**, where `drain` and `prove_execution` are not in the list. -/
theorem frontCode (h : ListPlacedBut) (e : MorePlaced) {cd : Nat} (hp : ProverAsm.Layout.X64.Frag.FrontPlaced cd) : FrontCode cd where
  main := hp
  cpuProve := h.at_ (a := 9) (b := 0) rfl rfl (by decide) (by decide)
  executeWith := h.at_ (a := 2) (b := 9) rfl rfl (by decide) (by decide)
  layout := layoutCode h e.layout
  dropTrace := h.at_ (a := 2) (b := 85) rfl rfl (by decide) (by decide)
  dropLayout := h.at_ (a := 15) (b := 14) rfl rfl (by decide) (by decide)
  dropCoords := h.at_ (a := 0) (b := 61) rfl rfl (by decide) (by decide)

/-- `prove_execution` is in the program. -/
theorem execution_placed (h : ListPlaced) : ∃ cd, Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd :=
  proveAt h 1 rfl

/-- **The two lists give `RunCode`** at a place of `prove_execution`. -/
theorem exists_runCode (h : ListPlaced) (e : MorePlaced) : ∃ cd, RunCode cd :=
  let ⟨cd, hp⟩ := execution_placed h
  ⟨cd, runCode h e hp⟩

/-- `prove_execution` is at `cd`. -/
theorem RunCode.main {cd : Nat} (K : RunCode cd) : Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd :=
  let ⟨_, _, _, _, _, _, _, _, _, _, _, hc, _⟩ := K.build
  hc.main

theorem RunCode.front {cd : Nat} (K : RunCode cd) : FrontCode cd := ⟨K.main, K.cpuProve, K.executeWith, K.layout, K.dropTrace, K.dropLayout, K.dropCoords⟩

instance {cd : Nat} : Coe (RunCode cd) (FrontCode cd) := ⟨RunCode.front⟩

/-- The function's entry is its place. -/
theorem FrontCode.entry {cd : Nat} (K : FrontCode cd) : Kraken.label! ProverX64V3Clmul.Prove.CpuProveExecution.entryLabel = Host.addrOf (cd + 0) := K.main.take.label (j := 0) rfl

end

#guard_axioms runCode
#guard_axioms execution_placed
#guard_axioms exists_runCode

end ProverAsm.Contract.Prove.PlacedCode
