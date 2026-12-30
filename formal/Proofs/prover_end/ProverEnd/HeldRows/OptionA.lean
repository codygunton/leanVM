import ProverAsm.FrozenTry.Old
import ProverX64V3Clmul.Execute.ExecOnce.WholeImageOf

/-!
# The frozen P.09 and P.10 with their missing premises as clauses

`P09Closed` and `P10Closed` are the texts of `P09` and `P10` with the premises `LinkClauses`, `EntryClauses` and a stack bound (P.09 also: `TABLES` is built) added
after `Calls`. No clause of the frozen texts is taken out or changed.
-/

namespace ProverAsm.Wave0.Build
open NativeRustcX64 LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Bus.LayoutDrop (layoutBlocks)
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks gPowTablesLabel)
open ProverAsm.Contract.Transcript (sizesOf ProveSizes piBytes)
open ProverAsm.Commit.X64.Ood.Entry (LateIn LendOff)
open ProverX64V3Clmul
open ProverX64V3Clmul.Execute.ExecOnce (proveAll_sameRest)

/-- **What the build asks of the linked file beside `Entry.link`**: a statement on addresses only.

- `image`: `ImageLink` for the whole list of the build's objects, not for `proveImage` only;
- `vtables`: the build's vtables, tables and constants are apart from the two vtables that a pool's thread reads at its start. -/
structure LinkClauses [Kraken.Labels] (tb : BitVec 64) : Prop where
  image : ImageLink proveImageAll tb
  vtables : BuildLink

/-- **What the build asks of the state at 118 beside `Entry`.** `callerObjs m`: the execution (296 bytes), the steps and the program (24 bytes each).

- `file`, `image`, `imageOffFrame`: `Entry`'s clauses of these names for the whole list of the build's objects;
- `objs`: the three objects are off what a run with a pool uses of the image, and off `TABLES`' buffers;
- `setup`: if this run sets the pool up, they are off the whole image;
- `record`: if the dispatcher has a thread's record, they are off it;
- `tables`: no buffer of `TABLES` is the program's block or one of the layout's;
- `layout`: no block of the layout is one that the build or the trace's drop frees;
- `threads`: a worker's thread-local bytes are off what the image fixes. -/
structure EntryClauses [Kraken.Labels] (S : Nat) (σ : RtState) (tb : BitVec 64) (tlsOff : Nat) (a : BuildArgs) (m : MachineData) : Prop where
  file : FileAt proveImageAll m.dmem
  image : ∀ r ∈ imageList tb, Mapped m.dmem r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → ¬ σ.own q ∧ ∀ b ∈ σ.live, ¬ InRange b.1 b.2 q
  imageOffFrame : RegionsApart (imageList tb) [(rspOf m - BitVec.ofNat 64 S, S + 2888)]
  objs : ∀ q, InRegions (callerObjs m) q → ¬ InRegions (warmList tb) q ∧ ¬ InRegions (gPowBlocks m.dmem) q
  setup : PoolUninit m.dmem → ∀ T, TopologyAt T m.dmem → 2 ≤ T → RegionsApart (imageList tb) (callerObjs m)
  record : ∀ T pool wp (sc : Scratches), sc.tbs 0 = tb → sc.off = tlsOff → PoolReady σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc m.dmem →
    2 ≤ T → ProverAsm.Runtime.WordAt m.dmem (onceAddr wp 0) 4 0 → RegionsApart [(threadOf m.dmem wp 0, threadBytes)] (callerObjs m)
  tables : ∀ b ∈ gPowBlocks m.dmem, b ≠ vecBlock m.dmem (proveBuildLoc.program m) 48 ∧ b ∉ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m)
  layout : ∀ b ∈ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m),
    b ∉ a.taken ++ traceBlocks m.dmem (ProverAsm.Statement.Commit.off (proveBuildLoc.exec m) 56)
  threads : ∀ T pool wp (sc : Scratches), sc.tbs 0 = tb → sc.off = tlsOff → PoolReady σ T pool wp (tb + addrOf workerIdDtpoffLabel) sc m.dmem →
    ∀ i, 0 < i → i < T → ∀ q, TlsByte sc i q → ¬ InRegions proveImageAll.fixed q

/-- The clauses are main's `BuildRest`; the loader's part follows from `Entry`. -/
theorem EntryClauses.rest [Kraken.Labels] {S : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat} {a : BuildArgs} {m : MachineData}
    (h : EntryClauses S σ tb tlsOff a m) (hl : LinkClauses tb) (hL : LoaderAt proveImage tlsOff m) : BuildRest S σ tb tlsOff a m where
  image := ⟨hl.image, h.file, ⟨fun l hx ↦ hL.got l (proveAll_sameRest.got l hx), fun l hx ↦ hL.weak l (proveAll_sameRest.weak l hx),
    fun l hx ↦ hL.tls l (proveAll_sameRest.tls l hx), hL.scratch, hL.cxa⟩, h.image, h.imageOffFrame⟩
  link := hl.vtables
  record := h.record
  objs := h.objs
  setup := h.setup
  tables := h.tables
  layout := h.layout
  threads := h.threads

/-- P.09 with its missing premises. -/
def P09Closed [Host] : Prop :=
  ∀ (rt : Runtime) (S Sr Ss Sd Si k : Nat) (σ : RtState) (tb : BitVec 64) (tlsOff : Nat)
    (x : ProverAsm.Statement.Input) (pi : BitVec 64) (κ : Nat) (img : MemoryImage κ) (steps : Array Step)
    (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData),
    Placed Prove.CpuProveExecution.code k → CodePlaced windowCode →
    Entry rt S σ tb tlsOff x pi img steps hold a m → Calls rt S Sr Ss Sd Si tb tlsOff →
    LinkClauses tb → EntryClauses S σ tb tlsOff a m →
    ProgramPowersAt σ m.dmem → rt.budget + 48 ≤ Sd →
    Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 1856) ∧ ∃ σw, WindowAt rt S σ σw tb tlsOff a m st.data) ∨ BuildStop k m st)
      ⟨m, Host.addrOf (k + 118)⟩

/-- P.10 with its missing premises. -/
def P10Closed [Host] : Prop :=
  ∀ (rt : Runtime) (S Sr Ss Sd Si S2 Sm k drop : Nat) (σ : RtState) (tb : BitVec 64) (tlsOff : Nat)
    (x : ProverAsm.Statement.Input) (pi : BitVec 64) (κ : Nat) (img : MemoryImage κ) (steps : Array Step)
    (hold : List (BitVec 64 × Nat)) (a : BuildArgs) (m : MachineData),
    Placed Prove.CpuProveExecution.code k → CodePlaced (windowCode ++ finishCode) →
    Entry rt S σ tb tlsOff x pi img steps hold a m → Calls rt S Sr Ss Sd Si tb tlsOff →
    LinkClauses tb → EntryClauses S σ tb tlsOff a m →
    rt.budget + 51608 ≤ Sd → 51888 ≤ Sd →
    FinishStacks rt S Sr Sd Si S2 Sm → MemcpySpec Sm → ProgramPowersAt σ m.dmem →
    Placed Execute.TraceTraceTrace.code drop → Sr + 56 ≤ S →
    Eventually (step1 Host.exe) (fun cut ↦ BuildStop k m cut ∨
      (cut.pc = Host.addrOf (k + 1856) ∧ ∃ σw, WindowAt rt S σ σw tb tlsOff a m cut.data ∧
        Eventually (step1 Host.exe) (fun joined ↦ BuildStop k m joined ∨
          (joined.pc = Host.addrOf (k + 2009) ∧
            ProverAsm.Statement.Commit.KsAt joined.data.dmem (stateBase cut.data)
              (keccakInputsOf a.blocks (shape a).n).toList ∧
            Eventually (step1 Host.exe) (fun stop ↦ BuildStop k m stop ∨
              (stop.pc = Host.addrOf (k + 2656) ∧ ∃ σb T pool wp sc chunk w,
                0 < chunk ∧
                ProverAsm.Model.Witness.Columns.build chunk a.fill a.run a.stackLayout = some w ∧
                TraceAt stop.data.dmem (proveBuildLoc.trace m) a.trace a.bytecodeCount a.counts ∧
                let freed := traceBlocks stop.data.dmem (proveBuildLoc.trace m)
                freed = traceBlocks m.dmem (ProverAsm.Statement.Commit.off (proveBuildLoc.exec m) 56) ∧
                PacketAt rt S σb tb tlsOff x pi a hold freed m cut.data T pool wp sc w stop.data ∧
                (ProgramPowersAt σb stop.data.dmem ∧ TablesBuilt stop.data.dmem) ∧
                LendOff σb S T pool wp (tb + addrOf workerIdDtpoffLabel) sc w.q.toList freed stop.data ∧
                Regions σb stop.data S ((proveBuildLoc.trace m, 224) :: freed) ∧
                Eventually (step1 Host.exe) (fun ret ↦ AllocationStop ret ∨
                  (ret.pc = Host.addrOf (k + 2658) ∧ ∃ σd,
                    σd.live = freed.foldl List.erase σb.live ∧
                    PacketAt rt S σd tb tlsOff x pi a hold [] m cut.data T pool wp sc w ret.data ∧
                    (ProgramPowersAt σd ret.data.dmem ∧ TablesBuilt ret.data.dmem) ∧
                    witnessBlocks ret.data.dmem (proveBuildLoc.witness m) =
                      witnessBlocks stop.data.dmem (proveBuildLoc.witness m) ∧
                    layoutBlocks a.layout ret.data.dmem (frameAt m 1896) =
                      layoutBlocks a.layout stop.data.dmem (frameAt m 1896) ∧
                    gPowBlocks ret.data.dmem = gPowBlocks stop.data.dmem)) stop)) joined)) cut))
      ⟨m, Host.addrOf (k + 118)⟩

theorem p09_closed [Host] : P09Closed :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk hcodes F C L E hpow hclaim ↦ p09 hk hcodes F C (E.rest L F.loader) hpow hclaim

theorem p10_closed [Host] : P10Closed := by
  intro rt S Sr Ss Sd Si S2 Sm k drop σ tb tlsOff x pi κ img steps hold a m hk hcodes F C L E h1 h2 K hcpyM hpow hdropc hSr
  have h := p10 hk hcodes F C K hcpyM hpow hdropc hSr (E.rest L F.loader) ⟨h1, h2⟩
  simpa only [forall_const] using h

/-- The frozen statements ask less, so they imply these. -/
theorem P09.closed [Host] (h : P09) : P09Closed :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk hc F C _ _ _ _ ↦ h _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hk hc F C

/-- The new bound makes the frozen `fillClaim` superfluous. -/
example (B Sd : Nat) (h : B + 51608 ≤ Sd) : B + 4312 ≤ Sd := by omega
/-- With the frozen `fillDrain` it gives the dispatcher 124,488 bytes at least. -/
example (S Sd : Nat) (h : 51888 ≤ Sd) (h' : 72464 + Sd + drainFrame + 8 ≤ S) : 124488 ≤ S := by simp only [drainFrame] at h'; omega

example : (1 : Nat) = 2 := rfl

#print axioms p09_closed
#print axioms p10_closed
#print axioms P09.closed
end ProverAsm.Wave0.Build
