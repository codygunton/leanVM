module

public import ProverAsm.Layout.X64.Build.ColdStops
public import ProverAsm.Layout.X64.Build.ColdStopsU
public import ProverAsm.Layout.X64.Build.S2BPl
public import ProverAsm.Layout.X64.Build.Back.GPow
public import ProverAsm.Contract.Prove.ColdRun
public import ProverAsm.Contract.Prove.ArgsFoot
import ProverAsm.Contract.Prove.ImageHere
import ProverAsm.Heavy

/-!
# `g_powers` on the cold route, 118 to 339, in the terms of C7.02

The build starts with no pool (`ColdBuildPre`: the start's facts as `Entry.coldStart` gives them, with `TOPOLOGY` set to
`n` threads). `first_powers_cold_at` takes main's route to 339 (`cold_339C`) to what C7.02's `FirstPowers` says there:

- the powers' table at R13 (`KsAt` of `gPowers`), RSP as at 118, the arguments in memory as at 118 (`BuildArgs.At`,
  the layout's 208 bytes in the frame at `2432(%rsp)` among them: D1's cuts keep them, `c339F`);
- with fewer than two threads or at most `4096` words, the process still with no pool (`ColdAt`) and every live block
  kept; else the pool that this run set up, ready, and every live block but the start's scratch line kept;
- the powers' buffer live, if it has a word;
- or a stop: a failed allocation, or a named end inside `POOL`'s setup that this run calls (`ColdEndStop`).

`first_powers_cold`: the same with the arguments but the layout (`BuildArgs.HeapAt`).
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Contract.Layout ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverAsm.Model.Witness.Columns (gPowers)
open ProverX64V3Clmul.DispKit (Runs PoolInitEnds callOrStop_tied eventually_runsBy)
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM

set_option Elab.async false

@[expose] public section

/-- **The build's arguments but the layout** in `d`, at the places that `loc` reads at `m`: the execution, the program
and the steps (`BuildArgs.At` without `LayoutAt`). -/
def _root_.ProverAsm.Contract.Layout.BuildArgs.HeapAt (a : BuildArgs) (loc : BuildLoc) (m : MachineData)
    (d : DataMem) : Prop :=
  ExecAt d (loc.exec m) a ∧ ProgAt d (loc.program m) a.prog ∧ BlocksAt d (loc.blocks m) a.blocksBuf a.blocks ∧
    UsizeAt d (loc.blocks m) a.blocksCap

/-- **The build's start at 118 with no pool**, `n` threads in `TOPOLOGY`, the runtime at `σ`, the arguments `a` of the
run of `prog` over `img` and `steps`, the dispatcher's block of thread-local storage at `tb`, the line `line` in its
`SCRATCH`:

- the fields of `WarmStartAt (some n)` with one thread and the dispatcher's scratch (`coldScratch`), as
  `Handoff.Entry.coldStart` gives them from main's `Entry` at 118 (`BuildCallsAt118.fillCalls_run`);
- `reads`: what the build reads is off the image (`WindowRest.image_reads`);
- `link`: the image's addresses (`CallImage.imageLink`; `ImageHere`);
- `cold`: the process with no pool (`ColdAt`; `Entry.dispatch`'s first case);
- `threads`: `n < 2 ^ 64` (`Entry.dispatch`);
- `lanes`: the arguments hold the steps' lanes (`BuildArgs.LanesHeld`; `Entry.args.lanesHeld`). -/
structure ColdBuildPre [Host] (rt : Runtime) (S : Nat) (σ : RtState) (tb : BitVec 64) (off : Nat)
    (line : BitVec 64 × Nat) (prog : LeanIsaProgram) {κ : Nat} (img : MemoryImage κ) (steps : Array Step)
    (a : BuildArgs) (n : Nat) (m : MachineData) : Prop
    extends WarmStartAt (some n) rt S σ tb off prog img steps a 1 0#64 0#64 (coldScratch tb off line) m where
  reads : RegionsApart (imageList tb) (buildReads proveBuildLoc m)
  link' : ImageLink proveImage tb
  cold : ColdAt proveImage rt σ tb off line m
  threads : n < 2 ^ 64
  lanes : a.LanesHeld

/-- **The build's start at 118 with no pool, `TOPOLOGY` set or not**: `ColdBuildPre` with `WarmStartCore` in the place of
`WarmStartAt` (with no pool, `TOPOLOGY`'s bytes data memory, set or not), and

- `front`: the build's precondition without `TOPOLOGY`'s counts (`BuildPreCore`), which the caller states as the ready
  route states `BuildPre`;
- `topo`: `TOPOLOGY` set with `n` threads (`TopologyAt`), or not set, its `Once` word `3`. -/
structure ColdBuildPreU [Host] (rt : Runtime) (S : Nat) (σ : RtState) (tb : BitVec 64) (off : Nat)
    (line : BitVec 64 × Nat) (prog : LeanIsaProgram) {κ : Nat} (img : MemoryImage κ) (steps : Array Step)
    (a : BuildArgs) (n : Nat) (m : MachineData) : Prop
    extends WarmStartCore (some n) rt S σ tb off prog img steps a 1 0#64 0#64 (coldScratch tb off line) m where
  front : BuildPreCore (some n) rt S σ 1 0#64 0#64 (tb + addrOf workerIdDtpoffLabel) tb (coldScratch tb off line)
    proveBuildLoc (onFoot a m) m
  topo : TopologyAt n m.dmem ∨ WordAt m.dmem (addrOf topologyLabel + 16#64) 4 3
  reads : RegionsApart (imageList tb) (buildReads proveBuildLoc m)
  link' : ImageLink proveImage tb
  cold : ColdAt proveImage rt σ tb off line m
  threads : n < 2 ^ 64
  lanes : a.LanesHeld

end

public section

variable [Host] {k kt : Nat} {rt : Runtime} {S Si off n : Nat} {σ0 : RtState} {tb : BitVec 64}
  {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs}
  {line : BitVec 64 × Nat} {m0 : MachineData}

/-- A byte that the arguments are read from at the start is an input off the frame, data memory there. -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.WarmStartAt.plByte {cold : Option Nat} {T : Nat}
    {pool wp : BitVec 64} {sc : Scratches}
    (F : WarmStartAt cold rt S σ0 tb off prog img steps a T pool wp sc m0) {q : BitVec 64}
    (hq : InRegions (argRegions a m0) q) : PlByte (onFoot a m0) m0 q := by
  obtain ⟨r, hr, hx⟩ := hq
  exact ⟨.inl ⟨r, hr, hx⟩, fun hf ↦ F.frameOff q ⟨_, List.mem_singleton_self _, hf⟩ ⟨r, hr, hx⟩,
    ((F.mine hr).2.2 q hx).some⟩

/-- **The arguments but the layout at a later state `d`** that keeps the bytes that they are read from. -/
theorem _root_.ProverAsm.Contract.Prove.EntryImage.WarmStartAt.heapAt {cold : Option Nat} {T : Nat}
    {pool wp : BitVec 64} {sc : Scratches}
    (F : WarmStartAt cold rt S σ0 tb off prog img steps a T pool wp sc m0) (hL : a.LanesHeld) {d : DataMem}
    (hd : ∀ q, InRegions (argRegions a m0) q → d.get? q = m0.dmem.get? q) : a.HeapAt proveBuildLoc m0 d :=
  let ⟨e, p, ⟨_, _, _, b⟩, c⟩ := heap_foot F.args d hd
  ⟨e, p, b hL, c hL⟩

/-- **`g_powers`' buffer at a cut `c339F`**: R13 holds it, with the powers, and it is live if it has a word. -/
theorem powers_at {cold : Option Nat} {rt₀ : Runtime} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
    {a : BuildArgs} {it : BitVec 64} {σ σs : RtState} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {e : MachineState}
    (h : BuildPreAt cold rt₀ S σs T pool wp cell tb sc proveBuildLoc a m0)
    (hA : AtB k σs T sc a it m0 c339F P g e) (hB : PB k it m0 g e.data) (hD : Done g e.data (nOf g))
    (hbuf : g 26 = 0 ∨ FreshK σs σ m0 (g 22, 8 * (g 26).toNat) e.data) :
    KsAt e.data.dmem (reg e.data .r13) (gPowers a.run.span).toList ∧
      (a.run.span = 0 ∨ (reg e.data .r13, 8 * a.run.span) ∈ σ.live) := by
  have h13 : reg e.data .r13 = g 22 := hA.m.regs .r13 (.var 22) rfl
  have hs := Back.span_eq h hB
  rw [h13]
  rcases hbuf with h0 | hf
  · have e0 : (g 26).toNat = 0 := by rw [h0]; rfl
    have hn : NoWrap (g 22) (8 * (g 26).toNat) := by
      show (g 22).toNat + 8 * (g 26).toNat ≤ 2 ^ 64
      have := (g 22).isLt
      omega
    exact ⟨Back.gpow_ks_of h hB hD hn, .inl (by rw [← hs, e0])⟩
  · exact ⟨Back.gpow_ks_of h hB hD hf.2.2.2.1, .inr (by rw [← hs]; exact hf.1)⟩

/-- RSP at the cut `c339F` is the start's. -/
theorem rsp_at339 {T : Nat} {sc : Scratches} {a : BuildArgs} {it : BitVec 64} {σs : RtState}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {e : MachineState}
    (hA : AtB k σs T sc a it m0 c339F P g e) : rspOf e.data = rspOf m0 := by
  refine (hA.m.regs .rsp (.ptr 0 8) rfl).trans ((eval_ptr (Fragment.region0 hA rfl e.data) 8).trans ?_)
  rw [Fragment.fragBase_add m0 (Nat.le_refl 8)]
  exact BitVec.add_zero _

/-- **C7.02's post at 339 from main's route to 339 with no pool** (`cold_339C`'s end but its stops): from the start `m0`
with no pool, `n` threads in `TOPOLOGY` (`WarmStartAt (some n)`), the process there with no pool (`ColdAt`) and the
arguments holding the steps' lanes. -/
theorem post339 {pool wp0 : BitVec 64}
    (F : WarmStartAt (some n) rt S σ0 tb off prog img steps a 1 pool wp0 (coldScratch tb off line) m0)
    (hreads : RegionsApart (imageList tb) (buildReads proveBuildLoc m0)) (hl : ImageLink proveImage tb)
    (hc : ColdAt proveImage rt σ0 tb off line m0) (hL : a.LanesHeld) {st : MachineState}
    (hx : (∃ g, AtB k σ0 1 (coldScratch tb off line) (onFoot a m0) (tb + addrOf inTaskDtpoffLabel) m0 c339F
          (PFAt (some n) rt S σ0 1 pool wp0 (tb + addrOf workerIdDtpoffLabel) (coldScratch tb off line) (onFoot a m0)
            k tb (tb + addrOf inTaskDtpoffLabel) m0) g st) ∨
        2 ≤ n ∧ MovedAt S σ0 [lineBlock line] tb off prog img steps a n line m0 fun σ1 p wp sc m1 ↦
          ∃ g, AtB k σ1 n sc (onFoot a m1) (tb + addrOf inTaskDtpoffLabel) m1 c339F
            (PF rt S σ1 n p wp (tb + addrOf workerIdDtpoffLabel) sc (onFoot a m1) k tb (tb + addrOf inTaskDtpoffLabel)
              m1) g st) :
    st.pc = Host.addrOf (k + 339) ∧ rspOf st.data = rspOf m0 ∧
      KsAt st.data.dmem (reg st.data .r13) (gPowers a.run.span).toList ∧ a.At proveBuildLoc m0 st.data.dmem ∧
      ∃ σ', ((ColdAt proveImage rt σ' tb off line st.data ∧ KeepsLive σ0 σ') ∨
          ∃ p wp sc', RtAt rt σ' st.data.dmem ∧
            PoolReady σ' n p wp (tb + addrOf workerIdDtpoffLabel) sc' st.data.dmem ∧
            ∀ b ∈ σ0.live, b ≠ lineBlock line → b ∈ σ'.live) ∧
        (a.run.span = 0 ∨ (reg st.data .r13, 8 * a.run.span) ∈ σ'.live) := by
  have hS8 := F.eight
  have hB0 := F.buildPre
  have hi : ImageOffFrame S tb m0 := fun q ⟨r, hr, hq⟩ hx ↦ F.imageOffFrame q ⟨r, (List.mem_append.mp hr).elim
    (fun h ↦ List.mem_append_left _ (prove_sub_all.all h)) (fun h ↦ List.mem_append_right _ (prove_sub_all.cells tb h)),
    hq⟩ hx
  rcases hx with ⟨g, hA⟩ | ⟨h2, rt₀, σ1, p, wp, sc, m1, esc, ereg, eword, K, W, g, hA⟩
  · -- the same start: no pool set up
    obtain ⟨hB, -, -, h87, hD, σ, P, hbuf⟩ := hA.p
    obtain ⟨hks, hlive⟩ := powers_at hB0 hA hB hD hbuf
    have hat : a.At proveBuildLoc m0 st.data.dmem := (at_foot F.args st.data.dmem fun q hq ↦ by
      rcases hq with hq | hq | ⟨b, hb, hx⟩
      · exact (quiet_pl hB0 hS8 (F.plByte hq)).same P
      · obtain ⟨i, hi, rfl⟩ := range_offset hq
        exact layout339 hB0 hA hB h87 hi
      · obtain ⟨hcr, hl⟩ := F.layout_live hb
        exact (quiet_pl hB0 hS8 ⟨.inr (.inr ⟨b, hb, hx⟩), fun hf ↦ F.frame_off_live hl hx (F.frame_of_rsp hf),
          (F.live_byte hcr hl hx).some⟩).same P).toAt hL
    exact ⟨hA.pc, rsp_at339 hA, hks, hat, σ, .inl ⟨hc.past hl hi hS8 hB0 P, P.live⟩, hlive⟩
  · -- a moved start: the pool that this run set up
    obtain ⟨hB, -, -, h87, hD, σ, P, hbuf⟩ := hA.p
    have hB1 := W.buildPre
    obtain ⟨hks, hlive⟩ := powers_at hB1 hA hB hD hbuf
    have e1 : rspOf m1 = rspOf m0 := by
      show m1.regs.get64 .rsp = m0.regs.get64 .rsp
      rw [ereg]
    have hsame : ∀ q, InRegions (argRegions a m0) q → st.data.dmem.get? q = m0.dmem.get? q := fun q hq ↦ by
      obtain ⟨r, hr, hx⟩ := hq
      have hcb := (F.mine hr).2.2 q hx
      have hc0 : InRegions (callerRegions a m0) q := ⟨r, List.mem_append_left _ hr, hx⟩
      have hfirm : Firm σ0 tb [lineBlock line] m0 q := {
        mapped := hcb.some
        own := hcb.own
        image := fun ⟨r', hr', hx'⟩ ↦ by
          have hr'' : r' ∈ imageList tb := (List.mem_append.mp hr').elim
            (fun h ↦ List.mem_append_left _ (prove_sub_all.all h)) (fun h ↦ List.mem_append_right _ (prove_sub_all.cells tb h))
          rcases List.mem_append.mp hr with hb | hb
          · exact hreads q ⟨r', hr'', hx'⟩ ⟨r, hb, hx⟩
          · exact ((F.image r' hr'').2 q hx').2 r (F.arg_live hb) hx
        gone := fun hg ↦ K.goneCaller q hg ⟨r, List.mem_cons_of_mem _ (List.mem_append_left _ hr), hx⟩ }
      have h1 : m1.dmem.get? q = m0.dmem.get? q := K.same q hfirm
      have hc1 : InRegions (callerRegions a m1) q := K.caller ▸ hc0
      have hpl : PlByte (onFoot a m1) m1 q := by
        obtain ⟨r1, hr1, hx1⟩ := hc1
        refine ⟨(List.mem_append.mp hr1).elim (fun h ↦ .inl ⟨r1, h, hx1⟩) (fun h ↦ .inr (.inr ⟨r1, h, hx1⟩)),
          fun hf ↦ F.frameOff q ⟨_, List.mem_singleton_self _, by rw [← e1]; exact hf⟩ ⟨r, hr, hx⟩, ?_⟩
        rw [h1]
        exact hcb.some
      rw [(quiet_pl hB1 hS8 hpl).same P, h1]
    have himg : ∀ {q}, InRegions (imageRegions proveImage tb) q → ∃ r ∈ imageList tb, InRange r.1 r.2 q :=
      fun ⟨r', hr', hx'⟩ ↦ ⟨r', (List.mem_append.mp hr').elim
        (fun h ↦ List.mem_append_left _ (prove_sub_all.all h)) (fun h ↦ List.mem_append_right _ (prove_sub_all.cells tb h)),
        hx'⟩
    have hlay : ∀ b ∈ ProverAsm.Contract.Bus.LayoutDrop.layoutBlocks a.layout m0.dmem (proveBuildLoc.layout m0),
        ∀ q, InRange b.1 b.2 q → st.data.dmem.get? q = m0.dmem.get? q := fun b hb q hx ↦ by
      obtain ⟨hcr, hl⟩ := F.layout_live hb
      have hcb := F.live_byte hcr hl hx
      have hfirm : Firm σ0 tb [lineBlock line] m0 q := {
        mapped := hcb.some
        own := hcb.own
        image := fun him ↦ by
          obtain ⟨r', hr', hx'⟩ := himg him
          exact ((F.image r' hr').2 q hx').2 b hl hx
        gone := fun hg ↦ K.goneCaller q hg ⟨b, List.mem_cons_of_mem _ hcr, hx⟩ }
      have h1 : m1.dmem.get? q = m0.dmem.get? q := K.same q hfirm
      have hc1 : InRegions (callerRegions a m1) q := K.caller ▸ ⟨b, hcr, hx⟩
      have hpl : PlByte (onFoot a m1) m1 q := by
        obtain ⟨r1, hr1, hx1⟩ := hc1
        refine ⟨(List.mem_append.mp hr1).elim (fun h ↦ .inl ⟨r1, h, hx1⟩) (fun h ↦ .inr (.inr ⟨r1, h, hx1⟩)),
          fun hf ↦ F.frame_off_live hl hx (F.frame_of_rsp (by rw [← e1]; exact hf)), ?_⟩
        rw [h1]
        exact hcb.some
      rw [(quiet_pl hB1 hS8 hpl).same P, h1]
    have hfr : ∀ i < 208, st.data.dmem.get? (frameAt m0 2432 + BitVec.ofNat 64 i) =
        m0.dmem.get? (frameAt m0 2432 + BitVec.ofNat 64 i) := fun i hi ↦ by
      have hF : frameAt m1 2432 = frameAt m0 2432 := by
        show rspOf m1 + BitVec.ofNat 64 2432 = rspOf m0 + BitVec.ofNat 64 2432
        rw [e1]
      have h1 := layout339 hB1 hA hB h87 hi
      rw [hF] at h1
      rw [h1]
      have hx : InRange (rspOf m0) 2888 (frameAt m0 2432 + BitVec.ofNat 64 i) := by
        show InRange (rspOf m0) 2888 (rspOf m0 + BitVec.ofNat 64 2432 + BitVec.ofNat 64 i)
        rw [ProverAsm.Runtime.add_ofNat_add]
        exact inRange_offset (by omega)
      have hxF := F.frame_of_rsp hx
      refine K.same _ {
        mapped := F.frame_isSome hxF
        own := (hB0.frame.byte (ProverAsm.Contract.Prove.EntryImage.rsp_frag hx)).1
        image := fun him ↦ by
          obtain ⟨r', hr', hx'⟩ := himg him
          exact F.imageOffFrame _ ⟨r', hr', hx'⟩ ⟨_, List.mem_singleton_self _, hxF⟩
        gone := fun hg ↦ K.goneCaller _ hg ⟨_, List.mem_cons_self, hxF⟩ }
    have hat : a.At proveBuildLoc m0 st.data.dmem := (at_foot F.args st.data.dmem fun q hq ↦ by
      rcases hq with hq | hq | ⟨b, hb, hx⟩
      · exact hsame q hq
      · obtain ⟨i, hi, rfl⟩ := range_offset hq
        exact hfr i hi
      · exact hlay b hb q hx).toAt hL
    exact ⟨hA.pc, (rsp_at339 hA).trans e1, hks, hat, σ,
      .inr ⟨p, wp, { sc with lines := sc.lines }, P.rt.1, P.rt.2.2.1, fun b hb hne ↦ P.live b (K.live b hb
        fun hg ↦ hne (List.mem_singleton.1 hg))⟩, hlive⟩

/-- **`g_powers` from the build's start (118) with no pool to `split_stack`'s start (339)**, in C7.02's terms: the
table at R13, RSP and the arguments (the layout's 208 bytes in the frame among them) as at the start, the process still
with no pool or the pool that this run set up, the buffer live; or a failed allocation, or a named end inside `POOL`'s
setup that this run calls. `StopFacts` refutes the panics. -/
theorem first_powers_cold_at (hf : StopFacts a) (hE : PoolInitEnds rt Si tb off)
    (hp : Placed code k) (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure0.code kt)
    (C : ColdBuildPre rt S σ0 tb off line prog img steps a n m0)
    (h8 : 8 ≤ Si) (hSi : Si + 8 ≤ S) {Sd Sr : Nat}
    (hd : DrainSpecMachine rt Sd (tb + addrOf workerIdDtpoffLabel) off)
    (h40 : 40 ≤ Sd) (hSd : Sd + drainFrame + 8 ≤ S) (hbud : rt.budget ≤ Sd + drainFrame) (hSr : Sr + 8 ≤ S)
    (hmal : MallocSpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr") :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 339) ∧ rspOf st.data = rspOf m0 ∧
        KsAt st.data.dmem (reg st.data .r13) (gPowers a.run.span).toList ∧ a.At proveBuildLoc m0 st.data.dmem ∧
        ∃ σ', ((ColdAt proveImage rt σ' tb off line st.data ∧ KeepsLive σ0 σ') ∨
            ∃ p wp sc', RtAt rt σ' st.data.dmem ∧
              PoolReady σ' n p wp (tb + addrOf workerIdDtpoffLabel) sc' st.data.dmem ∧
              ∀ b ∈ σ0.live, b ≠ lineBlock line → b ∈ σ'.live) ∧
          (a.run.span = 0 ∨ (reg st.data .r13, 8 * a.run.span) ∈ σ'.live)) ∨
      ColdEndStop rt Si tb off ⟨m0, Host.addrOf (k + 118)⟩ st) ⟨m0, Host.addrOf (k + 118)⟩ := by
  have F := C.toWarmStartAt
  set s0 : MachineState := ⟨m0, Host.addrOf (k + 118)⟩ with hs0
  let Stp : MachineState → Prop := fun e ↦ ColdEndStop rt Si tb off s0 e ∨ ¬ Runs Host.exe s0 e
  have hf' : StopFacts (onFoot a m0) :=
    ⟨hf.span, hf.memLen, hf.rows, hf.len, hf.height, hf.heightLt, hf.window, hf.memory, hf.ops⟩
  have : StopOk Stp (onFoot a m0) := ⟨fun _ h ↦ .inl (.inl h), .inl hf'⟩
  have : StopOkC ⟨[LibSite.c "malloc" (Host.addrOf (k + 187)) VecExit], []⟩ Stp (onFoot a m0) :=
    StopOkC.of_stopOk (fun s hs _ he ↦ by
      obtain rfl := List.mem_singleton.1 hs
      exact he) fun _ hd ↦ absurd hd List.not_mem_nil
  have hup : ProverAsm.Runtime.X64.DispSite.PoolUpAt rt Si tb off (Disp.PlAt tb off) Stp :=
    Disp.poolUpAt_placed fun σ T ↦ callOrStop_tied (hE.from (s0 := s0) σ T) fun _ h ↦ .inr ⟨σ, T, h⟩
  have H := cold_339C (G := ⟨[LibSite.c "malloc" (Host.addrOf (k + 187)) VecExit], []⟩) (Stp := Stp)
    List.mem_cons_self (fun _ h ↦ h) hp hpT F C.reads C.link' C.cold hup C.threads h8 hSi hd h40 hSd hbud hSr hmal
    htls hplt
  refine (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) H).mono fun st ⟨hx, hr⟩ ↦ ?_
  rcases hx with hx | hx
  · exact .inl (post339 F C.reads C.link' C.cold C.lanes hx)
  · exact .inr (hx.resolve_right fun hn ↦ hn hr)

/-- **`first_powers_cold_at` with the arguments but the layout** (`BuildArgs.HeapAt`). -/
theorem first_powers_cold (hf : StopFacts a) (hE : PoolInitEnds rt Si tb off)
    (hp : Placed code k) (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure0.code kt)
    (C : ColdBuildPre rt S σ0 tb off line prog img steps a n m0)
    (h8 : 8 ≤ Si) (hSi : Si + 8 ≤ S) {Sd Sr : Nat}
    (hd : DrainSpecMachine rt Sd (tb + addrOf workerIdDtpoffLabel) off)
    (h40 : 40 ≤ Sd) (hSd : Sd + drainFrame + 8 ≤ S) (hbud : rt.budget ≤ Sd + drainFrame) (hSr : Sr + 8 ≤ S)
    (hmal : MallocSpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr") :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 339) ∧ rspOf st.data = rspOf m0 ∧
        KsAt st.data.dmem (reg st.data .r13) (gPowers a.run.span).toList ∧ a.HeapAt proveBuildLoc m0 st.data.dmem ∧
        ∃ σ', ((ColdAt proveImage rt σ' tb off line st.data ∧ KeepsLive σ0 σ') ∨
            ∃ p wp sc', RtAt rt σ' st.data.dmem ∧
              PoolReady σ' n p wp (tb + addrOf workerIdDtpoffLabel) sc' st.data.dmem ∧
              ∀ b ∈ σ0.live, b ≠ lineBlock line → b ∈ σ'.live) ∧
          (a.run.span = 0 ∨ (reg st.data .r13, 8 * a.run.span) ∈ σ'.live)) ∨
      ColdEndStop rt Si tb off ⟨m0, Host.addrOf (k + 118)⟩ st) ⟨m0, Host.addrOf (k + 118)⟩ :=
  (first_powers_cold_at hf hE hp hpT C h8 hSi hd h40 hSd hbud hSr hmal htls hplt).mono fun _ h ↦
    h.imp_left fun ⟨hpc, hrsp, hks, ⟨e, p, b, c, _⟩, hσ⟩ ↦ ⟨hpc, hrsp, hks, ⟨e, p, b, c⟩, hσ⟩

/-- **With `TOPOLOGY` set, the start is `ColdBuildPre`.** -/
theorem ColdBuildPreU.set (C : ColdBuildPreU rt S σ0 tb off line prog img steps a n m0) (ht : TopologyAt n m0.dmem) :
    ColdBuildPre rt S σ0 tb off line prog img steps a n m0 :=
  ⟨C.toWarmStartCore.toAt ht, C.reads, C.link', C.cold, C.threads, C.lanes⟩

/-- **`g_powers` from the build's start (118) with no pool and `TOPOLOGY` not set to `split_stack`'s start (339)**, in
C7.02's terms: as `first_powers_cold_at`, the pool that this run set up for the `nT` threads that `TOPOLOGY`'s setup
counted; or a failed allocation, a named end inside `POOL`'s setup, or an end of `TOPOLOGY`'s setup (`TopoStopIn`), that
this run calls. `StopFacts` refutes the panics. -/
theorem first_powers_cold_atU (hf : StopFacts a) (hE : PoolInitEnds rt Si tb off)
    (hT : Topo.TopologyInitDfIn (TopologyInitEnd AtStop) rt Si tb)
    (hp : Placed code k) (hpT : Placed ProverX64V3Clmul.Pool.Closure0Closure0.code kt)
    (C : ColdBuildPreU rt S σ0 tb off line prog img steps a n m0)
    (hU : WordAt m0.dmem (addrOf topologyLabel + 16#64) 4 3)
    (h8 : 8 ≤ Si) (hSi : Si + 8 ≤ S) {Sd Sr : Nat}
    (hd : DrainSpecMachine rt Sd (tb + addrOf workerIdDtpoffLabel) off)
    (h40 : 40 ≤ Sd) (hSd : Sd + drainFrame + 8 ≤ S) (hbud : rt.budget ≤ Sd + drainFrame) (hSr : Sr + 8 ≤ S)
    (hmal : MallocSpec rt Sr) (htls : TlsGetAddrSpec rt Sr tb) (hplt : PltJmp "__tls_get_addr") :
    Eventually (step1 Host.exe) (fun st ↦ (∃ nT, st.pc = Host.addrOf (k + 339) ∧ rspOf st.data = rspOf m0 ∧
        KsAt st.data.dmem (reg st.data .r13) (gPowers a.run.span).toList ∧ a.At proveBuildLoc m0 st.data.dmem ∧
        ∃ σ', ((ColdAt proveImage rt σ' tb off line st.data ∧ KeepsLive σ0 σ') ∨
            ∃ p wp sc', RtAt rt σ' st.data.dmem ∧
              PoolReady σ' nT p wp (tb + addrOf workerIdDtpoffLabel) sc' st.data.dmem ∧
              ∀ b ∈ σ0.live, b ≠ lineBlock line → b ∈ σ'.live) ∧
          (a.run.span = 0 ∨ (reg st.data .r13, 8 * a.run.span) ∈ σ'.live)) ∨
      ColdEndStop rt Si tb off ⟨m0, Host.addrOf (k + 118)⟩ st ∨ TopoStopIn ⟨m0, Host.addrOf (k + 118)⟩ st)
      ⟨m0, Host.addrOf (k + 118)⟩ := by
  have F := C.toWarmStartCore
  set s0 : MachineState := ⟨m0, Host.addrOf (k + 118)⟩ with hs0
  let Stp : MachineState → Prop := fun e ↦ (ColdEndStop rt Si tb off s0 e ∨ TopoStopIn s0 e) ∨ ¬ Runs Host.exe s0 e
  have hf' : StopFacts (onFoot a m0) :=
    ⟨hf.span, hf.memLen, hf.rows, hf.len, hf.height, hf.heightLt, hf.window, hf.memory, hf.ops⟩
  have : StopOk Stp (onFoot a m0) := ⟨fun _ h ↦ .inl (.inl (.inl h)), .inl hf'⟩
  have : StopOkC ⟨[LibSite.c "malloc" (Host.addrOf (k + 187)) VecExit], []⟩ Stp (onFoot a m0) :=
    StopOkC.of_stopOk (fun s hs _ he ↦ by
      obtain rfl := List.mem_singleton.1 hs
      exact he) fun _ hd ↦ absurd hd List.not_mem_nil
  have hup : ProverAsm.Runtime.X64.DispSite.PoolUpAt rt Si tb off (Disp.PlAt tb off)
      (fun e ↦ ColdEndStop rt Si tb off s0 e ∨ ¬ Runs Host.exe s0 e) :=
    Disp.poolUpAt_placed fun σ T ↦ callOrStop_tied (hE.from (s0 := s0) σ T) fun _ h ↦ .inr ⟨σ, T, h⟩
  have H := cold_339CU (G := ⟨[LibSite.c "malloc" (Host.addrOf (k + 187)) VecExit], []⟩) (Stp := Stp)
    List.mem_cons_self (fun _ h ↦ h.imp_left .inl) (fun _ h ↦ h.imp_left .inr) hp hpT F C.front C.reads C.link' C.cold
    hU (topoInit_tied hT s0) hup h8 hSi hd h40 hSd hbud hSr hmal htls hplt
  refine (eventually_runsBy (R := fun _ ↦ False) (fun _ h ↦ h.elim) H).mono fun st ⟨hx, hr⟩ ↦ ?_
  rcases hx with ⟨nT, d1, -, -, hold, F1, hc1, hx⟩ | hx
  · obtain ⟨-, -, -, eExec, eReads, -⟩ := F.topoSame C.reads hold
    have hreads1 : RegionsApart (imageList tb) (buildReads proveBuildLoc { m0 with dmem := d1 }) := by
      rw [eReads]; exact C.reads
    obtain ⟨hpc, hrsp, hks, hat, σ', hσ, hlive⟩ := post339 F1 hreads1 C.link' hc1 C.lanes hx
    have hat' : a.At proveBuildLoc m0 st.data.dmem := by
      have h := hat
      unfold BuildArgs.At at h ⊢
      rw [eExec] at h
      exact h
    exact .inl ⟨nT, hpc, hrsp, hks, hat', σ', hσ, hlive⟩
  · exact .inr ((hx.resolve_right fun hn ↦ hn hr))

end

#guard_axioms post339
#guard_axioms first_powers_cold_at
#guard_axioms ColdBuildPreU.set
#guard_axioms first_powers_cold_atU
#guard_axioms first_powers_cold

end ProverAsm.Layout.X64.Build
