module

public import ProverAsm.Contract.Prove.Handoff.Start
public import ProverAsm.Contract.Prove.ColdEnv
public import ProverAsm.Contract.Prove.RunCode
public import ProverAsm.Layout.X64.Build.Back.StateWindow
import ProverAsm.Contract.Prove.ColdWindow
import ProverAsm.Contract.Prove.WindowBack
import ProverAsm.Heavy

/-!
# The build's run to its window (118 to 1856)

`window_run`: from the build's start the machine reaches 1856 with the allocated window of the `KECCAK` state (`WindowAt`), or it is at a stop of the build (`BuildStop`). It asks
nothing of the writer after 1856. Its premises beside `Entry` are the placed code, the library with its stacks (`ColdLibs`), `WindowRest`, and that `TABLES` is built.
-/

namespace ProverAsm.Contract.Prove.Handoff

open NativeRustcX64 LeanVM LeanVM.Protocol.Verifier LeanVM.Semantics LeanVM.Extraction LeanVM.Prover
open ProverAsm.Contract.Bus.LayoutDrop (layoutBlocks)
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Runtime ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 (GPowTablesAt gPowBlocks gPowTablesLabel)
open ProverAsm.Contract.Transcript (sizesOf ProveSizes piBytes)
open ProverAsm.Commit.X64.Ood.Entry (LateIn LendOff)
open ProverAsm.Statement.Commit (off)
open ProverAsm.Contract.Prove.PlacedCode (RunCode)
open ProverX64V3Clmul
open ProverAsm.Layout.X64.Build (Callees1856)
open ProverAsm.Layout.X64.Build.Back (StateWindow WindowCore windowRegions windowBase stackBuf)

public section

/-- **`WindowAt`** from the part of the build's window that names no pool, for a start `m'` with the registers of `m₀`. `hd`: the pool's state. -/
theorem window_of_core [Host] {rt rt₀ : Runtime} {S : Nat} {σ₀ σ' σ₁ σ : RtState} {tb : BitVec 64} {tlsOff : Nat} {a : BuildArgs}
    {i : BitVec 64 → Prop} {m₀ m' m₁ m : MachineData} (W : WindowCore rt S σ' σ { a with inputs := i } m' m) {cold : Option Nat} {T : Nat}
    {pool wp cell : BitVec 64} {sc : Scratches}
    (h : BuildPreAt cold rt₀ S σ₁ T pool wp cell tb sc proveBuildLoc { a with inputs := i } m₁) (hr : rspOf m' = rspOf m₀)
    (hn : (stackBuf m, 8 * frameWord m 904) ∉ σ₀.live)
    (hd : DispatchAt rt S σ tb tlsOff (windowRegions a m) m) (hs : a.blocks.size = a.trace.keccak.size) :
    WindowAt rt S σ₀ σ tb tlsOff a m₀ m := by
  have hw : (shape a).slots * (shape a).n = ProverAsm.Layout.X64.Build.Back.windowWords a := by
    have hd : LeanVM.Protocol.Verifier.keccakDepth = 12 := by decide
    show 25 * (24 / LeanVM.Protocol.Verifier.keccakDepth) * 2 ^ _ = 50 * 2 ^ _
    rw [hd]
    rfl
  unfold WindowAt
  dsimp only
  rw [hw]
  exact ⟨h.shape, h.tableVars, h.bytecodeWindow, h.rowsFit, ⟨W.nine, Nat.succ_pos _, ⟨2, rfl⟩⟩, W.height.symm, hs,
    W.rowsLe, W.tasksLe, W.rsp.trans hr, W.runtime, W.frame, W.apart, hd, W.buf, W.cap, W.len,
    W.lenLe, W.lanes, W.lanesLive, W.stackLen, W.stackLive, hn, W.stackLe, W.words, W.depth, W.log, W.rbp,
    W.rbx, W.r15, W.noWrap, W.mapped, W.aligned, W.offLanes, W.column⟩

/-- The pool's part of the window, with a pool. -/
theorem dispatch_of_state [Host] {rt : Runtime} {S : Nat} {σ₀ σ : RtState} {T : Nat} {pool wp tb : BitVec 64} {tlsOff : Nat}
    {sc : Scratches} {a : BuildArgs} {i : BitVec 64 → Prop} {m₀ m : MachineData}
    (W : StateWindow rt S σ₀ σ T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc { a with inputs := i } m₀ m)
    (htb : sc.tbs 0 = tb) (hoff : sc.off = tlsOff) (hT : T < 2 ^ 64) : DispatchAt rt S σ tb tlsOff (windowRegions a m) m :=
  .inr ⟨T, pool, wp, sc, htb, hoff, hT, W.ready, W.places,
    ⟨W.placed.scratch, W.placed.starts, W.placed.tables, W.placed.buffers⟩, W.scratch, W.offPool⟩

/-- `WindowAt` where a pool is there. -/
theorem window_of_state [Host] {rt : Runtime} {S : Nat} {σ₀ σ : RtState} {T : Nat} {pool wp tb : BitVec 64}
    {tlsOff : Nat} {sc : Scratches} {a : BuildArgs} {m₀ m : MachineData}
    (W : StateWindow rt S σ₀ σ T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc (onFoot a m₀) m₀ m)
    (h : BuildPreAt none rt S σ₀ T pool wp (tb + addrOf workerIdDtpoffLabel) tb sc proveBuildLoc (onFoot a m₀) m₀)
    (htb : sc.tbs 0 = tb) (hoff : sc.off = tlsOff) (hT : T < 2 ^ 64) (hs : a.blocks.size = a.trace.keccak.size) :
    WindowAt rt S σ₀ σ tb tlsOff a m₀ m :=
  window_of_core W.toWindowCore h rfl W.stackNew (dispatch_of_state W htb hoff hT) hs

/-- **The build's run to its window**: from 118 to 1856 with `WindowAt`, or to a stop, for every state of the pool and every count of threads. -/
theorem window_run [Host] {rt : Runtime} {S Sr Sd S2 Sm Si k : Nat} {σ : RtState} {tb : BitVec 64} {tlsOff : Nat}
    {x : ProverAsm.Statement.Input} {pi : BitVec 64} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
    {hold : List (BitVec 64 × Nat)} {a : BuildArgs} {m : MachineData} (K : RunCode k)
    (F : Entry rt S σ tb tlsOff x pi img steps hold a m) (B : ColdLibs rt S Sr Sd S2 Sm Si tb tlsOff)
    (hpow : ProgramPowersAt σ m.dmem) (R : WindowRest S σ tb tlsOff a m) :
    Eventually (step1 Host.exe) (WindowCut rt S k σ tb tlsOff a m) ⟨m, Host.addrOf (k + 118)⟩ := by
  have n1 := R.warm_reads F
  have n2 := R.tables_reads F
  have n3 := R.layout_taken F
  have h1 := B.fillB
  have h2 := B.fillD
  have h3 := B.si
  have h8 : 8 ≤ S := by omega
  obtain ⟨kt, kj, kR, kL, kn, kc, km, kr, kf, kb, kl, hcb, hcs⟩ := K.build
  obtain ⟨ka, hka⟩ := K.alloc
  have warm : ∀ {T : Nat} {pool wp : BitVec 64} {sc : Scratches}, sc.tbs 0 = tb → sc.off = tlsOff → T < 2 ^ 64 →
      WarmStart rt S σ tb tlsOff x.prog img steps a T pool wp sc m → Eventually (step1 Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 1856) ∧ ∃ σw, WindowAt rt S σ σw tb tlsOff a m st.data) ∨ BuildStop rt k tb tlsOff m st)
      ⟨m, Host.addrOf (k + 118)⟩ := fun htb hoff hT W ↦
    (W.window F.args.lanesHeld F.spanBound hcb.main hcb.gPowers hcb.padTail hka hcs B.pad B.malloc B.calloc B.realloc B.aligned
      B.free B.memset B.tls B.plt B.drain (by omega) (by omega)).mono fun cut hx ↦ by
        rcases hx with ⟨hpc, σw, hw⟩ | hx
        · exact .inl ⟨hpc, σw, window_of_state hw W.buildPre htb hoff hT F.rows.agrees.blocksSize⟩
        · exact .inr (.inl hx.failure)
  rcases F.dispatch with ⟨T, line, hT, ht, hc, ho⟩ | ⟨T, pool, wp, sc, htb, hoff, hT, hready, hplaces, hplaced, hs, hb⟩
  · have W := F.coldStart h8 hpow R.link ht hc ho n1 n2 n3 R.image
    by_cases h2 : 2 ≤ T
    swap
    · obtain ⟨-, -, -, -, -, -, h1⟩ := id ht
      obtain rfl : T = 1 := by omega
      exact warm rfl rfl hT (W.one F.link)
    refine (coldCx_window W F.args.lanesHeld F.spanBound F.link (R.image_reads F hc.once ht h2) F.imageOffFrame hc hT F.dispatcher hcb.main hcb.gPowers
      hcb.padTail hka hcs B.pad B.malloc B.calloc B.realloc B.aligned B.free B.memset B.tls B.plt B.df B.drain (by omega)
      (by omega) B.pool B.si8 B.si).mono fun cut hx ↦ ?_
    rcases hx with hx | ⟨hpc, hw⟩
    · refine .inr ?_
      rcases hx with hx | hx
      · exact .inl hx.failure
      · exact .inr ⟨hc.once, ⟨T, h2, ht⟩, Si, B.pool, hx⟩
    · refine .inl ⟨hpc, ?_⟩
      rcases Cx.Window.back (rt := rt) (σ0 := σ) rfl rfl hw with ⟨σw, w⟩ | ⟨σw, rt₀, σ1, p, wp, sc, i, m1, w, hB, hr, htb,
        hoff, hn⟩
      · exact ⟨σw, window_of_core w.toWindowCore W.buildPre rfl w.stackNew
          (.inl ⟨T, line, hT, w.topology, w.cold, fun q hq hx ↦ w.scratch q hq hx⟩) F.rows.agrees.blocksSize⟩
      · exact ⟨σw, window_of_core w.toWindowCore hB hr hn (dispatch_of_state w htb hoff hT) F.rows.agrees.blocksSize⟩
  · obtain ⟨h4, h5⟩ := R.pool F htb hoff hready (hb _ (List.mem_cons_of_mem _ (by
      simp only [List.mem_append]
      exact .inl (.inr F.programOwned))))
    exact warm htb hoff hT (F.startAt (cold := none) h8 R.link hpow htb hoff hready hplaces
      ⟨hplaced.1, hplaced.2.1, hplaced.2.2.1, hplaced.2.2.2⟩ hs hb n1 n2 n3 h4 h5 R.image)

end

#guard_axioms window_run
#guard_axioms window_of_core
#guard_axioms window_of_state

end ProverAsm.Contract.Prove.Handoff
