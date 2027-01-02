import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.BuildStep
import ProverAsm.Contract.Prove.ToOod
import ProverAsm.Contract.Prove.StopsNamed
import ProverAsm.Contract.Prove.ColdNamed
import ProverAsm.Contract.Prove.ReadyNames
import ProverAsm.Contract.Prove.Handoff.RetainedAll
import ProverAsm.Heavy

/-!
# 118 to 2656 in the run from `prove_execution`'s entry, each stop named

`At118At.to_built` has the whole end of the build (`BuiltFrom`), with coarse stops. `packets_retained_named` and `packets_retained_cold` name the stops, and do not say `EndAt`. **`to_built_named`** has both, and the build as one step (`BuildStep`), from one walk.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Contract.Bus.LayoutDrop (layoutBlocks)
open ProverAsm.Contract.Prove.PlacedCode (RunCode)
open ProverAsm.Model.End.Repr (CallShape callRepr)
open ProverAsm.Model.End (HeapBlock EntryTypes)
open ProverAsm.Model.Orch (Execution Blocks)
open ProverAsm.Witness.X64.Tramp.Run (runCalls)
open ProverAsm.Layout.X64.Build.Back
open ProverX64V3Clmul.Shim.ProveExec (hF LayoutPre headRepr_run)
open ProverX64V3Clmul.Runtime (holeRt withHole)
open ProverAsm.Statement.Build.X64 (GPowTablesAt)
open LeanVM LeanVM.Semantics LeanVM.Prover LeanVM.Extraction LeanVM.Protocol.Verifier

section
variable [Host] {rt : Runtime} {S Sr Sd S2 Sm Si k ka kR : Nat} {σ : RtState} {tb : BitVec 64} {off T : Nat} {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}
  {a : BuildArgs} {pool wp : BitVec 64} {sc : Scratches} {m : MachineData} {M : BitVec 64 → Prop} {iv pi : LeanVM.Protocol.Digest256} {w : BitVec 64} {hold : List (BitVec 64 × Nat)}

/-- **The end of the build**, from its start at `m`, where the pool is as `P` says with the lines `old`, and the build as a step. -/
def EndKept (rt : Runtime) (S : Nat) (σ : RtState) (P : PoolSt) (old : List (BitVec 64 × Nat)) (tb : BitVec 64) (off : Nat) (a : BuildArgs) (iv pi : LeanVM.Protocol.Digest256) (w : BitVec 64) (hold : List (BitVec 64 × Nat)) (m : MachineData)
    (σ' : RtState) (T : Nat) (pool wp : BitVec 64) (sc : Scratches) (W : ProverAsm.Model.Witness.Columns.StackWitness) (Q : BitVec 64 × BitVec 64) (m' : MachineData) : Prop :=
  EndAt rt S σ σ' T pool wp tb off sc a W Q iv pi w hold (traceBlocks m'.dmem (frameAt m' 536)) m m' ∧
    TraceEnd S σ' T pool wp (tb + addrOf workerIdDtpoffLabel) sc a W.q.toList (traceBlocks m'.dmem (frameAt m' 536)) m m' ∧
    (sc.tbs 0 = tb ∧ sc.off = off) ∧ HoleKept m m' ∧ BuildStep (InRange (frameRegion S m).1 (frameRegion S m).2) σ P old tb (buildFreed a m) m σ' T pool wp sc (witnessBlocks m'.dmem (proveBuildLoc.witness m)) m'

/-- **118 to 2656 with a pool that is ready**, each stop named. -/
theorem warm_named (K : RunCode k) (hka : Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka) (hkR : Placed ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code kR)
    (F : WarmStart rt S σ tb off prog img steps a T pool wp sc m) (hL : a.LanesHeld) (hspan : a.run.span < 2 ^ 60) (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb off)
    (hs : SeedIn S σ T pool wp tb sc iv pi w m) (hrate : 1 ≤ (reg m .r13).toNat ∧ (reg m .r13).toNat ≤ 4) (hh : ProverAsm.Contract.Prove.EntryImage.Keeps σ T pool wp sc a hold m)
    (hlt : ∀ b ∈ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m), b ∉ traceBlocks m.dmem (ProverAsm.Statement.Commit.off (proveBuildLoc.exec m) 56)) :
    Eventually (step1 Host.exe) (fun st ↦ StageStop (buildStage (runCalls kR) k ka) ⟨m, Host.addrOf (k + 118)⟩ st ∨
      st.pc = Host.addrOf (k + 2656) ∧ ∃ σ' lines W Q, EndKept rt S σ (.warm T pool wp sc) (sc.blocks T) tb off a iv pi w hold m σ' T pool wp { sc with lines := lines } W Q st.data) ⟨m, Host.addrOf (k + 118)⟩ := by
  obtain ⟨kt, kj, _, kL, kn, kc, km, kr, kf, kb, kl, hcb, hcs⟩ := K.build
  have h1 := B.pad
  have h2 := B.fillS
  have h3 := B.fillD
  have h4 := B.fillL
  have h5 : ProverAsm.Statement.Keccak.linearStack = 40984 := rfl
  refine (F.named (Sc := max Sr ProverAsm.Statement.Keccak.linearStack + 1400) (Ss := 13696) (Sp := Sr + 512) (Sl := max Sr ProverAsm.Statement.Keccak.linearStack) hL hspan B { hcb with run := hkR } hka K.fills hcs
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).mono fun st h ↦ h.imp_right fun ⟨hpc, cut, hw, hE, hQ⟩ ↦ ⟨hpc, ?_⟩
  obtain ⟨σ', lines, hB⟩ := BuildPostRtTabs.toEnd hE.1
  obtain ⟨W, E, t⟩ := WarmStart.endAt F hB hE.2 hQ hs hrate hh hlt
  exact ⟨σ', lines, W, _, E, t, ⟨F.tbs, F.offEq⟩, hE.2, warm_step F hB⟩

/-- The seed, for a runtime that owns the hole too. -/
theorem seed_hole {line : BitVec 64 × Nat} (hs : SeedIn S σ 1 pool wp tb (coldScratch tb off line) iv pi w m) : SeedIn S (withHole σ m.dmem) 1 pool wp tb (coldScratch tb off line) iv pi w m :=
  { hs with
    off := fun q hq ↦ by
      obtain ⟨⟨h1, h2⟩, h3⟩ := hs.off q hq
      refine ⟨⟨fun ho ↦ ho.elim h1 fun hf ↦ ?_, h2⟩, h3⟩
      have h6 := hs.isSome hq
      have h7 := hf.2
      rw [Option.isNone_iff_eq_none] at h7
      rw [h7] at h6
      cases h6
    offPool := blocksOffPool_one }

/-- **118 to 2656 where the build sets up a pool of `n` threads**, each stop named. -/
theorem cold_named {Ep : MachineState → Prop} (hEp : ∀ d, ProverX64V3Clmul.DispKit.PoolInitIn Ep (holeRt rt d) Si tb off) (K : RunCode k) (hka : Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka)
    (hkR : Placed ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code kR) {n : Nat} {line : BitVec 64 × Nat}
    (F : WarmStartAt (some n) rt S σ tb off prog img steps a 1 pool wp (coldScratch tb off line) m) (hL : a.LanesHeld) (hspan : a.run.span < 2 ^ 60) (B : ColdLibsDf rt S Sr Sd S2 Sm Si tb off)
    (hl : ImageLink proveImage tb) (hreads : RegionsApart (imageList tb) (buildReads proveBuildLoc m)) (hc : ColdAt proveImage rt σ tb off line m) (h2 : 2 ≤ n) (hn : n < 2 ^ 64)
    (hs : SeedIn S σ 1 pool wp tb (coldScratch tb off line) iv pi w m) (hx : ∀ q, InRegions (seedRegions w m) q → ¬ InRegions (proveImage.writable ++ proveImage.cells tb) q)
    (hrate : 1 ≤ (reg m .r13).toNat ∧ (reg m .r13).toNat ≤ 4) (hh : ProverAsm.Contract.Prove.EntryImage.Keeps σ 1 pool wp (coldScratch tb off line) a hold m)
    (hlt : ∀ b ∈ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m), b ∉ traceBlocks m.dmem (ProverAsm.Statement.Commit.off (proveBuildLoc.exec m) 56))
    (hR : ReadyState σ tb (tb + addrOf workerIdDtpoffLabel) off M m.dmem) :
    Eventually (step1 Host.exe) (fun st ↦ (StageStop (buildStage (runCalls kR) k ka) ⟨m, Host.addrOf (k + 118)⟩ st ∨ PoolStopInOf Ep (holeRt rt m.dmem) Si tb off ⟨m, Host.addrOf (k + 118)⟩ st) ∨
      st.pc = Host.addrOf (k + 2656) ∧ ∃ σ' pool' wp' sc' W Q, EndKept rt S σ (.cold line) [lineBlock line] tb off a iv pi w hold m σ' n pool' wp' sc' W Q st.data) ⟨m, Host.addrOf (k + 118)⟩ := by
  obtain ⟨kt, kj, _, kL, kn, kc, km, kr, kf, kb, kl, hcb, hcs⟩ := K.build
  have hi : ImageOffFrame S tb m := fun q ⟨r, hr, hq⟩ hx ↦ F.imageOffFrame q ⟨r, (List.mem_append.mp hr).elim (fun hr ↦ List.mem_append_left _ (prove_sub_all.all hr)) fun hr ↦ List.mem_append_right _ (prove_sub_all.cells tb hr), hq⟩ hx
  have hR := cold_ready F hc.once h2 hR
  refine (coldCx_named hEp F hL hspan hl hreads hi hc h2 hn B { hcb with run := hkR } hka K.fills hcs).mono fun st h ↦ h.imp_right fun ⟨hpc, cut, hw, hE⟩ ↦ ⟨hpc, ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hQ⟩ := id hE
  obtain ⟨σ', T', p, wp', sc', W, hEnd, t, htb, hoff, hT, hK, hY⟩ := Cx.Ended.backReady (rt := rt) (σ := σ)
    (c := coldCxS (ColdNamedStop Ep (holeRt rt m.dmem) Si k ka kR tb off ⟨m, Host.addrOf (k + 118)⟩) rt S Si off n k σ tb pool wp line prog img steps a m) rfl rfl F.hole_owned hreads hc.main
    (seed_hole hs) hx hrate (hold := hold) ⟨hh.live, hh.freed, hh.scratch, blocksOffPool_one⟩ hlt h2 hn hR hQ hE
  have hN := ended_new (σ := σ) (c := coldCxS (ColdNamedStop Ep (holeRt rt m.dmem) Si k ka kR tb off ⟨m, Host.addrOf (k + 118)⟩) rt S Si off n k σ tb pool wp line prog img steps a m) rfl hE
  obtain rfl : T' = n := hT
  exact ⟨σ', p, wp', sc', W, _, hEnd, t, ⟨htb, hoff⟩, fun q hq _ ↦ hK.ready.hole q hq, cold_step F hEnd htb hK hY hN⟩

end

section
variable {cold : Option Nat} [Host] {rt : Runtime} {S T k ka kR : Nat} {pool wp cell tb : BitVec 64} {sc : Scratches} {off unit : Nat} {R : BitVec 64 → Prop} {buf : BitVec 64} {cap : Nat} {Block : Type}
  {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock} {e : Execution (EntryTypes RunTrace Block)} {ks : Blocks} {ρ : Nat} {σ : RtState} {mx : MachineData}
  {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ} {steps : Array Step}

local notation "Hw" => warmHold σ tb T pool wp sc mx.dmem

/-- **The run from the entry `mx` has ended the build at `m2`** (`BuiltFrom`), from its start at `m1`, with the start itself (`WarmStartAt`), for the run of `prog` with the memory `img` and the steps `steps`, and the build as a step, which hands back blocks of the run and of the lanes only, and the state `d` at 69 that made the layout. -/
def BuiltKept (cold : Option Nat) (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell tb : BitVec 64) (off : Nat) (sc : Scratches) (e : Execution (EntryTypes RunTrace Block)) (program : ProverAsm.Model.Shim.Program) (ks : Blocks) (ebl kbl : List HeapBlock)
    (iv pi : LeanVM.Protocol.Digest256) (prog : LeanIsaProgram) {κ : Nat} (img : MemoryImage κ) (steps : Array Step) (mx : MachineData) (σ1 : RtState) (m1 m2 : MachineData) : Prop :=
  ∃ a σ' T' pool' wp' sc' W Q, WarmStartAt cold rt S σ1 tb off prog img steps a T pool wp sc m1 ∧ BuiltFrom cold rt (warmHold σ tb T pool wp sc mx.dmem) S σ T pool wp cell tb off sc e program ks iv pi mx a σ1 m1 σ' T' pool' wp' sc' W Q m2 ∧
    BuildStep (InRange (frameRegion S m1).1 (frameRegion S m1).2) σ1 (startPool cold T pool wp sc) (sc.blocks T) tb (buildFreed a m1) m1 σ' T' pool' wp' sc' (witnessBlocks m2.dmem (proveBuildLoc.witness m1)) m2 ∧
    (∀ b ∈ buildFreed a m1, b ∈ ebl ++ kbl) ∧ ∃ d, At118At cold rt (warmHold σ tb T pool wp sc mx.dmem) mx S σ T pool wp cell tb sc mx d σ1 m1 ∧ a.layout = proveLayoutOfLoc.layoutRs d

/-- **118 to 2656** from a state that the front reached: `BuiltKept`, or a named stop of the build's stage, or, where the process has no pool, an end in the setup of `POOL`, which ends in `Ep` only. -/
theorem to_built_named [CallShape] {Sr Sd S2 Sm Si : Nat} {d m1 : MachineData} {σ1 : RtState} {M : BitVec 64 → Prop} {Ep : MachineState → Prop} (hEp : ∀ d, ProverX64V3Clmul.DispKit.PoolInitIn Ep (holeRt rt d) Si tb off) (K : RunCode k)
    (hka : Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka) (hkR : Placed ProverX64V3Clmul.KeccakGkr.RunClosure1Closure0.code kR)
    (W : WarmBaseAt cold σ mx tb off (S + hF.P + 8) unit R buf cap T pool wp cell sc)
    (hP0 : PoolPlaced σ T pool wp cell sc mx.dmem) (hpl : 2 ≤ T → PoolPlaces σ T pool wp cell sc mx.dmem)
    (hG : PoolGiven rt σ tb off bl mx sc cold)
    (hT : GPowTablesAt σ mx.dmem) (hb : TablesBuilt mx.dmem) (hbl : BuildLink) (hpath : addrOf hrkPathError ≠ 0)
    (B : ColdLibsDf rt (S + 8) Sr Sd S2 Sm Si tb off)
    (hw : NoWrap (addrOf claimOnceVtableLabel) (vtableCallMut + 8))
    (h : ProveExecutionHeldPre Hw callRepr (runRepr Block) rt (S + hF.P + 8) σ x program bl e ks ebl kbl ρ mx)
    (hstk : ∀ b ∈ σ.live, ∀ q, InRange b.1 b.2 q → ¬ scratchRet mx (S + hF.P + 8) q)
    (hL : LayoutPre (S + hF.P + 8) σ mx) (hM : LateCaller σ mx) (hC : BuildCaller bl (ebl ++ kbl) mx)
    (hrun : RunKnownAt prog img steps e program ks)
    (hspan : ∀ g buf cap L inputs, (argsOf e g program ks buf cap L inputs).run.span < 2 ^ 60)
    (h1 : At118At cold rt Hw mx (S + 8) σ T pool wp cell tb sc mx d σ1 m1)
    (hR : ReadyState σ1 tb (tb + addrOf workerIdDtpoffLabel) off M m1.dmem) :
    Eventually (step1 Host.exe) (fun st ↦ (StageStop (buildStage (runCalls kR) k ka) ⟨m1, Host.addrOf (k + 118)⟩ st ∨ cold.isSome ∧ PoolStopInOf Ep (holeRt rt m1.dmem) Si tb off ⟨m1, Host.addrOf (k + 118)⟩ st) ∨
      st.pc = Host.addrOf (k + 2656) ∧ BuiltKept cold rt (S + 8) σ T pool wp cell tb off sc e program ks ebl kbl
        (fiatShamirIv (program.stacked.map ProverAsm.Model.Shim.kOf).toList) (publicInputDigest x.input) prog img steps mx σ1 m1 st.data) ⟨m1, Host.addrOf (k + 118)⟩ := by
  obtain ⟨-, -, hprog, -, -, -, -, hpi, hρ, hr1, hr4, hobj⟩ := h.1.1
  have hcell : cell = tb + addrOf workerIdDtpoffLabel := by rw [← W.tbs]; exact W.poolReady.cellEq
  subst hcell
  have hX := headRepr_run Block
  have hla : LiveApart σ mx.dmem := h.1.1.1.2.2.1
  have hole1 : HoleKept mx m1 := fun p hp _ ↦ h1.warm.hole p hp
  obtain ⟨a, bs, C, A, -, hI, hh, hs⟩ := runIn_of_at118 h1 h hL hC hrun
  have F := h1.start_of W hP0 hpl hT hb hbl hpath h hstk C A hI
  have hlay := A.layout
  have hfreed : ∀ b ∈ buildFreed a m1, b ∈ ebl ++ kbl := fun b hb ↦ A.perm.subset hb
  have hold : ∀ b ∈ traceBlocks m1.dmem (ProverAsm.Statement.Commit.off (proveBuildLoc.exec m1) 56), b ∈ σ.live := fun b hb ↦
    (C.old b (List.mem_append_right _ (A.perm.subset (List.mem_append_right _ hb)))).1
  have hrate : 1 ≤ (reg m1 .r13).toNat ∧ (reg m1 .r13).toNat ≤ 4 := by
    obtain ⟨-, -, -, -, hregs, -⟩ := id h1.layout
    have h13 : reg m1 .r13 = reg mx .r9 := (hregs (.r13, fun m ↦ reg m .r9) (by simp [proveLayoutOfLoc])).trans
      (h1.head.args .r9 (by simp))
    rw [h13, hρ]
    exact ⟨hr1, hr4⟩
  have hseed := h1.seedIn W hM hprog hpi (lateObjs_noWrap hobj)
  have hkeep : ProverAsm.Contract.Prove.EntryImage.Keeps σ1 T pool wp sc a [] m1 := ⟨nofun, fun _ ⟨_, hb, _⟩ ↦ (nomatch hb),
    fun _ _ ⟨_, hb, _⟩ ↦ (nomatch hb), nofun⟩
  have hnew := h1.layout_new hlay hla hold
  have hspan : a.run.span < 2 ^ 60 := let ⟨_, _, _, _, _, hs⟩ := hs; hs ▸ hspan _ _ _ _ _
  cases cold with
  | none =>
    refine (warm_named K hka hkR F hh hspan B hseed hrate hkeep hnew).mono fun st hx ↦ ?_
    rcases hx with hx | ⟨hpc, σ', lines, W', Q, E, D, ⟨e1, e2⟩, hole, hy⟩
    · exact .inl (.inl hx)
    · obtain ⟨hA, hI⟩ := E.at2656 F D e1 e2 hw
      exact .inr ⟨hpc, a, σ', T, pool, wp, _, W', Q, F, ⟨⟨d, h1⟩, hs, E, D, e1, e2, fun _ ↦ ⟨rfl, rfl, rfl, rfl⟩, nofun, hole1.trans hole, ⟨_, _, hA⟩, hI⟩, hy, hfreed, _, h1, hlay⟩
  | some nt =>
    obtain ⟨hn, line, rfl, hcold, hcal⟩ := hG
    obtain rfl : T = 1 := W.poolReady.1
    have himg := image_stack W rfl
    have hl : ImageLink proveImage tb := (W.image.imageLink hpath).prove
    have hcold1 := h1.coldAt hX h (fun r hr q hq ↦ ((himg r hr).2 q hq).2.2) hcold hl
    by_cases h2 : 2 ≤ nt
    swap
    · obtain ⟨-, -, -, -, -, -, h3⟩ := id F.ready.topo
      have h3 : 1 ≤ nt := h3
      obtain rfl : nt = 1 := by omega
      refine (warm_named K hka hkR (F.one hl) hh hspan B hseed hrate hkeep hnew).mono fun st hx ↦ ?_
      rcases hx with hx | ⟨hpc, σ', lines, W', Q, E, D, ⟨e1, e2⟩, hole, hy⟩
      · exact .inl (.inl hx)
      · obtain ⟨hA, hI⟩ := E.at2656 F D e1 e2 hw
        exact .inr ⟨hpc, a, σ', 1, pool, wp, _, W', Q, F, ⟨⟨d, h1⟩, hs, E, D, e1, e2, nofun, fun _ h ↦ Option.some.inj h, hole1.trans hole, ⟨_, _, hA⟩, hI⟩, hy.wider fun q ↦ return_one F.loader.scratch, hfreed, _, h1, hlay⟩
    refine (cold_named hEp K hka hkR F hh hspan B hl (fun q hq hx ↦ ?_) hcold1 h2 hn hseed (fun q hq hx ↦ ?_) hrate hkeep hnew hR).mono fun st hx ↦ ?_
    · exact hcal.reads q hq (h1.reads_in hX h hx)
    · refine hcal.late q hx ?_
      rwa [h1.seedRegions_eq] at hq
    rcases hx with hx | ⟨hpc, σ', p, wp', sc', W', Q, E, D, ⟨e1, e2⟩, hole, hy⟩
    · exact .inl (hx.imp_right fun h ↦ ⟨rfl, h⟩)
    · obtain ⟨hA, hI⟩ := E.at2656 F D e1 e2 hw
      exact .inr ⟨hpc, a, σ', nt, p, wp', sc', W', Q, F, ⟨⟨d, h1⟩, hs, E, D, e1, e2, nofun, fun _ h ↦ Option.some.inj h, hole1.trans hole, ⟨_, _, hA⟩, hI⟩, hy, hfreed, _, h1, hlay⟩

end

#guard_axioms to_built_named

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
