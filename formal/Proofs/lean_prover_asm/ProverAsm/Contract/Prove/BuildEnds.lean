module

public import ProverAsm.Contract.Prove.ColdEnv
public import ProverAsm.Contract.Prove.ColdReturn
public import ProverAsm.Contract.Prove.WarmBuild
import ProverAsm.Heavy

/-! # The build as one stage, with a pool at 118 or with none

`WarmStart.stage` is for a pool that is ready at 118. `WarmStartAt.stage`: from a start with no pool the build runs to
2656 with the end from that start (`EndAt`,
`TraceEnd`), at the pool that the run set up, or to a stop that a run from the start reaches (`ColdEndStop`). It joins `coldCx_run`
and `Cx.Ended.back`, and forgets the cuts between.

The premises on the caller are those of the end: the transcript's seed (`SeedIn`), the blocks that it keeps (`Keeps`),
the rate, and that no block of the layout is one of the trace's. -/

namespace ProverAsm.Contract.Prove.EntryImage

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Bus.LayoutDrop
open ProverAsm.Layout.X64.Build ProverAsm.Layout.X64.Build.Back
open ProverX64V3Clmul.Runtime (holeRt withHole)
open LeanVM.Prover LeanVM.Semantics LeanVM.Extraction LeanVM

public section

/-- **The seed is off the hole too**: its bytes are data memory. -/
theorem SeedIn.hole_owned [Kraken.Labels] {S T : Nat} {σ : RtState} {pool wp tb w : BitVec 64} {sc : Scratches}
    {iv pi : LeanVM.Protocol.Digest256} {m : MachineData} (h : SeedIn S σ T pool wp tb sc iv pi w m) :
    SeedIn S (withHole σ m.dmem) T pool wp tb sc iv pi w m :=
  { h with
    off := fun q hq ↦ by
      obtain ⟨⟨h1, h2⟩, h3⟩ := h.off q hq
      exact ⟨⟨fun ho ↦ ho.elim h1 fun hf ↦ not_none_of_some (h.isSome hq) hf.2, h2⟩, h3⟩ }

variable [Host] {rt : Runtime} {S Sr Sd S2 Sm Si : Nat} {σ : RtState} {tb : BitVec 64} {off n : Nat}
  {prog : LeanIsaProgram} {κ : Nat} {img : MemoryImage κ} {steps : Array Step} {a : BuildArgs} {pool wp : BitVec 64}
  {line : BitVec 64 × Nat} {m : MachineData} {cd kt kj ka kr kf kb kl kn kR kL kc km : Nat}

/-- **118 to 2656 with no pool at 118**, `n` threads detected. -/
theorem WarmStartAt.stage
    (F : WarmStartAt (some n) rt S σ tb off prog img steps a 1 pool wp (coldScratch tb off line) m)
    (hL : a.LanesHeld) (hspan : a.run.span < 2 ^ 60) (hl : ImageLink proveImage tb)
    (hreads : RegionsApart (imageList tb) (buildReads proveBuildLoc m)) (hi : ImageOffFrame S tb m)
    (hc : ColdAt proveImage rt σ tb off line m) (hn : n < 2 ^ 64) (hd : σ.tls 0 = tb)
    (C : ColdLibs rt S Sr Sd S2 Sm Si tb off) (hcode : BuildCode cd kt kj kR kL kn kc km)
    (hpA : Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka) (hfc : S4.FillsCode) (hcs : Callees1856 kr kf kb kl kn)
    {iv pi : LeanVM.Protocol.Digest256} {w : BitVec 64} {hold : List (BitVec 64 × Nat)}
    (hs : SeedIn S σ 1 pool wp tb (coldScratch tb off line) iv pi w m)
    (hx : ∀ q, InRegions (seedRegions w m) q → ¬ InRegions (proveImage.writable ++ proveImage.cells tb) q)
    (hrate : 1 ≤ (reg m .r13).toNat ∧ (reg m .r13).toNat ≤ 4)
    (hh : Keeps σ 1 pool wp (coldScratch tb off line) a hold m)
    (hlt : ∀ b ∈ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m),
      b ∉ traceBlocks m.dmem (Statement.Commit.off (proveBuildLoc.exec m) 56)) :
    Eventually (step1 Host.exe) (fun st ↦ ColdEndStop (holeRt rt m.dmem) Si tb off ⟨m, Host.addrOf (cd + 118)⟩ st ∨
      (st.pc = Host.addrOf (cd + 2656) ∧ ∃ Q σ' p wp' sc W,
        EndAt rt S σ σ' n p wp' tb off sc a W Q iv pi w hold (traceBlocks st.data.dmem (frameAt st.data 536)) m
          st.data ∧
        TraceEnd S σ' n p wp' (tb + addrOf workerIdDtpoffLabel) sc a W.q.toList
          (traceBlocks st.data.dmem (frameAt st.data 536)) m st.data ∧
        sc.tbs 0 = tb ∧ sc.off = off ∧ HoleKept m st.data)) ⟨m, Host.addrOf (cd + 118)⟩ := by
  refine (coldCx_run F hL hspan hl hreads hi hc hn hd C hcode hpA hfc hcs).bind fun cut hcut ↦ ?_
  rcases hcut with hcut | ⟨-, -, hcut⟩
  · exact .done _ (.inl hcut)
  refine hcut.bind fun st hst ↦ ?_
  rcases hst with hst | ⟨-, -, hst⟩
  · exact .done _ (.inl hst)
  refine hst.bind fun mid hmid ↦ ?_
  rcases hmid with hmid | ⟨-, -, hmid⟩
  · exact .done _ (.inl hmid)
  refine hmid.mono fun e ⟨hpc, hE⟩ ↦ .inr ⟨hpc, ?_⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hQ⟩ := id hE
  obtain ⟨σ', T, p, wp', sc, W, E, D, h1, h2, rfl, h4⟩ := Cx.Ended.back (rt := rt) (σ := σ)
    (c := { coldCx rt S Si off n cd σ tb pool wp line prog img steps a m with
      Stp := ColdEndStop (holeRt rt m.dmem) Si tb off ⟨m, Host.addrOf (cd + 118)⟩ }) rfl rfl F.hole_owned hreads
    hd hs.hole_owned hx hrate ⟨hh.live, hh.freed, hh.scratch, hh.offPool⟩ hlt hQ hE
  exact ⟨_, σ', p, wp', sc, W, E, D, h1, h2, h4⟩

/-- **118 to 2656 with a pool that is ready at 118**, in the same form; the pool is
the one at 118. `Lo`, `hcpyM` and the stacks are those of
`WarmStart.build`. -/
theorem WarmStart.stage {T : Nat} {sc : Scratches}
    (F : WarmStart rt S σ tb off prog img steps a T pool wp sc m) (hL : a.LanesHeld) (hspan : a.run.span < 2 ^ 60)
    (C : ColdLibs rt S Sr Sd S2 Sm Si tb off) (hcode : BuildCode cd kt kj kR kL kn kc km)
    (hpA : Placed ProverX64V3Clmul.Isa.RustcRustAlloc.code ka) (hfc : S4.FillsCode) (hcs : Callees1856 kr kf kb kl kn)
    {iv pi : LeanVM.Protocol.Digest256} {w : BitVec 64} {hold : List (BitVec 64 × Nat)}
    (hs : SeedIn S σ T pool wp tb sc iv pi w m)
    (hrate : 1 ≤ (reg m .r13).toNat ∧ (reg m .r13).toNat ≤ 4) (hh : Keeps σ T pool wp sc a hold m)
    (hlt : ∀ b ∈ layoutBlocks a.layout m.dmem (proveBuildLoc.layout m),
      b ∉ traceBlocks m.dmem (Statement.Commit.off (proveBuildLoc.exec m) 56)) :
    Eventually (step1 Host.exe) (fun st ↦ FailStop st ∨
      (st.pc = Host.addrOf (cd + 2656) ∧ ∃ Q σ' lines W,
        EndAt rt S σ σ' T pool wp tb off { sc with lines := lines } a W Q iv pi w hold
          (traceBlocks st.data.dmem (frameAt st.data 536)) m st.data ∧
        TraceEnd S σ' T pool wp (tb + addrOf workerIdDtpoffLabel) { sc with lines := lines } a W.q.toList
          (traceBlocks st.data.dmem (frameAt st.data 536)) m st.data ∧
        HoleKept m st.data)) ⟨m, Host.addrOf (cd + 118)⟩ := by
  refine (F.build hL hspan hcode.main hcode.gPowers hcode.padTail hpA hcs hcode.run hcode.lanes hcode.counters
    hcode.memory hfc C.pad C.malloc C.calloc C.realloc C.aligned C.free C.memset C.tls C.plt C.drain C.budget C.claim
    C.copyM C.linear (F.tbs.symm ▸ C.lone) C.memcpy C.memcpyM C.mem C.fillB C.fillS C.fillD C.fillL).bind
    fun cut hcut ↦ ?_
  rcases hcut with hcut | ⟨-, -, hcut⟩
  · exact .done _ (.inl hcut)
  refine hcut.bind fun st hst ↦ ?_
  rcases hst with hst | ⟨-, -, hst⟩
  · exact .done _ (.inl hst)
  refine hst.bind fun mid hmid ↦ ?_
  rcases hmid with hmid | ⟨-, -, hmid⟩
  · exact .done _ (.inl hmid)
  refine hmid.mono fun e ⟨hpc, hE, hQ⟩ ↦ .inr ⟨hpc, ?_⟩
  obtain ⟨σ', lines, W, E, D⟩ := F.endAt_of_post hE hQ hs hrate hh hlt
  exact ⟨_, σ', lines, W, E, D, hE.2⟩

end

#guard_axioms WarmStartAt.stage
#guard_axioms WarmStart.stage

end ProverAsm.Contract.Prove.EntryImage
