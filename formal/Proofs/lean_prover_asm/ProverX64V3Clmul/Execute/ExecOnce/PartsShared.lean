module

public import ProverX64V3Clmul.Execute.ExecOnce.PartsRun
public import ProverX64V3Clmul.Execute.ExecOnce.LoopGrow
public import ProverAsm.Runtime.SharedRealloc
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): from the shared contract's precondition to the list marks (931)

- `LoopConsts Z σ0 m0`: the two constants of the image that the parts' loop reads, at the start `m0` of the run;
  `loopRo_of_shared`, `namesOk_of_shared`: `LoopRo` and `NamesOk` at the call from `ExecuteOncePre`;
- `growOnes_shared`: the two `grow_one` copies at the runtime that owns the shared memory, from `malloc` and `realloc`;
- `PlanDispatchP`: `Plan::new`'s dispatch as the loop needs it, a named interface: `PlanDone` with `PlanParts`;
- `to_931_shared`: from the entry an early error returns, or the streams are numbered (931), or the run stops.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement (AtAllocFailure Input ValidInput)
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverAsm.Model.End ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.Execute (RHint)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverX64V3Clmul.Execute.SegWalk (ExecErrorNewAllocSpec)
open ProverX64V3Clmul.Execute.ExecOnce.PlanJob (PartHdr)

@[expose] public section

/-- The static empty group and the pool of the names' `reserve_rehash`. -/
def loopConstRegions [Kraken.Labels] : List Region := [(addrOf anon14, 16), (addrOf ".LCPI273_0", 16)]

/-- **The constants that the parts' loop reads, at the start `m0` of the run**: data memory that the run never writes
(`HeapByte`), aligned and apart, and their bytes; and the hole unmapped, as `prove_execution`'s segment has it. -/
structure LoopConsts [Kraken.Labels] (Z : BitVec 64 → Prop) (σ0 : RtState) (m0 : MachineData) : Prop where
  mapped : ∀ r ∈ loopConstRegions, Mapped m0.dmem r.1 r.2
  noWrap : ∀ r ∈ loopConstRegions, NoWrap r.1 r.2
  off : ∀ r ∈ loopConstRegions, ∀ q, InRange r.1 r.2 q → ¬ HeapByte Z σ0 m0 q
  al : ∀ r ∈ loopConstRegions, r.1.toNat % 16 = 0
  grpB : BytesAt m0.dmem (addrOf anon14) (List.replicate 16 HashTable.ctrlEmpty)
  poolB : BytesAt m0.dmem (addrOf ".LCPI273_0") (List.replicate 16 HashTable.ctrlDeleted)
  apart : Apart (addrOf anon14) 16 (addrOf ".LCPI273_0") 16
  hole : HoleUnmapped m0.dmem

/-- **`Plan::new`'s dispatch as the parts' loop needs it** (244 to 381), a named interface: a stop in `Stp`, or 381 with
the parts in the function's blocks, their names' bytes among `R`, beside other blocks `E` that hold `F g' E`. -/
def PlanDispatchP [Host] (Stp : MachineState → Prop) (R : BitVec 64 → Prop) (k : Nat) (c : Call) (nc : Nat)
    (hs : List (Nat × List RHint)) (ctrl : BitVec 64) (N : Nat) (tb : BitVec 64)
    (F : (Nat → BitVec 64) → List Region → DataMem → Prop) : Prop :=
  ∀ g st, AtC k c tlsC (PTls c nc hs ctrl N tb) g st → Eventually (step1 Host.exe) (fun st' ↦
    Stp st' ∨ ∃ D M bl g' E ph, PlanParts R c nc hs M D bl g' E (F g' E) ph ∧ PlanDone k c nc hs M D bl g' st') st

end

public section

section
variable [Kraken.Labels] {V : ExecVocab} {Z : BitVec 64 → Prop} {σ0 σ : RtState} {m0 m : MachineData} {PR : ProgramRepr}
  {rt : Runtime} {S : Nat} {H : BitVec 64 → Prop} {x : Input} {program : ProverAsm.Model.Shim.Program}
  {bl : List HeapBlock} {seg : Bool}

/-- **The loop's constants at the call.** -/
theorem loopRo_of_shared (h : ExecuteOncePre V Z σ0 m0 PR rt (S + frameSize) σ H x program bl seg m)
    (hC : LoopConsts Z σ0 m0) : LoopRo (onceCall V rt S σ H program m) := by
  have key : ∀ r ∈ loopConstRegions, 0 < r.2 → (onceCall V rt S σ H program m).fr.Area r.1 r.2 ∧
      (∀ i < r.2, m.dmem.get? (r.1 + BitVec.ofNat 64 i) = m0.dmem.get? (r.1 + BitVec.ofNat 64 i)) ∧
      ∀ o ∈ onceWr m, 0 < o.2 → Apart r.1 r.2 o.1 o.2 := fun r hr hn ↦ by
    have hoff : ∀ i < r.2, ¬ HeapByte Z σ0 m0 (r.1 + BitVec.ofNat 64 i) := fun i hi ↦ hC.off r hr _ (inRange_add hi)
    have hs : ∀ i < r.2, m.dmem.get? (r.1 + BitVec.ofNat 64 i) = m0.dmem.get? (r.1 + BitVec.ofNat 64 i) :=
      fun i hi ↦ h.run.1.same _ (hoff i hi)
    refine ⟨area_of_bytes hn (hC.noWrap r hr) fun i hi ↦ ⟨?_, fun hx ↦ ?_, fun hx ↦ hoff i hi (h.run.2 _ (.inl hx))⟩, hs,
      fun o ho hn' ↦ Apart.symm' (apart_of_bytes hn' hn fun i hi hx ↦ hoff i hi (h.run.2 _ (.inr ⟨o, ho, hx⟩)))⟩
    · rw [hs i hi]
      exact hC.mapped r hr i hi
    · exact hx.elim (fun hx ↦ hoff i hi (h.run.1.back (.inl hx))) fun hx ↦ hoff i hi (h.held _ (hx.resolve_right id))
  have m1 : (addrOf anon14, 16) ∈ loopConstRegions := List.mem_cons_self
  have m2 : (addrOf ".LCPI273_0", 16) ∈ loopConstRegions := List.mem_cons_of_mem _ (List.mem_singleton_self _)
  obtain ⟨a1, b1, c1⟩ := key _ m1 (Nat.succ_pos 15)
  obtain ⟨a2, b2, -⟩ := key _ m2 (Nat.succ_pos 15)
  exact
    { grp := ⟨a1, c1 (reg m .rdi, 296) (by simp [onceWr]) (Nat.succ_pos _),
        c1 (reg m .r9, 24) (by simp [onceWr]) (Nat.succ_pos _)⟩
      grpAl := hC.al _ m1
      grpB := fun i hi ↦ (b1 i (by rwa [List.length_replicate] at hi)).trans (hC.grpB i hi)
      pool := a2
      poolAl := hC.al _ m2
      poolB := fun i hi ↦ (b2 i (by rwa [List.length_replicate] at hi)).trans (hC.poolB i hi)
      apart := hC.apart
      hole := hC.hole.of_kept h.run.1.hole }

/-- **The hints' names lie in the program's bytes.** -/
theorem namesOk_of_shared (h : ExecuteOncePre V Z σ0 m0 PR rt (S + frameSize) σ H x program bl seg m)
    (hP : ProgramLaws PR) : NamesOk (onceCall V rt S σ H program m) program.decoded.hints
      fun q ↦ InRange (reg m .rsi) 216 q ∨ InRegions bl q := by
  have hlm := h.rt.2.2.1.2.2
  have hprog := obj_area h (o := (reg m .rsi, 216)) (by simp [onceWr, onceRd]) (Nat.succ_pos _)
  have hPI := hP.program h.prog hprog.2.1 (fun b hb ↦ (hlm b (h.blLive b hb)).2.1) fun b hb ↦ (hlm b (h.blLive b hb)).1
  refine ⟨reads_off h, fun q hq ↦ ?_, fun q hq ↦ ?_, fun e he a ha s hs ↦ ?_⟩
  · rcases hq with hq | ⟨b, hb, hq⟩
    · obtain ⟨j, hj, rfl⟩ := range_exists hq
      exact hprog.1 j hj
    · obtain ⟨j, hj, rfl⟩ := range_exists hq
      exact (hlm b (h.blLive b hb)).1 j hj
  · have e := h.prog.2.2
    subst e
    exact hq
  · obtain ⟨ctrl, N, hM⟩ := hintMapAt_of hPI.2.1
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
    obtain ⟨-, -, -, -, ⟨v, -, -, -, -, hel⟩, -⟩ := hM.bkt i hi
    exact ((hel j hj).2.2.2.2.2.2 s hs).2

end

variable [Host] {Stp : MachineState → Prop} {k : Nat} {tb : BitVec 64} {F : (Nat → BitVec 64) → List Region → DataMem → Prop}

/-- **The two `grow_one` copies of the loop** at the runtime that owns the shared memory, with 128 bytes more of stack than
the allocator. -/
theorem growOnes_shared {rt : Runtime} {S Sr k1 k2 k3 k4 : Nat} (Sh : Shared) (hmal : MallocSpec rt Sr)
    (hre : ReallocSpec rt Sr) (hS : Sr + 128 ≤ S)
    (h1 : Placed ProverX64V3Clmul.Bus.LeafBlockGrowOne.code k1)
    (h2 : Placed ProverX64V3Clmul.Runtime.FinishGrowCore.code k2)
    (h3 : Placed ProverX64V3Clmul.Runtime.GrowOneVerifier.code k3)
    (h4 : Placed ProverX64V3Clmul.Isa.RawVecInnerFinishGrow2.code k4) :
    GrowOneSpecForAlloc blockGrowOneSym 40 8 (plainRt rt Sh) S ∧
      GrowOneSpecForAlloc usizeGrowOneSym 8 8 (plainRt rt Sh) S :=
  ⟨streams_grow h1 (ProverAsm.Runtime.X64.FinishGrow.fg_spec (S := Sr + 80) h2 (hmal.plain Sh) (hre.plain Sh)
      (Nat.le_refl _)) (by omega),
    pops_grow h3 (ProverAsm.Runtime.X64.FinishGrow.fg_spec_verifier (S := Sr + 80) h4 (hmal.plain Sh) (hre.plain Sh)
      (Nat.le_refl _)) (by omega)⟩

/-- **From the shared contract's precondition to the streams numbered** (931): or an early error's return, or a stop. -/
theorem to_931_shared {V : ExecVocab} {Z : BitVec 64 → Prop} {σ0 σ : RtState} {m0 m : MachineData} {PR : ProgramRepr}
    {rt : Runtime} {S : Nat} {H : BitVec 64 → Prop} {x : Input} {program : ProverAsm.Model.Shim.Program}
    {bl : List HeapBlock} {seg : Bool} (hStp : ∀ st, AtAllocFailure st → Stp st) (hp : Placed code k)
    (h : ExecuteOncePre V Z σ0 m0 PR rt (S + frameSize) σ H x program bl seg m)
    (hsp : ProverX64V3Clmul.Shim.StartProgram x program) (hv : ValidInput x) (hC : OnceConsts Z σ0 m0)
    (hCl : LoopConsts Z σ0 m0) (hP : ProgramLaws PR) (hN : NameLaw PR) (hl : EoLabs (onceCall V rt S σ H program m))
    (hbcmp : BcmpSpec S) (hdk : DfKept) (hfmt : TwiceFormatSpec (plainRt rt V.Sh) S)
    (hnew : ExecErrorNewAllocSpec (plainRt rt V.Sh) S) (hcal : CallocSpec rt S) (hmal : MallocSpec rt S)
    (hfree : FreeSpec rt S) (htls : TlsGetAddrSpec rt S tb) (hplt : PltJmp "__tls_get_addr")
    (hrh : StrRehashSpec (plainRt rt V.Sh) S)
    (hgs : GrowOneSpecForAlloc blockGrowOneSym 40 8 (plainRt rt V.Sh) S)
    (hgu : GrowOneSpecForAlloc usizeGrowOneSym 8 8 (plainRt rt V.Sh) S)
    (hdisp : ∀ ctrl N, PlanDispatchP Stp (fun q ↦ InRange (reg m .rsi) 216 q ∨ InRegions bl q) k
      (onceCall V rt S σ H program m) program.decoded.prog.length program.decoded.hints ctrl N tb F) :
    Eventually (step1 Host.exe) (fun st ↦
      (∃ D g E ph pn hp, At931 k (onceCall V rt S σ H program m) D g
        (planPCx (onceCall V rt S σ H program m) program.decoded.prog.length program.decoded.hints
          program.decoded.witness g E (F g E) ph pn hp) E st) ∨
        EarlyErr (onceCall V rt S σ H program m) st ∨ Stp st) ⟨m, Host.addrOf k⟩ := by
  obtain ⟨he, he1, hidx, ctrl, N, he2⟩ := entry_of_shared h hsp hv hC hP hN
  have hF := hsp.fits hv
  have hcnt : (program.decoded.hints.flatMap (·.2)).length < 2 ^ 32 := by
    refine Nat.lt_of_le_of_lt (m := ProverAsm.Model.Execute.noMark) ?_ (by decide)
    simpa [ProverAsm.Model.Shim.Decoded.compiled] using hF.good.count
  have hT : program.decoded.hints.length < 2 ^ 63 := by
    have h1 := hF.size
    have h2 := hF.entries
    omega
  refine (head_run hp he he1 he2 hidx hbcmp hdk hfmt hnew (hcal.plain V.Sh) (hmal.plain V.Sh) (htls.plain V.Sh)
    hplt).bind fun s1 h1 ↦ ?_
  rcases h1 with ⟨g, h1⟩ | h1 | h1
  rotate_left
  · exact .done _ (.inr (.inl h1))
  · exact .done _ (.inr (.inr (hStp _ h1.alloc)))
  refine (hdisp ctrl N g s1 h1).bind fun s2 h2 ↦ ?_
  rcases h2 with h2 | ⟨D, M, bl', g', E, ph, h2, h3⟩
  · exact .done _ (.inr (.inr h2))
  exact (plan_run hp he hl (loopRo_of_shared h hCl) (namesOk_of_shared h hP) hrh hbcmp hdk hgs hgu
    (hfree.shared V.Sh _ _) (hmal.plain V.Sh) hcnt hT program.decoded.witness h2 h3).mono fun _ h4 ↦
      h4.elim (fun ⟨pn, hp', h4⟩ ↦ .inl ⟨D, g', E, ph, pn, hp', h4⟩) fun h4 ↦ .inr (.inr (hStp _ h4.1))

#guard_axioms growOnes_shared
#guard_axioms to_931_shared

end

end ProverX64V3Clmul.Execute.ExecOnce
