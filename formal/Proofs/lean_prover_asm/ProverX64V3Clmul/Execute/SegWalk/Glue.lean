module

public import Elf.X64.Sym.Cfg.NoNew
public import ProverX64V3Clmul.Execute.SegWalk.Handler
public import ProverX64V3Clmul.Execute.SegWalk.Swap
public import ProverX64V3Clmul.KeccakGkr.PolyEval.Rt

/-!
# A hint handler's steps on the segment's machine (x86-64)

- `Frame.of_safe`: the handler's own writes, none of the runtime's memory or a GOT slot, keep the
  runtime's state;
- `SegStep.of_writes`: such writes, to data memory, are a step of the machine, to a machine they
  hold;
  `SegStep.of_writes_hdrs`, in new tables of the same blocks;
- `SegStep.mono`: a step's writes grow;
- `SegOn.call`: at a call from the handler, RSP `R - 8`, its frame written, the callee's
  `SegCallPre` with `S` of the handler's `S + 8` bytes of stack;
- `SegOn.of_frame`: after the handler's writes to its frame, still on the segment.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier

open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints

open ProverX64V3Clmul.KeccakGkr (Frame toNat_sub_of_le)

open ProverAsm.Model.Hints (GPow)

open ProverAsm.Model.Segments (SegMem)

public section

variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ : RtState} {sa : BitVec 64} {h : SegHdrs}
  {s s' : SegMem GPow} {pg : Nat → BitVec 64} {pgt ga : BitVec 64} {n : Nat} {gh : GPowHdr}
  {tb : Option GPowHdr} {W W' : BitVec 64 → Prop} {m m' : MachineData}

/-- **Writes outside the runtime's memory and its GOT slots** keep the runtime's state. -/
theorem Frame.of_safe (hinv : rt.Inv σ m.dmem) (hla : LiveApart σ m.dmem) (hgs : GotSlots σ m.dmem)
    (hk : Kept m.dmem m'.dmem) (hw : SameOutside m.dmem m'.dmem W) (hown : ∀ p, W p → ¬ σ.own p)
    (hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W (gotAddr l + BitVec.ofNat 64 i)) :
    Frame rt σ σ W (fun _ ↦ False) m m' :=
  ⟨fun p _ ↦ hk p, rt.inv_frame σ _ _ hinv fun p hp ↦ hw p fun h ↦ hown p h hp,
    ProverX64V3Clmul.Runtime.LiveApart.of_kept hla hk,
    fun p hp ↦ hw p fun h ↦ hp (.inr (.inl h)), fun _ hp ↦ .inl hp,
    ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hgs hw hgot, rfl, rfl⟩

variable {σ' : RtState} {h' : SegHdrs} {tb' : Option GPowHdr}

end

end ProverX64V3Clmul.Execute.SegWalk
