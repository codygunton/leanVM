module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.Find.Contract
public import ProverX64V3Clmul.Execute.SegWalk.RunCallees

/-!
# `GPow::find` on the segment's machine under a run (x86-64)

`FindE`: `find_seg`'s contract under the run `E`, with the bytes that the call takes; `.of_seq` for the program's own run.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **`GPow::find`'s contract on the segment's machine under the run `E`** (`find_seg`), with `S` bytes of stack: RDI the shared table, RSI the key, RDX the bound,
at most `MAX_INDEX`; the machine unchanged, the result `findBelow` in EAX:EDX. -/
def FindE [Host] (E : RunCfg) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ sa h (s : SegMem GPow) pg pgt ga n gh tb, E.SpecStop (Kraken.label! gpowFindLabel)
    (fun m ↦ (SegCallPre rt S σ sa h s pg pgt ga n gh tb m ∧ reg m .rdi = ga ∧ (reg m .rdx).toNat ≤ ProverAsm.Model.Hints.maxIndex) ∧
      SegIn E S sa h s pg pgt ga n gh m)
    (fun m m' ↦ SegCallPost rt S σ sa h s pg pgt ga n gh tb s (fun _ ↦ False)
      (fun _ m' ↦ OptU32 m' (s.mem.g.findBelow ⟨UInt64.ofBitVec (reg m .rsi)⟩ (reg m .rdx).toNat)) m m')

end

public section

theorem FindE.of_seq [Host] {rt : Runtime} {T : Nat} (h : FindSpec rt T) : FindE (seqStopCfg rt) rt (T + findFrame) :=
  fun σ sa hd s pg pgt ga n gh tb m hm ↦ find_seg h σ sa hd s pg pgt ga n gh tb m hm.1

end

end ProverX64V3Clmul.Execute.SegWalk
