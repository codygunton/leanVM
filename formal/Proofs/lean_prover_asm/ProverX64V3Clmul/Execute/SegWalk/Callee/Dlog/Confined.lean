module

public import ProverX64V3Clmul.Execute.SegWalk.Callee.Dlog.Contract
public import ProverX64V3Clmul.Execute.SegWalk.RunCallees

/-!
# `bounded_dlog` on the segment's machine under a run (x86-64)

`BoundedDlogE`: `boundedDlog_seg`'s contract under the run `E`, with the bytes that the call takes; `.of_seq` for the program's own run.
-/

namespace ProverX64V3Clmul.Execute.SegWalk

open NativeRustcX64 ProverAsm.Runtime
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **`bounded_dlog`'s contract on the segment's machine under the run `E`** (`boundedDlog_seg`), its 32-byte result at RDI. -/
def BoundedDlogE [Host] (E : RunCfg) (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ sa h (s : SegMem GPow) pg pgt ga n gh tb, E.SpecStop (Kraken.label! boundedDlogLabel)
    (fun m ↦ (SegCallPre rt S σ sa h s pg pgt ga n gh tb m ∧
      HeapOk σ m S (reg m .rdi, 32) [] ∧ OffTable tb [(reg m .rdi, 32)] ∧
      (∀ r ∈ segRegions sa ga pgt n pg h gh s.mem.g, Apart (reg m .rdi) 32 r.1 r.2) ∧
      ∀ c ∈ emptyCtrls h, Apart (reg m .rdi) 32 c 16) ∧
      SegIn E S sa h s pg pgt ga n gh m ∧ Owns E (InRange (reg m .rdi) 32))
    (fun m m' ↦ SegCallPost rt S σ sa h s pg pgt ga n gh tb s
      (InRange (reg m .rdi) 32) (fun h' m' ↦ h' = h ∧ DlogOut m'.dmem (reg m .rdi)
        (ProverAsm.Model.Hints.boundedDlog ⟨UInt64.ofBitVec (reg m .rsi)⟩
          ((reg m .rdx).setWidth 32).toNat)) m m')

end

public section

theorem BoundedDlogE.of_seq [Host] {rt : Runtime} {S : Nat} (h : DlogSpec rt S) : BoundedDlogE (seqStopCfg rt) rt (S + dlogFrame) :=
  fun σ sa hd s pg pgt ga n gh tb m hm ↦ boundedDlog_seg h σ sa hd s pg pgt ga n gh tb m hm.1

end

end ProverX64V3Clmul.Execute.SegWalk
