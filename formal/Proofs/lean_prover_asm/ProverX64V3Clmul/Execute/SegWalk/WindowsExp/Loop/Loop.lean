module

public import ProverX64V3Clmul.Execute.SegWalk.HintRun
public import ProverX64V3Clmul.Execute.SegWalk.WindowsExp.Loop.Iter

/-!
# `walk::<Segment>`'s `WindowsExp` handler (x86-64), the windows' loop as a whole

`put(bb + pos + i, g^window(i))` for `i < count`, from the head at `i = 0` to the hint loop's next
hint (250), over the handler's context `c` (`PutEach.loop` of `iter_head`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.WindowsExp.Loop

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.PutEach (putEachSeg kept)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {s1 : SegMem GPow} {V : LV}

/-- **The windows' loop**, from its head at `i = 0`, `count > 0` windows: at the hint loop's next
hint with `HandlerNext` to `putEachSeg s1 (bb + pos) (g^window) count`, or a stop entry. -/
theorem loop_run (L : LCtx ρ k c s1 V) (hn0 : 0 < V.count) {st : MachineState}
    (h0 : HeadAt k c s1 V 0 st) :
    Eventually ρ.tr (fun st' ↦ (st'.pc = Host.addrOf (k + 250) ∧
      HandlerNext c (fw c) kept (putEachSeg s1 V.base V.f V.count) st'.data) ∨ ρ.Stp st') st :=
  PutEach.loop (n := V.count) (fun i st ↦ (i < V.count ∧ HeadAt k c s1 V i st) ∨
      (i = V.count ∧ st.pc = Host.addrOf (k + 250) ∧
        HandlerNext c (fw c) kept (putEachSeg s1 V.base V.f V.count) st.data))
    (fun i hi st hP ↦ by
      rcases hP with ⟨-, hH⟩ | ⟨heq, -⟩
      · exact (iter_head L hi hH).monoR fun st' h ↦ by
          rcases h with h | h | h
          · exact .inl (.inl h)
          · exact .inl (.inr h)
          · exact .inr (.inr h)
      · omega)
    (fun st hP ↦ by
      rcases hP with ⟨hlt, -⟩ | ⟨-, hpc, hN⟩
      · omega
      · exact .done _ (.inl ⟨hpc, hN⟩))
    (.inl ⟨hn0, h0⟩)

end

end ProverX64V3Clmul.Execute.SegWalk.WindowsExp.Loop
