module

public import ProverX64V3Clmul.Whir.FnDisp.Chunk
public import ProverX64V3Clmul.Whir.ChunkWalk.Bounds
import ProverAsm.Heavy

/-!
# The trampoline of a chunk job, called by the function itself (x86-64)

`alone_of`: the contract `ChunkJob.Alone` from the loop that gives the pool's contract (`ChunkWalk.Loop`), at the program's own steps.
-/

namespace ProverX64V3Clmul.Whir.FnDisp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverX64V3Clmul.Whir.Chunks (ChunkJob)
open ProverX64V3Clmul.Whir.ChunkWalk (Ctx Lay Loop PB rebase)

public section

variable [Host]

/-- **All tasks as one claim**, from the loop over a claim's chunks. -/
theorem alone_of {L : Lay} {k : Nat} {J : ChunkJob} {S : Nat} (ok : J.Ok) (hF : L.F ≤ S) (mapped : ∀ d, J.ChunkInv d → ∀ q, J.Reads q → (d.get? q).isSome) (hn : 0 < J.n) (hw : 0 < J.w)
    {A X : Cut2} {Q : Nat → (Nat → BitVec 64) → Prop} {QX : (Nat → BitVec 64) → Prop} {G : Nat → BitVec 64}
    (run : ∀ c m, ChunkWalk.Ok L.F ⟨J, c, m, S⟩ → ∀ tr, (∀ s P, step1Acc (Ctx.Rd ⟨J, c, m, S⟩) (Ctx.Wr ⟨J, c, m, S⟩) Host.exe s P → tr s P) → Loop ⟨J, c, m, S⟩ L k tr G A X Q QX) :
    J.Alone S (Host.addrOf k) := by
  intro m h1 h2 h3 h4 h5 hoff hi
  have hoff' : ChunkJob.Off J m S := hoff
  have ht := tasks_pos hw hn
  have h : ChunkWalk.Ok L.F ⟨J, ⟨0, tasks J, 0⟩, m, S⟩ := ⟨ht, Nat.le_refl _, h1, h2, h3, h4, hF, h5, hoff, hi, ok, mapped⟩
  have l' := run _ m h (fun s Q ↦ Eventually (step1 Host.exe) Q s) fun s P hs ↦ .one (Kraken.Effects.AllAcc.all hs)
  have l : Loop _ L k (step1 Host.exe) G A X Q QX := ⟨l'.enter.of_lift fun _ _ h ↦ h, fun t g st h1 h2 h3 ↦ (l'.turn t g st h1 h2 h3).of_lift fun _ _ h ↦ h,
    fun g dT a b st h1 ↦ (l'.leave g dT a b st h1).of_lift fun _ _ h ↦ h⟩
  have loop : ∀ n t g st, t + n = tasks J → At2 k m L.F (Ctx.Out L.F ⟨J, ⟨0, tasks J, 0⟩, m, S⟩) ChunkWalk.noH A (PB ⟨J, ⟨0, tasks J, 0⟩, m, S⟩ L.N G st.data.dmem (J.lo t) (J.lo t) (Q t)) g st → 0 < n →
      J.Grown m S (J.lo 0) (J.lo t) m.dmem st.data.dmem → Eventually (step1 Host.exe)
        (fun st' ↦ (∃ g dT a b, At2 k m L.F (Ctx.Out L.F ⟨J, ⟨0, tasks J, 0⟩, m, S⟩) ChunkWalk.noH X (PB ⟨J, ⟨0, tasks J, 0⟩, m, S⟩ L.N G dT a b QX) g st') ∧
          J.Grown m S (J.lo 0) (J.lo (tasks J)) m.dmem st'.data.dmem) st := by
    intro n
    induction n with
    | zero => intro _ _ _ _ _ h0; omega
    | succ n ih =>
      intro t g st e hA _ hG
      refine (l.turn t g st (Nat.zero_le _) (show t < tasks J by omega) hA).bindR fun st' ⟨g', hg⟩ ↦ ?_
      have hi' := hG.inv ok hi hoff' (J.lo_le t)
      have next : J.Grown m S (J.lo t) (J.lo (t + 1)) st.data.dmem st'.data.dmem := hg.elim (fun h ↦ h.2.p.grown) fun h ↦ h.2.p.grown
      have hG' := hG.trans ok hi hoff' next (J.lo_mono (Nat.zero_le _)) (J.lo_mono (by omega)) (J.lo_le _)
      rcases hg with ⟨h6, hg⟩ | ⟨h6, hg⟩
      · have h6 : t + 1 < tasks J := h6
        exact ih (t + 1) g' st' (by omega) (rebase hg _ (J.lo_le _)) (by omega) hG'
      · exact .done _ ⟨⟨g', _, _, _, hg⟩, by rw [← show t + 1 = tasks J from h6]; exact hG'⟩
  refine l.enter.bindR fun st ⟨g, hg⟩ ↦ (loop (tasks J) 0 g st (Nat.zero_add _) (rebase hg _ (J.lo_le _)) ht hg.p.grown).bindR fun st ⟨⟨g, dT, a, b, hA⟩, hG⟩ ↦
    (l.leave g dT a b st hA).monoR fun st' ⟨r1, r2, r3, r4, r5⟩ ↦ ⟨r1, r2, ?_, ⟨r3, ?_⟩, r4⟩
  · rw [r5]; exact ChunkJob.Grown.eff (c := ⟨0, tasks J, 0⟩) ok.size hi.fits hG
  · rw [r5]; exact hG.kept

#guard_axioms alone_of

end

end ProverX64V3Clmul.Whir.FnDisp
