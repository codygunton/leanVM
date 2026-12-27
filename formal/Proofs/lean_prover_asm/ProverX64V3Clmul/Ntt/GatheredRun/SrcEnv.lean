module

public import ProverX64V3Clmul.Ntt.GatheredRun.SrcTask
import all ProverX64V3Clmul.Ntt.GatheredRun.SrcWalks
import all ProverX64V3Clmul.Ntt.GatheredRun.BlockWalks
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s task closure, for a source in the window: the environment of a head

The walks from a task's end and from a block's head read the frame, the pass, the window's record and the word with the
window's address (`envHW`). `SrcIn.envHW_wf`, `SrcIn.envHW_acc`: these regions are well formed and in the claim's
footprint. `SrcAt.envHW_match`: the walks' first state.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 NativeRustcX64.Sym LeanVM.Parameters
open ProverAsm.Runtime hiding Buf
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Runtime ProverX64V3Clmul.Runtime.SegAlloc

set_option Elab.async false

public section

variable [Host] {κ : SrcKind} {X : SrcCx κ} {N0 t u : Nat} {m : MachineData}

/-- The bytes of the frame are not the worker's cell. -/
theorem SrcIn.cell_frame {d : DataMem} (T : SrcOk X N0) (H : SrcIn X d) : ∀ q,
    InRange (cellOf X.D X.c) scratchCellBytes q → ¬ InRange (fr X.m0 0) 520 q := fun q hq h => by
  obtain ⟨h0, h560⟩ := H.stack T
  exact H.cell T hq (.inr (.inr (frame_in h0 (by omega) h)))

/-- The regions of a head's environment are well formed. -/
theorem SrcIn.envHW_wf [κ.Win] (T : SrcOk X N0) (H : SrcIn X m.dmem) : (envHW X.y X.m0 m).WFRo := by
  obtain ⟨h0, h560⟩ := H.stack T
  have hN : 512 ≤ X.D.S := by omega
  have E := H.reads T
  refine Env.wf_of_ro ⟨⟨fun i hi => H.stk_map (frame_in h0 hN (ProverAsm.Runtime.inRange_ofLt hi)), frame_nw h0 hN⟩,
    E.pass, E.recd, E.base, trivial⟩ fun r r' x x' n n' hr hne h1 h2 => ?_
  have h3 : r < 4 := (List.getElem?_eq_some_iff.mp h1).1
  have h4 : r' < 4 := (List.getElem?_eq_some_iff.mp h2).1
  have hr : r ∉ [1, 2, 3] := hr
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  obtain rfl : r = 0 := by omega
  cases h1
  rcases (show r' = 1 ∨ r' = 2 ∨ r' = 3 by omega) with rfl | rfl | rfl
  · cases h2
    exact frame_apart h0 hN (by decide) fun q hq => (E.off q (.inl hq)).1
  · cases h2
    exact frame_apart h0 hN (by decide) fun q hq => (E.off q (.inr (.inl hq))).1
  · cases h2
    exact frame_apart h0 hN (by decide) fun q hq => (E.off q (.inr (.inr (.inl hq)))).1

/-- The accesses of a head's walks. -/
theorem SrcIn.envHW_acc [κ.Win] (T : SrcOk X N0) (H : SrcIn X m.dmem) :
    (∀ (r : Nat) (a : BitVec 64) (n : Nat), (envHW X.y X.m0 m).regions[r]? = some (a, n) → ∀ i < n,
      X.Rd (a + BitVec.ofNat 64 i)) ∧
    ∀ (r : Nat) (a : BitVec 64) (n : Nat), (envHW X.y X.m0 m).regions[r]? = some (a, n) →
      r ∉ (envHW X.y X.m0 m).roRegions → ∀ i < n, X.Wr (a + BitVec.ofNat 64 i) := by
  obtain ⟨h0, h560⟩ := H.stack T
  have hN : 512 ≤ X.D.S := by omega
  have E := H.reads T
  refine ⟨fun r a n hb i hi => ?_, fun r a n hb hr i hi => ?_⟩
  · rcases r with _ | _ | _ | _ | r
    · cases hb
      exact (SrcCx.stk_acc (frame_in h0 hN (ProverAsm.Runtime.inRange_ofLt hi))).1
    · cases hb
      exact (E.off _ (.inl (ProverAsm.Runtime.inRange_ofLt hi))).2
    · cases hb
      exact (E.off _ (.inr (.inl (ProverAsm.Runtime.inRange_ofLt hi)))).2
    · cases hb
      exact (E.off _ (.inr (.inr (.inl (ProverAsm.Runtime.inRange_ofLt hi))))).2
    · simp [envHW, Env.ofMachine] at hb
  · have hr : r ∉ [1, 2, 3] := hr
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
    rcases r with _ | r
    · cases hb
      exact (SrcCx.stk_acc (frame_in h0 hN (ProverAsm.Runtime.inRange_ofLt hi))).2
    · have h3 : r + 1 < 4 := (List.getElem?_eq_some_iff.mp hb).1
      omega

/-- The first state of a head's walks. -/
theorem SrcAt.envHW_match {st : MachineState} (A : SrcAt X t u st) (h15 : reg st.data .r15 = X.y.pass) :
    Match (envHW X.y X.m0 st.data) sLoop st.data := by
  have word : ∀ w ∈ winWords X.y X.m0 (cellOf X.D X.c) X.line, (envHW X.y X.m0 st.data).load 0 w.1 8 = w.2 :=
    fun w hw => (frame_load (m0 := X.m0) rfl (A.loop.words w hw)).trans (ProverX64V3Clmul.Trace.ofNat_toNat' _)
  refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial ⟨?_, ?_, trivial⟩
  · show reg st.data .rsp = fr X.m0 0 + BitVec.ofInt 64 8
    rw [show reg st.data .rsp = _ from A.rsp]
    exact (fr_add X.m0 0 8).symm
  · show reg st.data .r15 = X.y.pass + BitVec.ofInt 64 0
    rw [h15, ProverX64V3Clmul.Trace.add_ofInt_zero]
  · show (envHW X.y X.m0 st.data).load 0 224 8 = X.y.win + BitVec.ofInt 64 0
    rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
    exact word (224, X.y.win) (by simp [winWords, keptWords])
  · show (envHW X.y X.m0 st.data).load 0 200 8 = X.y.basep + BitVec.ofInt 64 0
    rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
    exact word (200, X.y.basep) (by simp [winWords, keptWords])

end

#guard_axioms SrcIn.envHW_wf
#guard_axioms SrcIn.envHW_acc

end ProverX64V3Clmul.Ntt.GatheredRun
