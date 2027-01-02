module

public import ProverAsm.Bus.X64.Table.Prove.Bind.Loop
public import ProverAsm.Bus.X64.Table.Prove.Bind.Large.Site
import ProverAsm.Bus.X64.Table.Prove.Bind.Large.Job
import ProverAsm.Bus.X64.Table.Prove.Bind.Large.Slots
import ProverAsm.Bus.X64.Table.Prove.Bind.Large.Tags
import ProverAsm.Bus.X64.Table.Prove.Bind.Large.Arm
import ProverAsm.Bus.X64.Table.Prove.Bind.Large.Acc
import ProverAsm.Bus.X64.Table.Prove.Bind.Large.Free
import ProverAsm.Bus.X64.Table.Prove.Bind.Large.Value
import ProverAsm.Bus.X64.Table.Prove.Join
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Heavy

/-!
# The fold of a large table (3785 to 4489)

`sums`: from the job's end to the accumulators. `large_fold`: the whole, which is `LargeFold`.
-/

namespace ProverAsm.Bus.X64.Table.Prove.Bind

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Prove.Cut ProverAsm.Bus.X64.BodyKit ProverAsm.Model.Table
open ProverAsm.Contract.Bus.Rows (tableCode)
open ProverAsm.Statement.TranscriptTier (VecHdr)
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.KeccakHash LeanVM.Prover

set_option Elab.async false

@[expose] public section

/-- **The thread does all tasks itself**: from 4338 to 4346. -/
def FoldAlone [Host] (c : TCall) (k r : Nat) (P : Ptrs) (d : Driver) (rk : E) (sp : Sponge) (bytes : List UInt8) (pv : VecHdr) : Prop :=
  ∀ (i : Nat) (X : State) (v : BitVec 64 × Nat) (q : BitVec 64) (σ' : RtState) (lines : Nat → BitVec 64 × Nat),
    Stretch k 4338 (Armed c r i X v q σ' lines P d rk sp bytes pv) (At k 4346 fun m ↦ ∃ σ1 l1, FoldRan c r i X v q σ1 l1 P d rk sp bytes pv m)

end

public section
variable [Host] {c : TCall} {k r i : Nat} {X : State} {v : BitVec 64 × Nat} {q : BitVec 64} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {P : Ptrs} {d : Driver} {rk : E} {sp : Sponge} {bytes : List UInt8} {pv : VecHdr}

/-- **The sum of the slots.** -/
theorem sums {Sf : Nat} (he : Entry c) (hp : Placed tableCode k) (hfr : FreeSpec c.rt Sf) (hSf : Sf + 3840 + 112 ≤ c.S) :
    Stretch k 4346 (FoldRan c r i X v q σ' lines P d rk sp bytes pv) (At k 4489 fun m ↦ ∃ X σ'' lines', Summed c r i X σ'' lines' P d rk sp bytes pv m) := by
  have hS : 3952 ≤ c.S := by omega
  refine stretch_then (cleared he hp hS) fun st ⟨hpc, e, hs, hA, hcx, hax, hq⟩ ↦ ?_
  have hT0 := (threads_few hA.st.kept).1
  have htag : ∀ w < c.T, e.get? (off q (slotBytes * w)) = some 0 ∨ e.get? (off q (slotBytes * w)) = some 1 := fun w hw ↦ by
    obtain ⟨cs, -, hs⟩ := hs
    have one : ∀ {b : UInt8}, BytesAt e ((jobF c r i X v q P d rk).slot w) [b] → e.get? (off q (slotBytes * w)) = some b := fun hb ↦ by
      have := hb 0 Nat.one_pos
      rwa [show (jobF c r i X v q P d rk).slot w + BitVec.ofNat 64 0 = off q (slotBytes * w) from BitVec.add_zero _] at this
    rcases hs w hw with ⟨-, h⟩ | ⟨-, h, -⟩
    · exact .inl (one h)
    · exact .inr (one h)
  refine from_at (stretch_then (add_slots he hp hS htag hq c.T 0 (Nat.zero_add _) hT0) fun st1 h1 ↦ from_at (stretch_then (free_slots he hp hfr hSf) fun st2 ⟨h2, σ2, F⟩ ↦ stretch_end ⟨h2, X, σ2, lines, ?_⟩) h1) ⟨hpc, hA, hcx, hax⟩
  obtain ⟨U, V, lo, hi, e1, e2⟩ := message_sum F.many hs
  have m : ∀ n < 5, ∀ p, sumR6[n]? = some p → p ∈ sumR6 := fun _ _ _ h ↦ List.mem_of_getElem? h
  refine ⟨F.held, F.r15, F.r12, F.many, F.active, F.state, F.len, upW (sumW e q c.T), U, V, ⟨fun j hj ↦ ?_, F.regs (1, .mm2) (m 1 (by decide) _ rfl), F.mem, F.regs (3, .mm3) (m 2 (by decide) _ rfl), F.regs (4, .mm4) (m 3 (by decide) _ rfl),
    F.regs (5, .mm5) (m 4 (by decide) _ rfl), lo, hi⟩, e1, e2⟩
  have := F.regs (0, .mm7) (m 0 (by decide) _ rfl) j hj
  simpa only [Nat.mul_zero, Nat.zero_add] using this

/-- **The fold of a large table.** -/
theorem large_fold {ke Sd Sr Sf : Nat} (he : Entry c) (hp : Placed tableCode k) (hpf : Placed ProverX64V3Clmul.Bus.FoldAndMessageClosure0Closure1.code ke) (hd : DrainSpecMachine c.rt Sd c.cell c.sc.off) (hSd : foldStack c ≤ Sd)
    (hS : Sd + drainFrame + 3840 + 120 ≤ c.S) (hpm : PosixMemalignSpec c.rt Sr) (hSr : Sr + 3840 + 112 ≤ c.S) (hfr : FreeSpec c.rt Sf) (hSf : Sf + 3840 + 112 ≤ c.S)
    (hhu : HoleUnmapped c.m0.dmem) (ha : FoldAlone c k r P d rk sp bytes pv) : LargeFold c k r P d rk sp bytes pv := fun i σ' lines ↦ by
  have hS' : 3952 ≤ c.S := by omega
  have tail : ∀ X v q, Stretch k 4346 (fun m ↦ ∃ σ1 l1, FoldRan c r i X v q σ1 l1 P d rk sp bytes pv m) (At k 4489 fun m ↦ ∃ X σ'' lines', Summed c r i X σ'' lines' P d rk sp bytes pv m) := fun X v q m ⟨σ1, l1, h⟩ ↦ sums he hp hfr hSf m h
  refine stretch_then (job_words he hp hS') fun st h ↦ ?_
  obtain ⟨hpc, X, v, h⟩ := h
  refine from_at (stretch_then (slots_made he hp hpm hSr) fun st h ↦ ?_) ⟨hpc, h⟩
  obtain ⟨hpc, σ1, q, h⟩ := h
  refine from_at (stretch_then (slots_empty he hp hS') fun st h ↦ from_at (stretch_then (arm he hp hS') fun st h ↦ ?_) h) ⟨hpc, h⟩
  exact h.elim (from_at (stretch_then (fold_site he hp hpf hd hSd hhu hS) fun st h ↦ from_at (tail X v q) h)) (from_at (stretch_then (ha i X v q σ1 lines) fun st h ↦ from_at (tail X v q) h))

end

#guard_axioms sums
#guard_axioms large_fold

end ProverAsm.Bus.X64.Table.Prove.Bind
