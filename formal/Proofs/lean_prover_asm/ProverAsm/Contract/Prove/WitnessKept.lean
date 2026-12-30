module

public import ProverAsm.Contract.Prove.CommitSizes
import ProverAsm.Contract.Prove.TranscriptSizes
import ProverX64V3Clmul.KeccakGkr.Prove.Copy
import ProverAsm.Heavy

/-!
# The whole `Witness` in the frame, with its columns apart

- `WitnessKept`: the `Witness` at `1824(%rsp)` holds all columns that the model builds, the layout and the sizes of the `KECCAK` part, and no two of its heap blocks share a byte;
- `WitnessKept.of_same`: it holds in each memory with the same bytes there.
-/

namespace ProverAsm.Contract.Prove

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Contract.Layout
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement (VecAt VecKAt KAt)
open LeanVM.Protocol.Verifier

/-- **The `Witness` at `1824(%rsp)`** holds the witness `w`, for the build's arguments `a`:

- the committed stack, the 36 output and the 27 input columns of the `KECCAK` table with the words of `w`, and the layout;
- the words at `2104`, `2112`, `2120` and `2128`: the memory's log, and the `KECCAK` part's log of the steps, depth and number of steps;
- no two of the 66 heap blocks share a byte: the stack's buffer, the two lists' and the 63 columns'. Each is the buffer of a `Vec` that the `Witness` owns, and is
  freed later: the columns and their lists by `drop(take(&mut w.virt))`, the stack in `pcs::open`, which takes `w.q`. That each block is live does not say that two are not the same. -/
@[expose] public def WitnessKept (a : BuildArgs) (w : ProverAsm.Model.Witness.Columns.StackWitness) (m : MachineData) : Prop :=
  ProverAsm.Statement.WitnessAt (fun _ ↦ True) m.dmem (frameAt m 1824) w.q.toList (w.words.toList.map (·.toList)) (w.inputs.toList.map (·.toList))
      (fun d p ↦ ProverAsm.Contract.Bus.Callees.LayoutAt d p a.layout) a.mem.len.log2 (ProverAsm.Model.Witness.Columns.nStepsLog a.trace.keccak.size) keccakDepth
      a.trace.keccak.size ∧
    (witnessBlocks m.dmem (frameAt m 1824)).Pairwise fun x y ↦ ∀ q, InRange x.1 x.2 q → ¬ InRange y.1 y.2 q

section
variable {α : Type} {size align : Nat} {elem : DataMem → BitVec 64 → α → Prop} {d d' : DataMem} {a : BitVec 64}

/-- A number at `a + i` whose bytes are the same. -/
theorem nat_same {i v : Nat} (h : ProverAsm.Statement.NatAt (fun _ ↦ True) d (a + BitVec.ofNat 64 i) 8 v)
    (hs : ∀ j < 8, d'.get? (a + BitVec.ofNat 64 (i + j)) = d.get? (a + BitVec.ofNat 64 (i + j))) :
    ProverAsm.Statement.NatAt (fun _ ↦ True) d' (a + BitVec.ofNat 64 i) 8 v :=
  ProverX64V3Clmul.KeccakGkr.Prove.natAt_copy h fun j hj ↦ by
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact hs j hj

/-- A `Vec` whose three words are the same, and whose elements hold at their places in `d'`. The element `i` is in the `Vec`'s block. -/
theorem vec_same {xs : List α} (h : VecAt (fun _ ↦ True) size align elem d a xs) (hs : ∀ i < 24, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (he : ∀ i (hi : i < xs.length), i < wordOf d a 8 → elem d ((vecBlock d a size).1 + BitVec.ofNat 64 (size * i)) xs[i] →
      elem d' ((vecBlock d a size).1 + BitVec.ofNat 64 (size * i)) xs[i]) : VecAt (fun _ ↦ True) size align elem d' a xs := by
  obtain ⟨cap, ptr, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have ec : wordOf d a 8 = cap := ProverAsm.Contract.Transcript.wordOf_natAt h1
  have ep : (vecBlock d a size).1 = BitVec.ofNat 64 ptr := congrArg (BitVec.ofNat 64) (ProverAsm.Contract.Transcript.wordOf_natAt h2)
  rw [ep, ec] at he
  refine ⟨cap, ptr, ProverX64V3Clmul.KeccakGkr.Prove.natAt_copy h1 fun j hj ↦ hs j (by omega), nat_same h2 fun j hj ↦ hs _ (by omega), nat_same h3 fun j hj ↦ hs _ (by omega),
    h4, h5, h6, h7, h8, fun i hi ↦ ?_⟩
  have h := h9 i hi
  rw [BitVec.ofNat_add] at h ⊢
  exact he i hi (by omega) h

/-- **A column** whose `Vec` and whose block have the same bytes. -/
theorem column_same {xs : List LeanVM.Parameters.K} (h : VecKAt (fun _ ↦ True) d a xs) (hs : ∀ i < 24, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (hb : ∀ q, InRange (vecBlock d a 8).1 (vecBlock d a 8).2 q → d'.get? q = d.get? q) : VecKAt (fun _ ↦ True) d' a xs :=
  vec_same h hs fun i _ hi hx ↦ nat_same hx fun j hj ↦ hb _ (inRange_offset (show 8 * i + j < 8 * wordOf d a 8 by omega))

/-- **A list of columns**, `n` of them at most, whose `Vec`, whose block and whose columns' blocks have the same bytes. -/
theorem columns_same {xs : List (List LeanVM.Parameters.K)} {n : Nat} (h : VecAt (fun _ ↦ True) 24 8 (VecKAt fun _ ↦ True) d a xs) (hn : wordOf d a 8 = n)
    (hs : ∀ i < 24, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (hb : ∀ q, InRange (vecBlock d a 24).1 (vecBlock d a 24).2 q → d'.get? q = d.get? q)
    (hc : ∀ k < n, ∀ q, InRange (vecBlock d (off (vecBlock d a 24).1 (24 * k)) 8).1 (vecBlock d (off (vecBlock d a 24).1 (24 * k)) 8).2 q → d'.get? q = d.get? q) :
    VecAt (fun _ ↦ True) 24 8 (VecKAt fun _ ↦ True) d' a xs :=
  vec_same h hs fun i _ hi hx ↦ column_same hx (fun j hj ↦ by
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact hb _ (inRange_offset (show 24 * i + j < 24 * wordOf d a 8 by omega))) (hc i (hn ▸ hi))

end

public section

/-- **The `Witness` in another memory** with the same bytes in the frame's 312 bytes of it and in its blocks. `h36`, `h27`: the capacities of the two lists of columns. `hl`: the
layout there. -/
theorem WitnessKept.of_same {a : BuildArgs} {w : ProverAsm.Model.Witness.Columns.StackWitness} {m m' : MachineData} (h : WitnessKept a w m) (hr : rspOf m' = rspOf m)
    (h36 : frameWord m 1848 = 36) (h27 : frameWord m 1872 = 27)
    (hf : ∀ i < 312, m'.dmem.get? (frameAt m 1824 + BitVec.ofNat 64 i) = m.dmem.get? (frameAt m 1824 + BitVec.ofNat 64 i))
    (hb : ∀ b ∈ witnessBlocks m.dmem (frameAt m 1824), ∀ q, InRange b.1 b.2 q → m'.dmem.get? q = m.dmem.get? q)
    (hw : witnessBlocks m'.dmem (frameAt m 1824) = witnessBlocks m.dmem (frameAt m 1824))
    (hl : ProverAsm.Contract.Bus.Callees.LayoutAt m'.dmem (frameAt m 1896) a.layout) : WitnessKept a w m' := by
  obtain ⟨⟨h1, h2, h3, -, h5, h6, h7, h8⟩, hp⟩ := h
  have ef : frameAt m' 1824 = frameAt m 1824 := by
    unfold frameAt
    rw [hr]
  have e2 : ProverAsm.Statement.at' (frameAt m 1824) 24 = frameAt m 1848 := frameAt_add m 1824 24
  have e3 : ProverAsm.Statement.at' (frameAt m 1824) 48 = frameAt m 1872 := frameAt_add m 1824 48
  have hs : ∀ {k : Nat}, k + 24 ≤ 312 → ∀ i < 24, m'.dmem.get? (frameAt m 1824 + BitVec.ofNat 64 k + BitVec.ofNat 64 i) =
      m.dmem.get? (frameAt m 1824 + BitVec.ofNat 64 k + BitVec.ofNat 64 i) := fun hk i hi ↦ by
    rw [ProverAsm.Runtime.add_ofNat_add]
    exact hf _ (by omega)
  have b1 : vecBlock m.dmem (frameAt m 1824) 8 ∈ witnessBlocks m.dmem (frameAt m 1824) :=
    List.mem_append_left _ (List.mem_append_left _ List.mem_cons_self)
  have b2 : vecBlock m.dmem (off (frameAt m 1824) 24) 24 ∈ witnessBlocks m.dmem (frameAt m 1824) :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have b3 : vecBlock m.dmem (off (frameAt m 1824) 48) 24 ∈ witnessBlocks m.dmem (frameAt m 1824) :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  have b4 : ∀ k < 36, vecBlock m.dmem (off (vecBlock m.dmem (off (frameAt m 1824) 24) 24).1 (24 * k)) 8 ∈ witnessBlocks m.dmem (frameAt m 1824) := fun k hk ↦
    List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩))
  have b5 : ∀ k < 27, vecBlock m.dmem (off (vecBlock m.dmem (off (frameAt m 1824) 48) 24).1 (24 * k)) 8 ∈ witnessBlocks m.dmem (frameAt m 1824) := fun k hk ↦
    List.mem_append_right _ (List.mem_map.2 ⟨k, List.mem_range.2 hk, rfl⟩)
  unfold WitnessKept
  rw [ef, hw]
  refine ⟨⟨column_same h1 (fun i hi ↦ hf i (by omega)) (hb _ b1), columns_same h2 (by rw [e2]; exact h36) (hs (by omega)) (hb _ b2) fun k hk ↦ hb _ (b4 k hk),
    columns_same h3 (by rw [e3]; exact h27) (hs (by omega)) (hb _ b3) fun k hk ↦ hb _ (b5 k hk), ?_, ?_⟩, hp⟩
  · rwa [show ProverAsm.Statement.at' (frameAt m 1824) 72 = frameAt m 1896 from frameAt_add m 1824 72]
  · exact ⟨nat_same h5 fun j hj ↦ hf _ (by omega), nat_same h6 fun j hj ↦ hf _ (by omega), nat_same h7 fun j hj ↦ hf _ (by omega),
      nat_same h8 fun j hj ↦ hf _ (by omega)⟩

end

#guard_axioms WitnessKept.of_same

end ProverAsm.Contract.Prove
