import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.OwnedNew
import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.ProgramOf
import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.VirtualOf
import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.SidesOf
import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.ModelAt
import ProverX64V3Clmul.Shim.ProveJoin.BusInputs.BusStartOf
import ProverX64V3Clmul.Shim.ProveJoin.BusTables.Image
import ProverAsm.Heavy

/-!
# What is in the frame and in the blocks at 3748 (x86-64)

`AtPacket`'s facts in the words of `CommitReturned`: the frame's words, the `Vec`s of virtual columns, the `Layout` with the sides of the bus, the number of threads and the named blocks.
-/

namespace ProverX64V3Clmul.Shim.ProveJoin.BusInputs

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open LeanVM.Parameters LeanVM.Prover
open ProverAsm.Contract.Layout ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage
open ProverAsm.Model.End.Repr (CallShape callRepr)
open ProverAsm.Model.End (HeapBlock EntryTypes)
open ProverAsm.Model.Orch (Execution Blocks)
open ProverAsm.Contract.Bus.LayoutDrop ProverAsm.Contract.Bus.Callees
open ProverAsm.Commit.X64.Ood.Entry (WordsKept)
open ProverX64V3Clmul.DropGlue (vecVecFree vecVecReads VecOk)
open ProverX64V3Clmul.Shim.ProveExec (hF)
open ProverX64V3Clmul.Shim.ProveJoin.Rows

/-- The blocks of the two `Vec`s of columns at `a` and `a'`, of `n` and `n'` columns, in the order of their drop. -/
def colBlocks (d : DataMem) (a a' : BitVec 64) (n n' : Nat) : List (BitVec 64 × Nat) :=
  ((List.range n).map fun i ↦ vecBlock d (off (vecBlock d a 24).1 (24 * i)) 8) ++ [vecBlock d a 24] ++ (((List.range n').map fun i ↦ vecBlock d (off (vecBlock d a' 24).1 (24 * i)) 8) ++ [vecBlock d a' 24])

/-- The blocks of a `Witness` are the stack's and the columns'. -/
theorem witness_perm (d : DataMem) (p : BitVec 64) : (witnessBlocks d p).Perm (vecBlock d p 8 :: colBlocks d (off p 24) (off p 48) 36 27) := by
  unfold witnessBlocks colBlocks
  dsimp only
  rw [show LeanVM.Protocol.Verifier.keccakOutputWords = 36 from ProverAsm.Model.Witness.Columns.keccakOutputWords_eq, show LeanVM.Protocol.Verifier.keccakInputWords = 27 from ProverAsm.Model.Witness.Columns.keccakInputWords_eq]
  generalize (List.range 36).map _ = A
  generalize (List.range 27).map _ = B
  generalize vecBlock d p 8 = s
  generalize vecBlock d (off p 24) 24 = a
  generalize vecBlock d (off p 48) 24 = b
  simp only [List.cons_append, List.nil_append, List.append_assoc]
  refine .cons s ?_
  refine .trans (.cons a ?_) List.perm_middle.symm
  refine .trans (List.perm_middle (l₁ := A) (a := b)).symm ?_
  exact .append_left A (List.perm_append_singleton b B).symm

namespace AtPacket
variable [CallShape] [Host] {Block : Type} {cold : Option Nat} {rt : Runtime} {S : Nat} {σ σ1 σ' σe : RtState} {T T' : Nat} {pool wp pool' wp' cell tb q : BitVec 64} {off' : Nat} {sc sc' : Scratches} {x : ProverAsm.Statement.Input}
  {program : ProverAsm.Model.Shim.Program} {bl ebl kbl : List HeapBlock} {e : Execution (EntryTypes RunTrace Block)} {ks : Blocks} {ρ : Nat} {mx d m1 m2 m' : MachineData} {a : BuildArgs}
  {Y : ProverAsm.Model.Witness.Columns.StackWitness} {Q : BitVec 64 × BitVec 64} {iv pi : LeanVM.Protocol.Digest256} {lines : Nat → BitVec 64 × Nat}
  (Z : AtPacket cold rt S σ T pool wp cell tb off' sc x program bl ebl kbl e ks ρ mx d σ1 m1 σ' T' pool' wp' sc' a Y Q iv pi m2 σe lines m')
include Z

local notation "wit" => witnessBlocks m2.dmem (frameAt m2 1824)
local notation "lay" => layoutBlocks a.layout m2.dmem (frameAt m2 1896)
local notation "cols" => colBlocks m'.dmem (xf mx 1848) (xf mx 1872) 36 27

/-- **The workers' array is a block, so the threads are few.** -/
theorem few : FewThreads T' := by
  unfold FewThreads
  by_cases h2 : 2 ≤ T'
  · have := (Z.liveE.2.2 _ (Z.carried.ready.1.2.2.2.2.2.2.1 h2).2.1).2.2.2.1
    have e : workerBytes = 24 := rfl
    simp only [e] at this
    omega
  · omega

/-- The constants of Keccak. -/
theorem rc : ProverAsm.Statement.TranscriptTier.RcAt m'.dmem := by
  have h := (Z.entry.base.image.file.table _ (by decide +kernel : (ProverAsm.Statement.Keccak.rcLabel, ProverAsm.Statement.Keccak.rcBytes) ∈ proveImageAll.tables)).1
  exact fun i hi ↦ (Z.fixed ⟨_, table_fixed (by decide +kernel : (ProverAsm.Statement.Keccak.rcLabel, ProverAsm.Statement.Keccak.rcBytes) ∈ proveImageAll.tables), ProverAsm.Runtime.inRange_add hi⟩).trans (h i hi)

section
variable (hw : WordsKept m2 m')
include hw

/-- A word of the frame that the run from 2656 keeps. -/
theorem kept_word {o v : Nat} (ho : o ∈ ProverAsm.Commit.X64.Ood.Entry.keptWords) (h : ProverAsm.Runtime.WordAt m2.dmem (frameAt m2 o) 8 v) : ProverAsm.Runtime.WordAt m'.dmem (xf mx o) 8 v := by
  rw [← Z.frame]
  exact h.of_agree fun i hi ↦ hw.2 o ho i hi

omit [CallShape] [Host] Z in
theorem kept_wit : ∀ i < 312, m'.dmem.get? (frameAt m2 1824 + BitVec.ofNat 64 i) = m2.dmem.get? (frameAt m2 1824 + BitVec.ofNat 64 i) := fun i hi ↦ by
  have h := hw.2 (1824 + 8 * (i / 8)) ((by decide : ∀ j : Fin 39, 1824 + 8 * j.val ∈ ProverAsm.Commit.X64.Ood.Entry.keptWords) ⟨i / 8, by omega⟩) (i % 8) (by omega)
  have e : frameAt m2 (1824 + 8 * (i / 8)) + BitVec.ofNat 64 (i % 8) = frameAt m2 1824 + BitVec.ofNat 64 i := by
    rw [frameAt_add, frameAt_add]
    congr 1
    omega
  rwa [e] at h

/-- The `Program`, the bound of an allocation, and the result's address. -/
theorem early : ProverAsm.Runtime.WordAt m'.dmem (xf mx 224) 8 (reg mx .rsi).toNat ∧ ProverAsm.Runtime.WordAt m'.dmem (xf mx 920) 8 (2 ^ 63 - 8) ∧ ProverAsm.Runtime.WordAt m'.dmem (xf mx 1816) 8 (reg mx .rdi).toNat ∧
    frameWord m2 136 = (reg mx .r9).toNat := by
  have hs := Z.built.slots
  have hr : ∀ o, frameAt m1 o = frameAt m2 o := fun o ↦ by unfold frameAt; rw [Z.built.rsp]
  obtain ⟨-, -, -, -, hregs, -⟩ := id Z.start.layout
  have ha := Z.start.head.args
  have r12 : reg m1 .r12 = reg mx .rsi := (hregs (.r12, fun m ↦ reg m .rsi) (by simp [proveLayoutOfLoc])).trans (ha .rsi (by simp))
  have r13 : reg m1 .r13 = reg mx .r9 := (hregs (.r13, fun m ↦ reg m .r9) (by simp [proveLayoutOfLoc])).trans (ha .r9 (by simp))
  have r14 : reg m1 .r14 = reg mx .rdi := (hregs (.r14, fun m ↦ reg m .r14) (by simp [proveLayoutOfLoc])).trans Z.start.head.r14
  have h1 := hs (frameAt m1 224, 8, (reg m1 .r12).toNat) (by simp [proveBuildLoc])
  have h2 := hs (frameAt m1 920, 8, 2 ^ 63 - 8) (by simp [proveBuildLoc])
  have h3 := hs (frameAt m1 1816, 8, (reg m1 .r14).toNat) (by simp [proveBuildLoc])
  have h4 := hs (frameAt m1 136, 8, (reg m1 .r13).toNat) (by simp [proveBuildLoc])
  dsimp only at h1 h2 h3 h4
  rw [hr] at h1 h2 h3 h4
  rw [r12] at h1
  rw [r14] at h3
  rw [r13] at h4
  exact ⟨Z.kept_word hw (by decide) h1, Z.kept_word hw (by decide) h2, Z.kept_word hw (by decide) h3, h4.2⟩

/-- **The `Witness` is as it was at 2656.** -/
theorem carriedW : witnessBlocks m'.dmem (xf mx 1824) = wit ∧ layoutBlocks a.layout m'.dmem (xf mx 1896) = lay ∧ ProverAsm.Contract.Bus.Callees.LayoutAt m'.dmem (xf mx 1896) a.layout ∧ WitnessKept a Y m' ∧ (∀ o, frameAt m' o = xf mx o) ∧
    wordOf m'.dmem (xf mx 1848) 8 = 36 ∧ wordOf m'.dmem (xf mx 1872) 8 = 27 := by
  obtain ⟨-, h1, h2, h3, h4⟩ := witness_carried Z.built Z.carried (fun b hb ↦ Z.trace.lend.live b hb) (kept_wit hw)
  have word : ∀ o ∈ [1848, 1872], wordOf m'.dmem (xf mx o) 8 = wordOf m2.dmem (frameAt m2 o) 8 := fun o ho ↦ by
    rw [← Z.frame]
    exact ProverAsm.Model.End.Repr.wordOf_agree fun i hi ↦ hw.2 o ((by decide : ∀ o ∈ [1848, 1872], o ∈ ProverAsm.Commit.X64.Ood.Entry.keptWords) o ho) i hi
  rw [Z.frame] at h1 h2 h3
  refine ⟨by rw [Z.frame]; exact h1, by rw [Z.frame]; exact h2, h3, h4, fun o ↦ ?_, (word 1848 (by simp)).trans Z.built.caps.1, (word 1872 (by simp)).trans Z.built.caps.2⟩
  rw [← Z.frame]
  unfold frameAt
  rw [Z.carried.rsp]

/-- The blocks of the `Witness` at 2656: the stack's, and the columns' as they are at 3748. -/
theorem wit_perm : (wit).Perm (vecBlock m'.dmem (xf mx 1824) 8 :: cols) := by
  obtain ⟨h, -⟩ := Z.carriedW hw
  rw [← h]
  have e : ∀ k, ProverAsm.Statement.Commit.off (xf mx 1824) k = xf mx (1824 + k) := fun k ↦ by unfold ProverAsm.Statement.Commit.off xf; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have := witness_perm m'.dmem (xf mx 1824)
  rwa [e, e] at this

/-- **The `Layout` and its blocks**, which hold all that it says. -/
theorem layout_in : LayoutIn m'.dmem (xf mx 1896) lay a.layout := by
  obtain ⟨-, h2, h3, -⟩ := Z.carriedW hw
  intro d' hd
  have m : ProverAsm.Contract.Prove.Moved m'.dmem d' (xf mx 1896) (xf mx 1896) 208 := fun i hi ↦ hd _ (.inl (ProverAsm.Runtime.inRange_add hi))
  have hb : ∀ q, InRegions (layoutBlocks a.layout m'.dmem (xf mx 1896)) q → d'.get? q = m'.dmem.get? q := fun q hq ↦ hd q (.inr (h2 ▸ hq))
  exact ⟨layoutAt_move h3 m hb, h2.symm.trans (layoutBlocks_move h3 m hb).symm⟩

theorem sides {W : LeanVM.Prover.Witness} (hW : ProverAsm.Contract.Bus.Balance.sidesOf W.layout = (a.layout.push.map ofLayoutBlock, a.layout.pull.map ofLayoutBlock, a.layout.count.map ofLayoutBlock)) :
    ∀ d, (∀ p, InRange (xf mx 1896) 208 p ∨ InRegions lay p → d.get? p = m'.dmem.get? p) → SidesAt d mx W := fun d' hd ↦ by
  obtain ⟨h1, h2⟩ := Z.layout_in hw d' hd
  have h := sides_at hW h1 fun b hb ↦ ?_
  · have e : ∀ k, ProverAsm.Statement.Commit.off (xf mx 1896) k = xf mx (1896 + k) := fun k ↦ by unfold ProverAsm.Statement.Commit.off xf; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rw [e, e] at h
    obtain ⟨s1, s2, s3⟩ := h
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact s1
    · exact s2
    · exact s3
  · rw [← h2] at hb
    exact (Z.built.state.rt.2.2.1.2.2 b (Z.old_live b (List.mem_append_right _ hb)).1).2.1

/-- **The virtual columns**, in the blocks `cols`. -/
theorem virtuals {W : LeanVM.Prover.Witness} (hW : Y.words.size ≤ 36 → Y.inputs.size ≤ 27 → Y.words.size = 36 ∧ Y.inputs.size = 27 ∧ (∀ k < 36, Y.words.getD k #[] = W.cols.getD (116 + k) #[]) ∧ ∀ k < 27, Y.inputs.getD k #[] = W.cols.getD (152 + k) #[])
    (hp : ∀ c, 116 ≤ c → c < 179 → 0 < (W.cols.getD c #[]).size) :
    ((cols).map (·.1) = vecVecFree m'.dmem (xf mx 1848) ++ vecVecFree m'.dmem (xf mx 1872) ∧ VecOk m'.dmem (xf mx 1848) ∧ VecOk m'.dmem (xf mx 1872) ∧
      ∀ r ∈ vecVecReads m'.dmem (xf mx 1848) ++ vecVecReads m'.dmem (xf mx 1872), ∃ c ∈ cols, Shim.Drop.Within r.1 r.2 c.1 c.2) ∧ VirtualAt m'.dmem mx (W.cols.toList.map Array.toList) cols := by
  obtain ⟨-, -, -, ⟨⟨-, v1, v2, -⟩, -⟩, hf, c1, c2⟩ := Z.carriedW hw
  have e1 : ProverAsm.Statement.at' (frameAt m' 1824) 24 = xf mx 1848 := (frameAt_add m' 1824 24).trans (hf _)
  have e2 : ProverAsm.Statement.at' (frameAt m' 1824) 48 = xf mx 1872 := (frameAt_add m' 1824 48).trans (hf _)
  rw [e1] at v1
  rw [e2] at v2
  have cap : ∀ {p : BitVec 64} {xs : List (List K)} {n : Nat}, ProverAsm.Statement.VecAt (fun _ ↦ True) 24 8 (ProverAsm.Statement.VecKAt (fun _ ↦ True)) m'.dmem p xs → wordOf m'.dmem p 8 = n → xs.length ≤ n := fun h he ↦ by
    obtain ⟨c, _, h0, -, -, hle, -⟩ := h
    rwa [← he, (ProverAsm.Bus.X64.wordAt_of_usizeAt (ProverAsm.Commit.X64.Ood.usizeAt_of_natAt h0)).2]
  have l1 := cap v1 c1
  have l2 := cap v2 c2
  rw [List.length_map, Array.length_toList] at l1 l2
  obtain ⟨n1, n2, g1, g2⟩ := hW l1 l2
  have m1 : (Y.words.toList.map (·.toList)).length = 36 := by rw [List.length_map, Array.length_toList, n1]
  have m2 : (Y.inputs.toList.map (·.toList)).length = 27 := by rw [List.length_map, Array.length_toList, n2]
  have pos : ∀ (v : Array (Array K)) n b, v.size = n → b + n ≤ 179 → 116 ≤ b → (∀ k < n, v.getD k #[] = W.cols.getD (b + k) #[]) → ∀ x ∈ v.toList.map (·.toList), 0 < x.length := fun v n b hn hb hb' hg x hx ↦ by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hy
    rw [Array.length_toList] at hk
    have h1 := hg k (hn ▸ hk)
    have h2 := hp (b + k) (by omega) (by omega)
    rw [← h1, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hk] at h2
    exact h2
  obtain ⟨a1, a2, a3, a4, a5⟩ := vecs_of v1 (by rw [m1]; exact c1) (by omega) (pos _ 36 116 n1 (by decide) (by decide) g1)
  obtain ⟨b1, b2, b3, b4, b5⟩ := vecs_of v2 (by rw [m2]; exact c2) (by omega) (pos _ 27 152 n2 (by decide) (by decide) g2)
  rw [m1] at a1 a2 a3 a5
  rw [m2] at b1 b2 b3 b5
  have arr : ∀ {p : BitVec 64} {n}, wordOf m'.dmem p 8 = n → vecBlock m'.dmem p 24 = ((vecBlock m'.dmem p 24).1, 24 * n) := fun h ↦ by unfold vecBlock; rw [h]
  refine ⟨⟨?_, a4, b4, fun r hr ↦ ?_⟩, fun s hs ↦ ?_⟩
  · rw [a3, b3]
    unfold colBlocks
    simp only [List.map_append, List.map_map, List.map_cons, List.map_nil, Function.comp_def]
  · rw [a5, b5] at hr
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · refine ⟨_, by unfold colBlocks; exact List.mem_append_left _ (List.mem_append_right _ (List.mem_singleton_self _)), ?_⟩
      rw [arr c1]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · refine ⟨_, by unfold colBlocks; exact List.mem_append_right _ (List.mem_append_right _ (List.mem_singleton_self _)), ?_⟩
      rw [arr c2]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · simp only [virtSides, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · refine ⟨_, a1, fun i hi ↦ ⟨(vecBlock m'.dmem (off (vecBlock m'.dmem (xf mx 1848) 24).1 (24 * i)) 8).1, ?_, (vecBlock m'.dmem (off (vecBlock m'.dmem (xf mx 1848) 24).1 (24 * i)) 8).2, ?_, ?_⟩⟩
      · have := (a2 i hi).1
        rwa [col_list, g1 i hi, ← col_list] at this
      · unfold colBlocks
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))
      · have := (a2 i hi).2
        rwa [col_list, g1 i hi, ← col_list] at this
    · refine ⟨_, b1, fun i hi ↦ ⟨(vecBlock m'.dmem (off (vecBlock m'.dmem (xf mx 1872) 24).1 (24 * i)) 8).1, ?_, (vecBlock m'.dmem (off (vecBlock m'.dmem (xf mx 1872) 24).1 (24 * i)) 8).2, ?_, ?_⟩⟩
      · have := (b2 i hi).1
        rwa [col_list, g2 i hi, ← col_list] at this
      · unfold colBlocks
        exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩))
      · have := (b2 i hi).2
        rwa [col_list, g2 i hi, ← col_list] at this

end

end AtPacket

#guard_axioms AtPacket.few
#guard_axioms AtPacket.virtuals
#guard_axioms AtPacket.sides

end ProverX64V3Clmul.Shim.ProveJoin.BusInputs
