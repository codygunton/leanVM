module

public import ProverX64V3Clmul.Shim.ProgramNew.Chunk.Ins.Rt
public import ProverX64V3Clmul.Shim.ProgramNew.Err.Facts

/-!
# The function's runtime across a call that moves one of its blocks

`RtInAt.swap`: a call (`grow_one`) whose `RtPost` takes back at most one block `old` of the
function's and hands out at most one `new`: the function then holds `new` and the rest `K` of its
blocks.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Chunk

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Model.End ProverAsm.Model.End.Repr

set_option Elab.async false

@[expose] public section

variable {Tb : Prop}

theorem perm_swap3 {α : Type} (A B C : List α) : (A ++ (B ++ C)).Perm (B ++ (A ++ C)) := by
  rw [← List.append_assoc, ← List.append_assoc]
  exact List.perm_append_comm.append_right C

/-- At most one element. -/
def AtMostOne {α : Type} (l : List α) : Prop := l = [] ∨ ∃ x, l = [x]

theorem AtMostOne.nodup {α : Type} {l : List α} (h : AtMostOne l) : l.Nodup := by
  rcases h with rfl | ⟨x, rfl⟩
  · exact List.nodup_nil
  · exact List.nodup_singleton x

/-- The live list with `old` erased. -/
theorem mem_foldl_erase {α : Type} [BEq α] [LawfulBEq α] {old l : List α} (h : AtMostOne old)
    {b : α} (hb : b ∈ l) (ho : b ∉ old) : b ∈ old.foldl List.erase l := by
  rcases h with rfl | ⟨x, rfl⟩
  · exact hb
  · have hne : b ≠ x := fun he => ho (by rw [he]; exact List.mem_singleton_self _)
    exact (List.mem_erase_of_ne hne).mpr hb

theorem of_mem_foldl_erase {α : Type} [BEq α] [LawfulBEq α] {old l : List α} (h : AtMostOne old)
    {b : α} (hb : b ∈ old.foldl List.erase l) : b ∈ l := by
  rcases h with rfl | ⟨x, rfl⟩
  · exact hb
  · exact List.mem_of_mem_erase hb

theorem not_mem_foldl_erase {α : Type} [BEq α] [LawfulBEq α] {old l : List α} (h : AtMostOne old)
    (hl : l.Nodup) {b : α} (ho : b ∈ old) : b ∉ old.foldl List.erase l := by
  rcases h with rfl | ⟨x, rfl⟩
  · cases ho
  · rw [List.mem_singleton] at ho
    subst ho
    exact hl.not_mem_erase

theorem vecBlock_one (size cap ptr : Nat) : AtMostOne (vecBlock size cap ptr) := by
  unfold vecBlock
  split
  · exact .inl rfl
  · exact .inr ⟨_, rfl⟩

/-- `RtInAt` in a state of the same data memory and direction flag. -/
theorem RtInAt.congr [Kraken.Labels] {rt : Runtime} {σ0 : RtState} {m0 : MachineData}
    {nb : List HeapBlock} {σ : RtState} {d d' : MachineData} (h : RtInAt Tb rt σ0 m0 nb σ d)
    (hdm : d'.dmem = d.dmem) (hdf : d'.df = d.df) : RtInAt Tb rt σ0 m0 nb σ d' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  refine ⟨hdf.trans h1, ?_, hdm ▸ h3, h4, hdm ▸ h5, h6, h7, hdm ▸ h8, hdm ▸ h9, fun p hp hn => ?_⟩
  · unfold ProverAsm.Bus.X64.RtAt at h2 ⊢
    rw [hdm]
    exact h2
  · show (d'.dmem.get? p).isNone
    rw [hdm]
    exact h10 p hp hn

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {cbs : List UInt8}
  {prog : List ProverAsm.Model.Execute.Op} {hints : List (Nat × List ProverAsm.Model.Execute.RHint)}
  {cbl : List HeapBlock} {m0 : MachineData}

/-- **The function's runtime across a call that swaps a block**: the function's blocks `nb` are `old`
and `K`, the call takes back `old` (at most one block) and hands out `new` (at most one, not `old`),
`G` within `nb`; then the function holds `nb'`, `new` and `K`. -/
theorem RtInAt.swap (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0)
    {nb nb' old new K : List HeapBlock} {σ σ' : RtState} {d1 d2 : MachineData}
    (h : RtInAt Tb rt σ0 m0 nb σ d1) (hp : nb.Perm (old ++ K)) (hp' : nb'.Perm (new ++ K))
    (hold : AtMostOne old) (hnew1 : AtMostOne new) (hdiff : ∀ b ∈ new, b ∉ old) {Sc : Nat}
    {G Gr : BitVec 64 → Prop} (hpost : RtPostRel rt Sc σ σ' G Gr d1 d2) (hk0 : KeptRel (rtRel σ0.own) m0.dmem d1.dmem)
    (hdf : d2.df = false) (hG : ∀ a, G a → InRegions nb a)
    (hsc : ∀ a, scratch d1 Sc a → scratchRet m0 S a)
    (hlive : σ'.live = new ++ old.foldl List.erase σ.live)
    (hnew : ∀ b ∈ new, ∀ i < b.2, σ.own (b.1 + BitVec.ofNat 64 i) ∨
      (d1.dmem.get? (b.1 + BitVec.ofNat 64 i)).isNone ∨ G (b.1 + BitVec.ofNat 64 i))
    (hh : HoleKept d1 d2) :
    RtInAt Tb rt σ0 m0 nb' σ' d2 := by
  have hnd : nb.Nodup := h.2.2.2.2.2.1.1
  have hnbL : ∀ b ∈ nb, b ∈ σ.live := fun b hb => (h.2.2.2.2.2.1.2 b hb).2.1
  have hndK : (old ++ K).Nodup := hp.nodup_iff.mp hnd
  have hKnb : ∀ b ∈ K, b ∈ nb := fun b hb => hp.mem_iff.mpr (List.mem_append_right _ hb)
  have holdnb : ∀ b ∈ old, b ∈ nb := fun b hb => hp.mem_iff.mpr (List.mem_append_left _ hb)
  have hKold : ∀ b ∈ K, b ∉ old := fun b hb ho =>
    (List.nodup_append.mp hndK).2.2 b ho b hb rfl
  have hσnd : σ.live.Nodup := Err.live_nodup h.2.1.2.1.1
  have hσ'nd : σ'.live.Nodup := Err.live_nodup hpost.2.2.1
  -- `new` is none of `K`
  have hnewK : ∀ b ∈ new, b ∉ K := by
    intro b hb hbK
    have hl : b ∈ old.foldl List.erase σ.live := mem_foldl_erase hold (hnbL b (hKnb b hbK)) (hdiff b hb)
    rw [hlive] at hσ'nd
    exact (List.nodup_append.mp hσ'nd).2.2 b hb b hl rfl
  have hnd' : nb'.Nodup := by
    refine hp'.nodup_iff.mpr (List.nodup_append.mpr ⟨hnew1.nodup, (List.nodup_append.mp hndK).2.1,
      fun a ha b hb he => hnewK a ha (he ▸ hb)⟩)
  refine RtInAt.call hpre h hpost hk0 hdf hG hsc (fun b hb hbn => ?_) (fun b hb => ?_)
    (fun b hb hb' => ?_) hnd' (fun b hb => ?_) (fun b hb hbn i hi => ?_) hh
  · rw [hlive]
    exact List.mem_append_right _ (mem_foldl_erase hold hb fun ho => hbn (holdnb b ho))
  · rw [hlive] at hb
    rcases List.mem_append.mp hb with hb | hb
    · exact .inr (hp'.mem_iff.mpr (List.mem_append_left _ hb))
    · exact .inl (of_mem_foldl_erase hold hb)
  · rcases List.mem_append.mp (hp.mem_iff.mp hb) with ho | hK
    · rw [hlive] at hb'
      rcases List.mem_append.mp hb' with hn | hf
      · exact absurd ho (hdiff b hn)
      · exact absurd hf (not_mem_foldl_erase hold hσnd ho)
    · exact hp'.mem_iff.mpr (List.mem_append_right _ hK)
  · rw [hlive]
    rcases List.mem_append.mp (hp'.mem_iff.mp hb) with hn | hK
    · exact List.mem_append_left _ hn
    · exact List.mem_append_right _ (mem_foldl_erase hold (hnbL b (hKnb b hK)) (hKold b hK))
  · rcases List.mem_append.mp (hp'.mem_iff.mp hb) with hn | hK
    · exact hnew b hn i hi
    · exact absurd (hKnb b hK) hbn

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Chunk
