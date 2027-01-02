module

public import ProverAsm.Runtime.X64.Topology.Stops
public import ProverAsm.Runtime.X64.Topology.Body

/-!
# Sizes that no allocation can have, in `TOPOLOGY`'s setup

The code stops where a size is `2 ^ 63` or more. Each such size is a sum of a few lengths and twice a capacity, and each of these is a part of a live block or a small constant. So a live block has `2 ^ 61` bytes (`BigLive`), and
it is a range of the data memory (`BigRange`).
-/

namespace ProverAsm.Runtime.Topo

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Runtime.Hrk

@[expose] public section

/-- **A live block of `2 ^ 61` bytes or more.** -/
def BigLive (σ : RtState) : Prop := ∃ b ∈ σ.live, 2 ^ 61 ≤ b.2

end

public section

theorem _root_.ProverAsm.Runtime.BigRange.kept {d d' : DataMem} (h : BigRange d) (hk : Kept d d') : BigRange d' :=
  let ⟨a, h1, h2⟩ := h
  ⟨a, fun i hi ↦ hk _ (h1 i hi), h2⟩

section
variable [Kraken.Labels] {rt : Runtime} {σ0 σ : RtState} {take L R : List Blk} {W : BitVec 64 → Prop} {m0 m : MachineData}

/-- A live block is data memory. -/
theorem BigLive.range (hb : BigLive σ) (h : RtAt rt σ m.dmem) : BigRange m.dmem :=
  let ⟨b, h1, h2⟩ := hb
  let h3 := h.2.1.2.2 b h1
  .of h2 h3.1 h3.2.1

/-- A block of the function's. -/
theorem Body.bigLive (h : Body rt σ0 take W R m0 σ L m) {b : Blk} (hb : b ∈ L) (h2 : 2 ^ 61 ≤ b.2) : BigLive σ :=
  ⟨b, h.mem_live hb, h2⟩

/-- **A block that was live at the entry is live** where the function holds the blocks that it took. -/
theorem Body.big (h : Body rt σ0 take W R m0 σ take m) (hl : σ0.live.Perm (take ++ R)) (hb : BigLive σ0) : BigRange m.dmem := by
  obtain ⟨K, hK⟩ := h.live
  obtain ⟨b, h1, h2⟩ := hb
  refine BigLive.range ⟨b, hK.mem_iff.mpr ?_, h2⟩ h.at_
  have h3 := hl.mem_iff.mp h1
  rw [List.mem_append] at h3 ⊢
  exact h3.imp_right fun h ↦ List.mem_append_right _ h

/-- The live block of a buffer has fewer than `2 ^ 56` bytes, so fewer than `2 ^ 63`. -/
theorem cap_lt63 {p : BitVec 64} {cap : Nat} {d : DataMem} (h : RtAt rt σ d) (hl : σ.live.Perm (bufBlk p cap ++ R)) : cap < 2 ^ 63 := by
  by_cases h0 : cap = 0
  · omega
  · exact Nat.lt_trans (h.2.1.2.2 (p, cap) (hl.mem_iff.mpr (List.mem_append_left _ (by rw [bufBlk, ite_eq_right h0]; exact List.mem_singleton_self _)))).2.2.2.1 (by decide)

omit [Kraken.Labels] in
/-- A buffer of `2 ^ 61` bytes is a live block. -/
theorem big_buf {p : BitVec 64} {cap : Nat} (hl : σ.live.Perm (bufBlk p cap ++ R)) (h : 2 ^ 61 ≤ cap) : BigLive σ :=
  ⟨(p, cap), hl.mem_iff.mpr (List.mem_append_left _ (by rw [bufBlk, ite_eq_right (by omega)]; exact List.mem_singleton_self _)), h⟩

end

end

end ProverAsm.Runtime.Topo
