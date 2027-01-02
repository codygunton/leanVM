module

public import ProverAsm.Bus.X64.LeaveGroups.FrStep

/-!
# `leave_groups`' return

After the frees (`PF` with the state's nine words stored), memory changed only in the frame, the state's first
`72` bytes, the runtime's memory, what was not data memory and the state's old blocks: the state is the model's
`leaveGroups`, its values the rows (`toRows`) in the new block, no groups and no spare (`Inp.post`).
-/

namespace ProverAsm.Bus.X64.LeaveGroups

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.LayoutTables
open ProverAsm.Bus.X64.ProductsInto (flatMap_getElem?_uniform flatMap_length_uniform bytesAt_of_get?)

set_option Elab.async false

@[expose] public section

/-- The buffers after the frees: the rows' block of `64 n` scalars, no groups and no spare (dangling `64`). -/
def bufs' (n : Nat) (p op : BitVec 64) : LayerBufs := ⟨p, 64 * n, 64, 0, 64, 0, op⟩

end

public section

/-- The model's state after `leave_groups` with groups. -/
theorem leaveGroups_eq {ly : Layer} (h : 0 < nG ly) :
    ProverAsm.Model.Gkr.LayerState.leaveGroups ly =
      { ly with values := ProverAsm.Model.Gkr.Vertical.toRows ly.groups ly.ones, groups := #[] } := by
  unfold ProverAsm.Model.Gkr.LayerState.leaveGroups
  have he : ly.groups.isEmpty = false := by
    rw [Array.isEmpty_eq_false_iff]; unfold nG at h; exact fun h0 ↦ by simp [h0] at h
  simp only [he, Bool.false_eq_true, ite_false]
  rfl

/-- **The rows**, written below `64 n`, as the model's `toRows`. -/
theorem rows_esAt {ly : Layer} {d : DataMem} {p : BitVec 64} (hnw : NoWrap p (1536 * nG ly))
    (h : RowsBelow ly d p (64 * nG ly)) :
    EsAt d p (ProverAsm.Model.Gkr.Vertical.toRows ly.groups ly.ones).toList := by
  have hsz : (ProverAsm.Model.Gkr.Vertical.toRows ly.groups ly.ones).toList.length = 64 * nG ly := by
    rw [Array.length_toList, toRows_size]
  refine ⟨by rw [hsz, show 24 * (64 * nG ly) = 1536 * nG ly by omega]; exact hnw, bytesAt_of_get? fun i hi ↦ ?_⟩
  rw [flatMap_length_uniform _ E_toBytes_length, hsz] at hi
  have hj : i / 24 < 64 * nG ly := by omega
  rw [show i = 24 * (i / 24) + i % 24 by omega, flatMap_getElem?_uniform _ E_toBytes_length _ (Nat.mod_lt _ (by decide)),
    Array.getElem?_toList, Array.getElem?_eq_getElem (by rw [toRows_size]; exact hj), Option.bind_some]
  have hrow := h (i / 24) hj (i % 24) (by rw [E_toBytes_length]; exact Nat.mod_lt _ (by decide))
  rw [addr_add] at hrow
  rw [hrow, ← List.getElem?_eq_getElem]
  unfold rowOf
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by rw [toRows_size]; exact hj)]
  rfl

section
variable [Host] {rt : Runtime} {S : Nat} {σ0 : RtState} {ly : Layer} {b : LayerBufs} {m0 : MachineData}
  {g : Nat → BitVec 64}
variable (I : Inp rt S σ0 ly b m0)
include I

/-- The runs are no block of the state's. -/
theorem Inp.ones_not_block : (b.op, 16 * ly.ones.length) ∉ b.blocks := fun h ↦ by
  have hpos := of_decide_eq_true (List.mem_filter.mp h).2
  have h0 : 0 < ly.ones.length := by simp only at hpos; omega
  have := (I.apart_blocks h).2.2 h0
  unfold Apart at this
  have := (I.region (ones_mem m0 b h0)).1.1
  unfold NoWrap at this
  simp only at *
  omega

/-- **`leave_groups`' return**, after the frees. -/
theorem Inp.post (hS : 256 ≤ S) {s : Nat} {d : MachineData} (hP : PF rt σ0 m0 ly b s 9 g d) (hsv : SavedRel (rtRel (RelF σ0 b)) m0 d)
    (hfr : SameOutside m0.dmem d.dmem fun a ↦ FrB m0 a ∨ (∃ i, i < 72 ∧ a = reg m0 .rdi + BitVec.ofNat 64 i) ∨
      Hp σ0 m0 g a ∨ OutF σ0 S m0 b a ∨ Unm m0 a) :
    LeaveGroupsPost rt S σ0 ly b m0 d := by
  obtain ⟨hd, ⟨hpos, -, -, -, -, h29⟩, ⟨hg0, hal⟩, ⟨σ, hrt, hown, hl1, hl2, -, hB⟩, hrows, hws⟩ := hP
  obtain ⟨hS0, hS1⟩ := I.stack
  have hsz : 1536 * nG ly < 2 ^ 63 := I.size
  have hsnw := (I.region (state_mem m0 ly b)).1.1
  unfold NoWrap at hsnw
  simp only at hsnw
  -- a byte the function only read is as at the entry
  have keep : ∀ a, (m0.dmem.get? a).isSome → ¬σ0.own a → ¬scratchRet m0 S a → ¬InRegions b.blocks a →
      (∀ i < 72, a ≠ reg m0 .rdi + BitVec.ofNat 64 i) → d.dmem.get? a = m0.dmem.get? a :=
    fun a hm hn hs hb hst ↦ hfr a fun h ↦ by
      rcases h with h | ⟨i, hi, he⟩ | h | (h | h) | h
      · exact hs (I.frame_scratch hS h).2
      · exact hst i hi he
      · rcases h with h | h
        · exact hn h
        · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
      · exact I.not_out hn hs h
      · exact hb h
      · unfold Unm at h; rw [Option.isNone_iff_eq_none.mp h] at hm; cases hm
  have keepB : ∀ i < 104, 72 ≤ i → d.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) = m0.dmem.get? (reg m0 .rdi + BitVec.ofNat 64 i) := fun i hi h72 ↦ by
    obtain ⟨hm0, hn0, hb0, -⟩ := I.state_facts hi
    refine keep _ hm0 hn0 (I.not_stack (state_mem m0 ly b) hi) hb0 fun j hj he ↦ ?_
    have := congrArg BitVec.toNat he
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
    omega
  have keepS : ∀ {o v : Nat}, 72 ≤ o → o + 8 ≤ 104 → UsizeAt m0.dmem (off (reg m0 .rdi) o) v →
      UsizeAt d.dmem (off (reg m0 .rdi) o) v := fun {o v} ho ho8 hu ↦ UsizeAt.of_eq hu fun t ht ↦ by
    rw [addr_add]
    exact keepB _ (by omega) (by omega)
  have hoap : 0 < ly.ones.length → _ := I.state_ones
  have hlen := I.len16
  have honw := I.ones_at.1
  unfold NoWrap at honw
  unfold Apart at hoap
  have keepO : ∀ {o v : Nat}, o + 8 ≤ 16 * ly.ones.length → UsizeAt m0.dmem (off b.op o) v →
      UsizeAt d.dmem (off b.op o) v := fun {o v} ho hu ↦ UsizeAt.of_eq hu fun t ht ↦ by
    rw [addr_add]
    obtain ⟨hm0, hn0, hs0⟩ := I.ones_facts (i := o + t) (by omega)
    refine keep _ hm0 hn0 hs0 (I.not_blocks (ones_mem m0 b (by omega)) I.ones_not_block (by simp only; omega))
      fun i hi he ↦ ?_
    have := congrArg BitVec.toNat he
    rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
    omega
  obtain ⟨⟨cap, h0, h8, h16, hle, hcap, hne, hal8⟩, hnwo, hr⟩ := I.ones_vec
  have hn64 : 64 * nG ly < 2 ^ 63 := by omega
  have w26 : (g 26).toNat % 8 = 0 := by omega
  refine ⟨σ, bufs' (nG ly) (g 26) b.op, ⟨saved_rt _ hsv fun _ h ↦ h, hrt.1.1, hrt.1.2.1, hfr.mono fun a h ↦ ?_,
      fun a ho ↦ (hown a ho).elim .inl fun h ↦ .inr (h.imp id fun ⟨x, hx, hxa⟩ ↦ ⟨x, List.mem_cons_of_mem _ hx, hxa⟩),
      hrt.1.2.2, hrt.2.2⟩, hd, hrt.2.1, hl2.1, fun x hx ↦ (hl2.2 x hx).symm.imp_right fun e ↦ ?_, fun x hx ↦ ?_, fun p ⟨x, hx, hp⟩ ↦ ?_, ?_, ?_, rfl, .inr ⟨rfl, rfl, rfl, rfl, hws 8 (by decide), keepB, ?_, rfl⟩⟩
  · rcases h with h | ⟨i, hi, rfl⟩ | h | (h | h) | h
    · exact .inr (.inl (I.frame_scratch hS h).1)
    · exact .inr (.inr (.inl ⟨_, List.mem_cons_self, inRange_add_lt (by omega) (by omega)⟩))
    · exact h.elim .inl fun h ↦ .inr (.inr (.inr h))
    · rcases h with h | h
      · exact .inl h
      · refine .inr (.inl ?_)
        unfold scratch
        unfold InRange at h ⊢
        omega
    · obtain ⟨x, hx, hxa⟩ := h
      exact .inr (.inr (.inl ⟨x, List.mem_cons_of_mem _ hx, hxa⟩))
    · exact .inr (.inr (.inr h))
  · rw [e]
    refine List.mem_filter.mpr ⟨?_, decide_eq_true (by simp only; omega)⟩
    simp only [bufs', List.mem_cons, Prod.mk.injEq, true_and]
    omega
  · have hx' : x = (g 26, 1536 * nG ly) := by
      simp only [bufs', LayerBufs.blocks, List.mem_filter, List.mem_cons, List.not_mem_nil, or_false,
        decide_eq_true_eq] at hx
      rcases hx with ⟨rfl | rfl | rfl, h⟩
      · simp only [Prod.mk.injEq, true_and]; omega
      · simp at h
      · simp at h
    exact hx' ▸ hl1
  · rw [List.mem_singleton] at hx
    subst hx
    rw [inRange_iff (I.region (state_mem m0 ly b)).1.1] at hp
    obtain ⟨i, hi, rfl⟩ := addr_of_range hp.1 hp.2
    obtain ⟨hm0, hn0, hb0, -⟩ := I.state_facts hi
    exact own_miss hown hm0 hn0 hb0
  · have w0 : UsizeAt d.dmem (reg m0 .rdi) (64 * nG ly) := by
      rw [← show off (reg m0 .rdi) 0 = reg m0 .rdi from BitVec.add_zero _]; exact hws 0 (by decide)
    have o2 : ∀ x y : Nat, off (off (reg m0 .rdi) x) y = off (reg m0 .rdi) (x + y) := fun x y ↦ addr_add _ x y
    rw [leaveGroups_eq hpos]
    show LayerAt d.dmem (reg m0 .rdi) (g 26) (64 * nG ly)
      { ly with values := ProverAsm.Model.Gkr.Vertical.toRows ly.groups ly.ones, groups := #[] }
    have hlen : (ProverAsm.Model.Gkr.Vertical.toRows ly.groups ly.ones).toList.length = 64 * nG ly := by
      rw [Array.length_toList, toRows_size]
    refine ⟨⟨⟨64 * nG ly, w0, hws 1 (by decide), hlen ▸ hws 2 (by decide), hlen ▸ le_rfl, hn64, hg0, w26⟩,
        rows_esAt hB.2.1 hrows⟩, w0,
      ⟨64, ⟨0, hws 3 (by decide), by rw [o2]; exact hws 4 (by decide), by rw [o2]; exact hws 5 (by decide),
        le_rfl, by decide, by decide, by decide⟩, fun i h ↦ absurd h (Nat.not_lt_zero _)⟩,
      ⟨b.op, ⟨cap, keepS (by decide) (by decide) h0,
        by rw [o2] at h8 ⊢; exact keepS (by decide) (by decide) h8,
        by rw [o2] at h16 ⊢; exact keepS (by decide) (by decide) h16, hle, hcap, hne, hal8⟩,
        hnwo, fun i hi ↦ ?_⟩,
      keepS (by decide) (by decide) I.lay.2.2.2.2⟩
    have hi' : i < ly.ones.length := hi
    exact ⟨keepO (by omega) (hr i hi').1, keepO (by omega) (hr i hi').2⟩
  · exact ⟨by rw [← show off (reg m0 .rdi) 0 = reg m0 .rdi from BitVec.add_zero _]; exact hws 0 (by decide),
      hws 1 (by decide), hws 3 (by decide), hws 4 (by decide), hws 6 (by decide), hws 7 (by decide),
      keepS (by decide) (by decide) I.bufs.2.2.2.2.2.2⟩
  · show Fresh S σ0 σ m0 d (g 26) (24 * (64 * nG ly))
    rw [show 24 * (64 * nG ly) = 1536 * nG ly by omega]
    refine ⟨⟨hB.1, hB.2.1, fun i hi ↦ ?_⟩, hl1, fun h ↦ ?_⟩
    · refine ⟨(hB.2.2 i hi).1.imp_right .inl, (hB.2.2 i hi).2, fun hs ↦ ?_⟩
      obtain ⟨hm0, hn0⟩ := I.stack_ok hs
      exact old_new hB hi hm0 hn0 rfl
    · have h0 : 0 < 1536 * nG ly := by omega
      have hmap := (I.rt.2.2.1.2.2 _ h).1 0 h0
      have hno := I.rt.2.2.1.1 _ h 0 h0
      exact old_new hB h0 hmap hno rfl

end

end

end ProverAsm.Bus.X64.LeaveGroups
