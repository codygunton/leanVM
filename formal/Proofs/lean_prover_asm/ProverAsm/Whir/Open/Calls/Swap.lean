module

public import ProverAsm.Whir.Open.Calls.Malloc
import ProverAsm.Heavy

/-!
# A callee that swaps blocks

A function that grows a `Vec` takes the `Vec`'s block `old` and gives the block `new` in its place (`LiveSwap`, `Moved`); it writes the `Vec`'s header, the bytes `V`. Here is a cut after such a call:

- `swap_kept`: the held blocks are `new` and the others, no two of them one.
- `swap_frame`, `swap_own`, `swap_ps`: the frame outside the header, the other blocks' bytes outside it, and the `ProverState` are the same.
- `slot_lent`, `block_lent`: bytes of the frame, and bytes of a held block, that the body may hand to a callee.
-/

namespace ProverAsm.Whir.Open

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverAsm.Statement.TranscriptTier (LiveSwap Moved)
open ProverAsm.Whir.Rec.Kit

set_option linter.unusedSectionVars false

public section

variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 m m' : MachineData} {lines' : Nat → BitVec 64 × Nat} {own old new : List (BitVec 64 × Nat)} {F n : Nat} {V : BitVec 64 → Prop}

/-- The held blocks after a swap. -/
@[expose] def swapped (own old new : List (BitVec 64 × Nat)) : List (BitVec 64 × Nat) := new ++ own.filter (· ∉ old)

theorem mem_swapped {b : BitVec 64 × Nat} : b ∈ swapped own old new ↔ b ∈ new ∨ b ∈ own ∧ b ∉ old := by simp [swapped, List.mem_filter]

section
variable (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (h : CallKept rt S σ T pool wp tb cell sc (F + 8) blocks ps m0 σ' lines' own m) (hF : 48 ≤ F) (hSr : Sr + (F + 8) ≤ S)
  (hp : RtPostRel rt Sr σ' σ'' (fun q ↦ V q ∨ InRegions old q) (InRegions old) m m') (hold : ∀ b ∈ old, b ∈ own)
include H h hF hSr hp hold

omit H hF hSr hp in
/-- **A new block is none of the others.** -/
theorem swap_new (hmv : Moved Sr σ' σ'' m m' old new) (hpos : ∀ b ∈ new, 0 < b.2) {b : BitVec 64 × Nat} (hb : b ∈ new) : b ∉ own ∨ b ∈ old := by
  rcases hmv with rfl | hmv
  · exact .inr hb
  refine Classical.or_iff_not_imp_right.mpr fun ho hb' ↦ ?_
  have hq := inRange_self (a := b.1) (hpos b hb)
  have h0 := (hmv b hb).2.2 0 (hpos b hb)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
  rcases h0.1 with hx | hx | ⟨b', h1, h2⟩
  · exact h.own_rt hb' hq (.inl hx)
  · exact h.own_rt hb' hq (.inr (.inl hx))
  · exact ho (own_eq h hb' (hold b' h1) hq h2 ▸ h1)

/-- **The cut after a swap.** -/
theorem swap_kept (hsp : rspOf m' = rspOf m + 8#64) (hdf : m'.df = false) (hl : LiveSwap σ' σ'' old new) (hmv : Moved Sr σ' σ'' m m' old new) (h1 : new.length ≤ 1) (hpos : ∀ b ∈ new, 0 < b.2)
    (hV : ∀ q, V q → Mine S ps own m0 q) (hVo : ∀ q, V q → ¬ σ''.own q) : CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ'' lines' (swapped own old new) m' := by
  have hr := H.rsp
  have hsp' : rspOf m' = rspOf m0 - BitVec.ofNat 64 F := by
    rw [hsp, h.rsp, BitVec.ofNat_add, ← BitVec.sub_sub]
    exact BitVec.sub_add_cancel _ _
  refine h.rtCall (old := old) (new := new) H (by omega) hSr hp hsp' hdf hl (fun b hb ↦ .inl (hold b hb)) (fun q hq ↦ hq.elim (hV q) fun ⟨b, hb, hq⟩ ↦ .inr (.inr ⟨b, hold b hb, hq⟩))
    (fun q hq hx ↦ hq.elim (fun hq ↦ absurd hx (hVo q hq)) id) (fun _ hq ↦ hq) (fun b hb ↦ ?_) (fun b hb ↦ (mem_swapped.mp hb).symm) ?_
  · rcases hmv with rfl | hmv
    · exact .inl (hold b hb)
    · refine .inr fun q hq ↦ ?_
      have e : q = b.1 + BitVec.ofNat 64 (q - b.1).toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      rw [e]
      exact ((hmv b hb).2.2 _ hq).1
  · refine List.nodup_append.mpr ⟨?_, (own_nodup h).filter _, fun b hb b' hb' e ↦ ?_⟩
    · match new, h1 with
      | [], _ => exact List.nodup_nil
      | [_], _ => exact List.nodup_singleton _
    · subst e
      obtain ⟨h2, h3⟩ := List.mem_filter.mp hb'
      exact (swap_new h hold hmv hpos hb).elim (fun hx ↦ hx h2) fun hx ↦ of_decide_eq_true h3 hx

/-- **The frame after a swap.** -/
theorem swap_frame (hAr : Args σ T pool wp tb cell sc blocks ps m0 n) {L : List (Nat × Nat)} (hV : ∀ o < F + 8 + n, V (slot m0 F o) → ∃ r ∈ L, r.1 ≤ o ∧ o < r.2) :
    FrSame m0 F (F + 8 + n) L m.dmem m'.dmem := frSame_rt H hAr h hSr hp fun o ho hx ↦ hx.elim (hV o ho) fun ⟨b, hb, hq⟩ ↦ by
  have hst := (slot_cases H hAr (F := F) (by omega) ho).1
  exact ((h.own_src (hold b hb) hq).elim hst.1 fun ⟨r, hr, hin⟩ ↦ hst.2.2 ⟨r, List.mem_cons_of_mem _ hr, hin⟩).elim

/-- **A byte of another block after a swap**, outside the header. -/
theorem swap_byte {b : BitVec 64 × Nat} {q : BitVec 64} (hb : b ∈ own) (hn : b ∉ old) (hq : InRange b.1 b.2 q) (hV : ¬ V q) : m'.dmem.get? q = m.dmem.get? q :=
  h.own_keep_rt H (by omega) hSr hp hb hq fun hx ↦ hx.elim hV fun ⟨b', hb', hq'⟩ ↦ hn (own_eq h hb (hold b' hb') hq hq' ▸ hb')

theorem swap_own {bs : List (BitVec 64 × Nat)} (hb : ∀ b ∈ bs, b ∈ own ∧ b ∉ old) (hV : ∀ b ∈ bs, ∀ q, InRange b.1 b.2 q → ¬ V q) : OwnSame bs m.dmem m'.dmem :=
  fun b hm q hq ↦ swap_byte H h hF hSr hp hold (hb b hm).1 (hb b hm).2 hq (hV b hm q hq)

/-- **The `ProverState` after a swap.** -/
theorem swap_ps (hV : ∀ q, InRange ps proverStateBytes q → ¬ V q) : ∀ q, InRange ps proverStateBytes q → m'.dmem.get? q = m.dmem.get? q :=
  ps_rt_same H h hSr hp fun q hq hx ↦ hx.elim (hV q hq) fun ⟨b, hb, hq'⟩ ↦ h.own_ps H (hold b hb) hq' hq

end

/-! ## What the body hands to a callee -/

section
variable (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (h : CallKept rt S σ T pool wp tb cell sc (F + 8) blocks ps m0 σ' lines' own m) (hF : 48 ≤ F) (hSr : Sr + (F + 8) ≤ S)
include H h hF hSr

theorem inRange_ex {a : BitVec 64} {k : Nat} {q : BitVec 64} (hq : InRange a k q) : ∃ i < k, q = a + BitVec.ofNat 64 i :=
  ⟨(q - a).toNat, hq, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]⟩

theorem slot_add (o i : Nat) : slot m0 F o + BitVec.ofNat 64 i = slot m0 F (o + i) := by
  unfold slot
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **Bytes of the frame**, for a callee. -/
theorem slot_lent {o k : Nat} (ho : o + k + 48 ≤ F) : Lent S Sr ps own m0 m [(slot m0 F o, k)] ∧ (∀ q, InRange (slot m0 F o) k q → scratchRet m0 S q) := by
  have h1 := H.rsp
  have hs : ∀ i, i < F → (slot m0 F i).toNat = (rspOf m0).toNat - F + i := fun i hi ↦ by
    unfold slot
    rw [toNat_add_ofNat _ _ (by rw [H.sub (by omega)]; omega), H.sub (by omega)]
  have h2 : (rspOf m).toNat = (rspOf m0).toNat - (F + 8) := by rw [h.rsp, H.sub (by omega)]
  have h3 : (rspOf m - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - (F + 8) - Sr := by
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), h2]
  refine ⟨fun r hr ↦ ?_, fun q hq ↦ ?_⟩
  · rw [List.mem_singleton.mp hr]
    refine ⟨by unfold NoWrap; simp only; rw [hs o (by omega)]; omega, fun q hq ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := inRange_ex H h hF hSr hq
    have hi : i < k := hi
    have e := hs (o + i) (by omega)
    simp only
    rw [slot_add H h hF hSr]
    refine ⟨.inl ⟨H.stk.mpr (by omega), fun hx ↦ by have := (H.pushes (by omega)).mp hx; omega⟩, fun hx ↦ ?_⟩
    unfold scratchRet at hx
    have := (inRange_iff (by rw [h3]; omega)).mp hx
    omega
  · obtain ⟨i, hi, rfl⟩ := inRange_ex H h hF hSr hq
    have e := hs (o + i) (by omega)
    rw [slot_add H h hF hSr]
    exact H.stkR.mpr (by omega)

/-- **Bytes of a held block**, for a callee. -/
theorem block_lent {b : BitVec 64 × Nat} (hb : b ∈ own) {o k : Nat} (hk : o + k ≤ b.2) : Lent S Sr ps own m0 m [(off b.1 o, k)] := fun r hr ↦ by
  rw [List.mem_singleton.mp hr]
  obtain ⟨-, hw, -, -, -, hlt⟩ := own_live h hb
  have e : (off b.1 o).toNat = b.1.toNat + o := toNat_add_ofNat _ _ (by omega)
  refine ⟨by unfold NoWrap; simp only; omega, fun q hq ↦ ?_⟩
  have hq' : InRange b.1 b.2 q := by
    have : (off b.1 o).toNat ≤ q.toNat ∧ q.toNat < (off b.1 o).toNat + k := (inRange_iff (by rw [e]; omega)).mp hq
    exact (inRange_iff hw).mpr (by omega)
  exact ⟨.inr (.inr ⟨b, hb, hq'⟩), fun hx ↦ h.own_stk H hb hq' (stk_ret H (h.callee_ret H (by omega) hSr hx))⟩

end

/-! ## The place of a `Vec`'s header -/

/-- **The `k` bytes at `v`, which a callee writes**: the body's own, apart from the blocks `old` and the `ProverState`, and of the frame at most the offsets `L`. -/
structure Spot (S Sr : Nat) (ps : BitVec 64) (own old : List (BitVec 64 × Nat)) (m0 m : MachineData) (F n : Nat) (L : List (Nat × Nat)) (v : BitVec 64) (k : Nat) : Prop where
  lent : Lent S Sr ps own m0 m [(v, k)]
  old : ∀ b ∈ old, ∀ q, InRange v k q → ¬ InRange b.1 b.2 q
  ps : ∀ q, InRange ps proverStateBytes q → ¬ InRange v k q
  fr : ∀ o < F + 8 + n, InRange v k (slot m0 F o) → ∃ r ∈ L, r.1 ≤ o ∧ o < r.2

/-- **What is the same after a swap**: the saved registers, the frame outside `L`, each byte of another held block outside `V`, the `ProverState`. -/
structure SwapStay (ps : BitVec 64) (m0 : MachineData) (F n : Nat) (L : List (Nat × Nat)) (V : BitVec 64 → Prop) (own old : List (BitVec 64 × Nat)) (m m' : MachineData) : Prop where
  saved : ∀ r, calleeSaved r = true → reg m' r = reg m r
  fr : FrSame m0 F (F + 8 + n) L m.dmem m'.dmem
  own : ∀ b ∈ own, b ∉ old → ∀ q, InRange b.1 b.2 q → ¬ V q → m'.dmem.get? q = m.dmem.get? q
  ps : ∀ q, InRange ps proverStateBytes q → m'.dmem.get? q = m.dmem.get? q

section
variable (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 n) (h : CallKept rt S σ T pool wp tb cell sc (F + 8) blocks ps m0 σ' lines' own m) (hF : 48 ≤ F)
  (hSr : Sr + (F + 8) ≤ S) (hold : ∀ b ∈ old, b ∈ own)
include H hAr h hF hSr hold

/-- **A header in the frame**, at the code offset `o`. -/
theorem spot_slot {o k : Nat} (ho : o + k + 48 ≤ F) : Spot S Sr ps own old m0 m F n [(o, o + k)] (slot m0 F o) k := by
  obtain ⟨h1, h2⟩ := slot_lent H h hF hSr (o := o) (k := k) ho
  refine ⟨h1, fun b hb q hq hq' ↦ h.own_stk H (hold b hb) hq' (h2 q hq), fun q hq hq' ↦ H.stk_blocks (h2 q hq') ⟨_, List.mem_cons_self, hq⟩, fun o' ho' hq ↦ ⟨_, List.mem_singleton_self _, ?_⟩⟩
  have e0 := H.slot_nat hAr.wrap (F := F) (by omega) (o := o) (by omega)
  have e1 := H.slot_nat hAr.wrap (F := F) (by omega) ho'
  have := (inRange_iff (by have := H.rsp; omega)).mp hq
  simp only
  omega

/-- **A header in a held block** that is not one of `old`. -/
theorem spot_block {b : BitVec 64 × Nat} (hb : b ∈ own) (hn : b ∉ old) {o k : Nat} (hk : o + k ≤ b.2) : Spot S Sr ps own old m0 m F n [] (off b.1 o) k := by
  have hw := (own_live h hb).2.1
  have hlt := (own_live h hb).2.2.2.2.2
  have hin : ∀ q, InRange (off b.1 o) k q → InRange b.1 b.2 q := fun q hq ↦ by
    have e : (off b.1 o).toNat = b.1.toNat + o := toNat_add_ofNat _ _ (by omega)
    have : (off b.1 o).toNat ≤ q.toNat ∧ q.toNat < (off b.1 o).toNat + k := (inRange_iff (by rw [e]; omega)).mp hq
    exact (inRange_iff hw).mpr (by omega)
  refine ⟨block_lent H h hF hSr hb hk, fun b' hb' q hq hq' ↦ hn (own_eq h hb (hold b' hb') (hin q hq) hq' ▸ hb'), fun q hq hq' ↦ h.own_ps H hb (hin q hq') hq, fun o' ho' hq ↦ ?_⟩
  have hst := (slot_cases H hAr (F := F) (by omega) ho').1
  exact ((h.own_src hb (hin _ hq)).elim hst.1 fun ⟨r, hr, hin⟩ ↦ hst.2.2 ⟨r, List.mem_cons_of_mem _ hr, hin⟩).elim

/-- **The swap's frame facts**, from the place of the header. -/
theorem swap_stay {L : List (Nat × Nat)} {v : BitVec 64} {k : Nat} (hp : RtPostRel rt Sr σ' σ'' (fun q ↦ InRange v k q ∨ InRegions old q) (InRegions old) m m') (hv : Spot S Sr ps own old m0 m F n L v k) :
    SwapStay ps m0 F n L (InRange v k) own old m m' :=
  ⟨hp.1.1, swap_frame H h hF hSr hp hold hAr hv.fr, fun _ hb hn _ hq hV ↦ swap_byte H h hF hSr hp hold hb hn hq hV, swap_ps H h hF hSr hp hold hv.ps⟩

end

#guard_axioms swap_kept
#guard_axioms swap_frame
#guard_axioms swap_own

end

end ProverAsm.Whir.Open
