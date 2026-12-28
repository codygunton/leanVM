module

public import ProverX64V3Clmul.Hints.Extend.Ctx
public import ProverX64V3Clmul.Field.Inv.Call

/-!
# `GPow::extend`: the entry's facts, and the stack and constants along the run

- `Ctx.*`: the entry's precondition by name, and its stack as numbers.
- `Ctx.stk_not_gg`, `Ctx.lk_not_gg`: no byte of the entry's stack, nor of the lookup, was given to
  the runtime (`Gg`); so neither is the runtime's along the run (`Carry.not_own`).
- `Carry.of_frame_writes`: the function's own writes to its locals keep what the run keeps.
- `Carry.call_keep`: a callee from the frame's base keeps the frame above its return slot.
- `Carry.lookup`: the lookup's 16 bytes as at the entry.
-/

namespace ProverX64V3Clmul.Hints.ExtendProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Calib LeanVM.Parameters


public section

theorem scratchRet_of_scratch {m : MachineData} {S : Nat} {p : BitVec 64} (h : scratch m S p) :
    scratchRet m S p := by
  unfold scratch InRange at h; unfold scratchRet InRange; omega

/-- A byte `o ≥ n` past a range's start is not in its first `n`. -/
theorem not_inRange_off {b : BitVec 64} {n o : Nat} (ho : o < 2 ^ 64) (h : n ≤ o) :
    ¬ InRange b n (b + BitVec.ofNat 64 o) := by
  unfold InRange
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho]
  omega

theorem add_off (b : BitVec 64) (o i : Nat) :
    b + BitVec.ofNat 64 o + BitVec.ofNat 64 i = b + BitVec.ofNat 64 (o + i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The entry's return address, from the frame's base. -/
theorem ret_off (m0 : MachineData) (j : Nat) :
    rspOf m0 + BitVec.ofNat 64 j = stackBelow m0 extendFrame + BitVec.ofNat 64 (112 + j) :=
  (frame_add (m0 := m0) 112 j).symm

theorem lookup_mem : lookupLabel ∈ lookupLabels := by simp [lookupLabels, lookupLabel]

variable [Host] {c : Call}

namespace Ctx

variable (C : Ctx c)
include C

theorem rtpre : RtPre c.rt c.N c.σ0 c.m0 := C.pre.1
theorem df0 : c.m0.df = false := C.pre.2.1
theorem align : (rspOf c.m0).toNat % 16 = 8 := C.pre.2.2.1
theorem consts : HintsConsts c.σ0 c.m0 c.N := C.pre.2.2.2.1
theorem gp0 : GPowAt c.m0.dmem c.a c.h0 c.t0 := C.pre.2.2.2.2.1
theorem inv0 : c.t0.Inv := C.pre.2.2.2.2.2.1
theorem heap : HeapOk c.σ0 c.m0 c.N (c.a, gpowBytes) c.old := C.pre.2.2.2.2.2.2.1
theorem coff : ConstsOff ((c.a, gpowBytes) :: c.old) := C.pre.2.2.2.2.2.2.2
theorem lk (l : Label) (hl : l ∈ lookupLabels) :
    ∀ r ∈ (c.a, gpowBytes) :: c.old, Apart (addrOf l) 16 r.1 r.2 := fun r hr ↦ (C.coff r hr).1 l hl
theorem frob : ∀ r ∈ (c.a, gpowBytes) :: c.old, Apart (addrOf Field.Inv.frobLabel) 6144 r.1 r.2 :=
  fun r hr ↦ (C.coff r hr).2.1

theorem T : c.N ≤ (rspOf c.m0).toNat := C.rtpre.1.1
theorem top : (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 := C.rtpre.1.2.1
theorem N_ge : 192 ≤ c.N := by
  have := C.hSi; have := C.hS; simp only [Call.N, extendFrame, insertFrame] at *; omega

theorem base_toNat : (stackBelow c.m0 extendFrame).toNat = (rspOf c.m0).toNat - 112 :=
  stackBelow_toNat (by have := C.T; have := C.N_ge; simp only [extendFrame]; omega)

theorem stk_toNat : (stackRegion c.m0 c.N).1.toNat = (rspOf c.m0).toNat - c.N := toNat_sub_of_le C.T

/-- A byte of the entry's stack (`scratchRet`), as numbers. -/
theorem stk_iff {q : BitVec 64} :
    scratchRet c.m0 c.N q ↔ (rspOf c.m0).toNat - c.N ≤ q.toNat ∧ q.toNat < (rspOf c.m0).toNat + 8 :=
  scratchRet_iff C.T C.top

theorem disj0 : Disjoint (stackRegion c.m0 c.N :: (c.a, gpowBytes) :: c.old) := C.heap.2.2.1

theorem a_noWrap : NoWrap c.a gpowBytes := C.disj0.1 _ (List.mem_cons_of_mem _ List.mem_cons_self)

theorem stk_noWrap : NoWrap (stackRegion c.m0 c.N).1 (stackRegion c.m0 c.N).2 := C.disj0.1 _ List.mem_cons_self

theorem stk_a : Apart (stackRegion c.m0 c.N).1 (stackRegion c.m0 c.N).2 c.a gpowBytes :=
  List.rel_of_pairwise_cons C.disj0.2 List.mem_cons_self

theorem stk_old {b : Region} (hb : b ∈ c.old) :
    Apart (stackRegion c.m0 c.N).1 (stackRegion c.m0 c.N).2 b.1 b.2 :=
  List.rel_of_pairwise_cons C.disj0.2 (List.mem_cons_of_mem _ hb)

/-- **No byte of the entry's stack was given to the runtime.** -/
theorem stk_not_gg {q : BitVec 64} (hq : scratchRet c.m0 c.N q) : ¬ Gg c q := by
  have hs : InRange (stackRegion c.m0 c.N).1 (stackRegion c.m0 c.N).2 q := hq
  rintro (h | h | h | ⟨b, hb, h⟩)
  · exact not_inRange_of_apart C.stk_noWrap C.a_noWrap C.stk_a hs h
  · exact C.rtpre.2.2.2.1 q hq h
  · obtain ⟨i, hi, rfl⟩ := inRange_elim hq
    exact not_isNone_of_isSome (C.rtpre.1.2.2 i hi) h
  · exact not_inRange_of_apart C.stk_noWrap (C.heap.1 b hb).2.2 (C.stk_old hb) hs h

/-- A lookup's 16 bytes. -/
theorem lookupOf {l : Label} (hl : l ∈ lookupLabels) :
    BytesAt c.m0.dmem (addrOf l) Field.Inv.spillBytes ∧
      (addrOf l).toNat % 16 = 0 ∧ ConstArea c.σ0 c.m0 c.N (addrOf l) 16 :=
  C.consts.1 l hl

/-- `.LCPI498_0`'s 16 bytes. -/
theorem lookup :
    BytesAt c.m0.dmem (addrOf lookupLabel) Field.Inv.spillBytes ∧
      (addrOf lookupLabel).toNat % 16 = 0 ∧ ConstArea c.σ0 c.m0 c.N (addrOf lookupLabel) 16 :=
  C.lookupOf lookup_mem

/-- **No byte of a lookup was given to the runtime**, nor is on the entry's stack. -/
theorem lk_not_gg {l : Label} (hl : l ∈ lookupLabels) {q : BitVec 64}
    (hq : InRange (addrOf l) 16 q) : ¬ Gg c q ∧ ¬ scratchRet c.m0 c.N q := by
  obtain ⟨hb, -, hnw, hst, hown⟩ := C.lookupOf hl
  have hlk := C.lk l hl
  obtain ⟨i, hi, rfl⟩ := inRange_elim hq
  refine ⟨?_, fun hs ↦ not_inRange_of_apart hnw C.stk_noWrap hst hq hs⟩
  rintro (h | h | h | ⟨b, hb, h⟩)
  · exact not_inRange_of_apart hnw C.a_noWrap (hlk _ List.mem_cons_self) hq h
  · exact hown i hi h
  · have := hb i (by simp [Field.Inv.spillBytes]; omega)
    rw [Option.isNone_iff_eq_none.mp h] at this
    cases this
  · exact not_inRange_of_apart hnw (C.heap.1 b hb).2.2 (hlk b (List.mem_cons_of_mem _ hb)) hq h

/-- **No byte of `FROBENIUS` was given to the runtime.** -/
theorem frob_not_gg {q : BitVec 64} (hq : InRange (addrOf Field.Inv.frobLabel) 6144 q) : ¬ Gg c q := by
  obtain ⟨hnw, -, hown⟩ := C.consts.2.2
  have hmap := Field.Inv.frob_mapped C.consts.2.1.1
  obtain ⟨i, hi, rfl⟩ := inRange_elim hq
  rintro (h | h | h | ⟨b, hb, h⟩)
  · exact not_inRange_of_apart hnw C.a_noWrap (C.frob _ List.mem_cons_self) hq h
  · exact hown i hi h
  · exact not_isNone_of_isSome (hmap i hi) h
  · exact not_inRange_of_apart hnw (C.heap.1 b hb).2.2 (C.frob b (List.mem_cons_of_mem _ hb)) hq h

/-- **No byte of `__errno_location`'s GOT slot was given to the runtime.** -/
theorem errno_not_gg {q : BitVec 64} (hq : InRange errnoSlot 8 q) : ¬ Gg c q := by
  obtain ⟨hmap, hnw, -, hown⟩ := C.consts.2.1.2.1
  obtain ⟨i, hi, rfl⟩ := inRange_elim hq
  rintro (h | h | h | ⟨b, hb, h⟩)
  · exact not_inRange_of_apart hnw C.a_noWrap (C.coff _ List.mem_cons_self).2.2 hq h
  · exact hown i hi h
  · exact not_isNone_of_isSome (hmap i hi) h
  · exact not_inRange_of_apart hnw (C.heap.1 b hb).2.2 (C.coff b (List.mem_cons_of_mem _ hb)).2.2 hq h

/-- The frame, 120 bytes from its base, is the run's. -/
theorem frIn {d : DataMem} {ro : Prop} : c.run.Has d ro (stackBelow c.m0 extendFrame) 120 := .of_mine fun i hi ↦
  C.ok.stk_mine (C.stk _ (by
    have := C.T; have := C.N_ge; have := C.top; have hb := C.base_toNat
    rw [C.stk_iff, toNat_add_of_lt (by omega), hb]; omega))

theorem aIn {d : DataMem} {ro : Prop} : c.run.Has d ro c.a gpowBytes := .of_mine fun _ hi ↦ C.self _ (inRange_off0 hi)

theorem lkIn {d : DataMem} {ro : Prop} (hr : ro) : c.run.Has d ro (addrOf lookupLabel) 16 :=
  .of_rd hr fun _ hi ↦ C.rd _ (.inl ⟨_, lookup_mem, inRange_off0 hi⟩) d

/-- A callee's stack, from the frame's base. -/
theorem onStk {d : MachineData} (hr : rspOf d = stackBelow c.m0 extendFrame) : c.run.OnStk c.S d :=
  C.stk.below hr (Nat.le_refl _) C.T C.top

end Ctx

/-- The locals below the pushes are on the entry's stack. -/
theorem hin' (C : Ctx c) {q : BitVec 64} (hq : InRange (stackBelow c.m0 extendFrame) 64 q) :
    InRange (stackRegion c.m0 c.N).1 (stackRegion c.m0 c.N).2 q := by
  have hb := C.base_toNat
  have hT := C.T
  have hN := C.N_ge
  have htop := C.top
  rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hb] at hq
  show scratchRet c.m0 c.N q
  rw [C.stk_iff]
  omega

namespace Carry

variable {σ : RtState} {h : GPowHdr} {t : GPow} {d : MachineData}

/-- A byte the runtime owns along the run was given to it, the runtime's, or unmapped at the
entry. -/
theorem own_gg (cr : Carry c σ h t d) {q : BitVec 64} (ho : σ.own q) : Gg c q := by
  rcases cr.fr.2.2.2.2.1 q ho with h | h | h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact h

theorem stk_not_own (C : Ctx c) (cr : Carry c σ h t d) {q : BitVec 64} (hq : scratchRet c.m0 c.N q) :
    ¬ σ.own q := fun ho ↦ C.stk_not_gg hq (cr.own_gg ho)

theorem stk_mapped (C : Ctx c) (cr : Carry c σ h t d) {q : BitVec 64} (hq : scratchRet c.m0 c.N q) :
    (d.dmem.get? q).isSome := by
  obtain ⟨i, hi, rfl⟩ := inRange_elim hq
  exact cr.fr.kept_at (C.rtpre.1.2.2 i hi) (C.rtpre.2.2.2.1 _ hq) (C.stk_not_gg hq)

/-- **The lookup's 16 bytes stay** as at the entry. -/
theorem lookup (C : Ctx c) (cr : Carry c σ h t d) :
    BytesAt d.dmem (addrOf lookupLabel) Field.Inv.spillBytes := by
  obtain ⟨hb, -, -⟩ := C.lookup
  refine BytesAt.of_agree hb fun i hi ↦ ?_
  have hq : InRange (addrOf lookupLabel) 16 (addrOf lookupLabel + BitVec.ofNat 64 i) :=
    inRange_off0 (by simpa [Field.Inv.spillBytes] using hi)
  obtain ⟨hg, hs⟩ := C.lk_not_gg lookup_mem hq
  refine cr.fr.get_eq (fun h' ↦ hg (.inr (.inl h'))) (fun h' ↦ ?_) hg ?_
  · rcases h' with h' | h'
    · exact hs (scratchRet_of_scratch h')
    · exact hg h'
  · have := hb i hi
    rw [this]; rfl

/-- A byte of the table's blocks was given to the runtime. -/
theorem blk_gg (cr : Carry c σ h t d) {q : BitVec 64} (hq : InRegions (h.blocks t) q) : Gg c q := by
  obtain ⟨b, hb, hq⟩ := hq
  obtain ⟨i, hi, rfl⟩ := inRange_elim hq
  exact .inr (cr.fresh b hb i hi)

/-- **The function's own writes**, to its locals below the pushes (`InRange base 64`) and `W` in the
`GPow` and its blocks: the run keeps what it kept, with the table `t'` there now. -/
theorem write (C : Ctx c) (cr : Carry c σ h t d) {d' : MachineData} {W : BitVec 64 → Prop}
    {t' : GPow} (hk : Kept d.dmem d'.dmem)
    (hso : SameOutside d.dmem d'.dmem (fun q ↦ InRange (stackBelow c.m0 extendFrame) 64 q ∨ W q))
    (hW : ∀ q, W q → InRange c.a gpowBytes q ∨ InRegions (h.blocks t) q)
    (hgp : GPowAt d'.dmem c.a h t') (hinv : t'.Inv) (hbl : h.blocks t' = h.blocks t) :
    Carry c σ h t' d' := by
  have hb := C.base_toNat
  have hT := C.T
  have hN := C.N_ge
  have htop := C.top
  have hin : ∀ q, InRange (stackBelow c.m0 extendFrame) 64 q → scratchRet c.m0 c.N q := fun q hq ↦ by
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hb] at hq
    rw [C.stk_iff]
    omega
  have hsc : ∀ q, InRange (stackBelow c.m0 extendFrame) 64 q → scratch c.m0 c.N q := fun q hq ↦ by
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega), hb] at hq
    rw [scratch_iff hT]
    omega
  have hWg : ∀ q, W q → Gg c q := fun q hq ↦ (hW q hq).elim .inl cr.blk_gg
  have hWown : ∀ q, W q → ¬ σ.own q := fun q hq ho ↦ by
    rcases hW q hq with h1 | ⟨b, hb', h1⟩
    · exact cr.own q ⟨_, List.mem_singleton_self _, h1⟩ ho
    · obtain ⟨i, hi, rfl⟩ := inRange_elim h1
      exact cr.fr.2.2.1.1 b (cr.live b hb').1 i hi ho
  have hWgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ W (gotAddr l + BitVec.ofNat 64 i) := fun l hl i hi hq ↦ by
    rcases hW _ hq with h1 | ⟨b, hb', h1⟩
    · exact C.heap.2.2.2.2 l hl i hi h1
    · exact cr.fr.2.2.2.2.2.1.2.1 b (cr.live b hb').1 l hl i hi h1
  have hout : ∀ q, ¬ InRange (stackBelow c.m0 extendFrame) 64 q → ¬ Gg c q →
      d'.dmem.get? q = d.dmem.get? q := fun q hq hg ↦ hso q fun h' ↦ h'.elim hq fun h' ↦ hg (hWg q h')
  have hfr := (KeccakGkr.Frame.ext cr.fr hk hso (fun q hq ↦ hq.elim
      (fun hq ↦ cr.stk_not_own C (hin q hq)) (hWown q))
    (fun l hl i hi hq ↦ hq.elim (fun hq ↦ C.rtpre.2.2.2.2.2 l hl i hi (hin _ hq))
      (hWgot l hl i hi))).mono
    (fun q hq ↦ hq.elim id fun hq ↦ hq.elim (fun hq ↦ .inl (hsc q hq)) fun hq ↦ .inr (hWg q hq))
    fun _ h ↦ h
  -- The frame's words above the locals are none of the writes.
  have hstk : ∀ q, scratchRet c.m0 c.N q → (stackBelow c.m0 extendFrame).toNat + 64 ≤ q.toNat →
      d'.dmem.get? q = d.dmem.get? q := fun q hq hq' ↦
    hout q (by rw [ProverX64V3Clmul.Runtime.inRange_iff (by omega)]; omega) (C.stk_not_gg hq)
  have hmapW : ∀ q, W q → (d.dmem.get? q).isSome := fun q hq ↦ by
    rcases hW q hq with h1 | ⟨b, hb', h1⟩
    · obtain ⟨i, hi, rfl⟩ := inRange_elim h1
      exact cr.map i hi
    · exact (cr.live b hb').2.1.isSome_of_inRange h1
  refine
    { hole := cr.hole.trans (HoleKept.of_sameOutside hso fun q hq ↦
        hq.elim (fun hq ↦ cr.stk_mapped C (hin q hq)) (hmapW q))
      fr := hfr
      saves := fun x hx ↦ (cr.saves x hx).of_agree fun i hi ↦ by
        rw [add_off]
        simp only [saved, List.mem_cons, List.not_mem_nil, or_false] at hx
        have hx' : 64 ≤ x.1 ∧ x.1 + 8 ≤ 112 := by
          rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
        refine hstk _ ?_ ?_
        · rw [C.stk_iff, toNat_add_of_lt (by omega)]; omega
        · rw [toNat_add_of_lt (by omega)]; omega
      ret := fun j hj ↦ by
        rw [hstk _ (by rw [C.stk_iff, toNat_add_of_lt (by omega)]; omega)
          (by rw [toNat_add_of_lt (by omega)]; omega)]
        exact cr.ret j hj
      gp := hgp
      inv := hinv
      live := fun b hb ↦ by
        rw [hbl] at hb
        exact ⟨(cr.live b hb).1, fun i hi ↦ hk _ ((cr.live b hb).2.1 i hi), (cr.live b hb).2.2⟩
      disj := hbl ▸ cr.disj
      own := cr.own
      map := cr.map.of_kept hk
      swap := hbl ▸ cr.swap
      fresh := hbl ▸ cr.fresh }

/-- **The function's own writes to its locals**, below the pushes: the run keeps what it kept. -/
theorem of_frame_writes (C : Ctx c) (cr : Carry c σ h t d) {d' : MachineData}
    (hk : Kept d.dmem d'.dmem)
    (hso : SameOutside d.dmem d'.dmem (InRange (stackBelow c.m0 extendFrame) 64)) :
    Carry c σ h t d' :=
  cr.write C (W := fun _ ↦ False) hk (fun q hq ↦ hso q fun h' ↦ hq (.inl h')) (fun _ h ↦ h.elim)
    (GPowAt.of_agree cr.gp fun q hq ↦ hso q fun hl ↦ by
      rcases hq with hq | ⟨b, hb', hq⟩
      · exact not_inRange_of_apart C.stk_noWrap C.a_noWrap C.stk_a
          (hin' C hl) hq
      · exact not_inRange_of_apart C.stk_noWrap
          (cr.disj.1 b (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hb')))
          (List.rel_of_pairwise_cons cr.disj.2 (List.mem_cons_of_mem _ hb')) (hin' C hl) hq)
    cr.inv rfl

end Carry

end

end ProverX64V3Clmul.Hints.ExtendProof
