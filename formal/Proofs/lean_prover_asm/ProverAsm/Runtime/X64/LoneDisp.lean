module

public import ProverAsm.Runtime.X64.LoneClaim
import ProverAsm.Heavy

/-!
# The dispatch of one worker for a claim that runs alone

`LocalJob` speaks of a dispatch (`Disp`), with the pool's bytes and `drain`'s stack. A caller that runs a job's
trampoline itself has neither. `loneDisp` is a dispatch of one worker whose pool and `drain`'s stack are bytes of the
caller's stack below the claim's: 760 bytes more than the claim's `S`. No code runs there. The job's vtable, which no
instruction of the claim reads, is placed there too.

- `LoneRoom`: what the caller has at the trampoline's entry. `LoneRoom.entryOk`: `LocalJob.EntryOk`.
- `LoneRoom.free`, `LoneRoom.unfixed`: a byte that is none of the dispatch's.
-/

namespace ProverAsm.Runtime

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

set_option Elab.async false

@[expose] public section

/-- The place of the pool in the caller's stack, `e` the trampoline's entry. -/
def lonePool (S : Nat) (e : MachineData) : BitVec 64 := rspOf e - BitVec.ofNat 64 (S + 760)

/-- **The dispatch of one worker** for the claim entered at `e`, with `S` bytes of stack. -/
def loneDisp [Kraken.Labels] (rt : Runtime) (S : Nat) (tbs : Nat → BitVec 64) (off : Nat) (job : Job)
    (cell : BitVec 64) (σ : RtState) (lines : Nat → BitVec 64 × Nat) (e : MachineData)
    (stop : MachineState → Prop := AtStop) : Disp where
  rt := rt
  S := S
  T := 1
  tbs := tbs
  off := off
  job := { job with vtable := lonePool S e - BitVec.ofNat 64 vtableCall }
  cell := cell
  σ := σ
  lines := lines
  first := 0
  m := { e with regs := (e.regs.set64 .rdi (lonePool S e)).set64 .rsp (rspOf e + 8#64) }
  stk := fun _ => rspOf e
  mem := e.dmem
  idAt := fun _ => cell
  idsOk := False
  slot := fun _ => False
  priv := fun _ => False
  stop := stop

/-- The bytes of the caller's stack that the dispatch takes: the pool, the stacks, the claim's return address and the
word above it. -/
def LoneStk (S : Nat) (e : MachineData) (q : BitVec 64) : Prop :=
  (rspOf e).toNat - (S + 760) ≤ q.toNat ∧ q.toNat < (rspOf e).toNat + 16

/-- **What the caller has at the trampoline's entry** `e`: the runtime, this thread's scratch, the stack, and the
words
that every dispatch reads. -/
structure LoneRoom [Kraken.Labels] (rt : Runtime) (S : Nat) (tbs : Nat → BitVec 64) (off : Nat) (cell : BitVec 64)
    (σ : RtState) (lines : Nat → BitVec 64 × Nat) (e : MachineData) : Prop where
  rt : RtAt rt σ e.dmem
  tls : TlsScratch σ 1 tbs off lines e.dmem
  got : CellsGot 1 tbs off
  low : S + 760 ≤ (rspOf e).toNat
  high : (rspOf e).toNat + 16 ≤ 2 ^ 64
  stk : ∀ q, LoneStk S e q → OffRt σ 1 tbs off lines q ∧ (e.dmem.get? q).isSome
  fixed : ∀ q, DispatchStatics cell q ∨ InRange (addrOf globalPanicCountLabel) 8 q →
    ¬ LoneStk S e q ∧ OffRt σ 1 tbs off lines q ∧ (e.dmem.get? q).isSome

end

public section

theorem lone_sub {a : BitVec 64} {n : Nat} (h : n ≤ a.toNat) : (a - BitVec.ofNat 64 n).toNat = a.toNat - n := by
  have := a.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show n < 2 ^ 64 by omega)]
  omega

/-- A symmetric relation that holds of a list's pairs holds of each two of its elements. -/
theorem pairwise_symm {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) :
    ∀ {L : List α}, L.Pairwise R → ∀ a ∈ L, ∀ b ∈ L, a ≠ b → R a b
  | [], _, _, ha, _, _, _ => absurd ha List.not_mem_nil
  | x :: L, h, a, ha, b, hb, hne => by
    obtain ⟨h1, h2⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with e | ha'
    · rcases List.mem_cons.mp hb with e' | hb'
      · exact absurd (e.trans e'.symm) hne
      · rw [e]
        exact h1 _ hb'
    · rcases List.mem_cons.mp hb with e' | hb'
      · rw [e']
        exact hs _ _ (h1 _ ha')
      · exact pairwise_symm hs h2 a ha' b hb' hne

theorem lone_one {a q : BitVec 64} (h : InRange q 1 a) : a = q := by
  unfold InRange at h
  bv_omega

section
variable [Kraken.Labels] {stop : MachineState → Prop} {rt : Runtime} {S : Nat} {tbs : Nat → BitVec 64} {off : Nat}
    {job : Job} {cell : BitVec 64}
  {σ : RtState} {lines : Nat → BitVec 64 × Nat} {e : MachineData} {q : BitVec 64}

theorem lone_rdi : reg (loneDisp rt S tbs off job cell σ lines e stop).m .rdi = lonePool S e := by
  show ((e.regs.set64 .rdi (lonePool S e)).set64 .rsp (rspOf e + 8#64)).get64 .rdi = _
  rw [get64_set64_ne _ _ (by decide), get64_set64_self]

theorem lone_rsp : rspOf (loneDisp rt S tbs off job cell σ lines e stop).m = rspOf e + 8#64 := by
  show ((e.regs.set64 .rdi (lonePool S e)).set64 .rsp (rspOf e + 8#64)).get64 .rsp = _
  rw [get64_set64_self]

namespace LoneRoom
variable (h : LoneRoom rt S tbs off cell σ lines e)
include h

theorem pool_toNat : (lonePool S e).toNat = (rspOf e).toNat - (S + 760) := lone_sub h.low

/-- The stacks, as numbers. -/
theorem stacks (hq : (loneDisp rt S tbs off job cell σ lines e stop).Stacks q) :
    (rspOf e).toNat - (S + 120) ≤ q.toNat ∧ q.toNat < (rspOf e).toNat + 8 := by
  have h1 := h.low
  have h2 := h.high
  rcases hq with ⟨w, -, hq⟩ | hq
  · have hq : InRange (rspOf e - BitVec.ofNat 64 S) (S + 8) q := hq
    have e1 := lone_sub (a := rspOf e) (n := S) (by omega)
    rw [NativeRustcX64.Sym.inRange_iff (by rw [e1]; omega), e1] at hq
    omega
  · have hq : InRange (rspOf (loneDisp rt S tbs off job cell σ lines e stop).m - BitVec.ofNat 64 (S + 128)) (S + 128)
      q := hq
    have e0 : (rspOf e + 8#64).toNat = (rspOf e).toNat + 8 := by
      rw [BitVec.toNat_add]
      show ((rspOf e).toNat + 8) % 2 ^ 64 = _
      omega
    rw [lone_rsp] at hq
    have e1 := lone_sub (a := rspOf e + 8#64) (n := S + 128) (by omega)
    rw [NativeRustcX64.Sym.inRange_iff (by rw [e1]; omega), e1] at hq
    omega

/-- The pool, as numbers. -/
theorem pool_iff : InRange (lonePool S e) poolBytes q ↔
    (rspOf e).toNat - (S + 760) ≤ q.toNat ∧ q.toNat < (rspOf e).toNat - (S + 120) := by
  have h1 := h.low
  have h2 := h.high
  have h3 : poolBytes = 640 := rfl
  rw [NativeRustcX64.Sym.inRange_iff (by rw [h.pool_toNat]; omega), h.pool_toNat]
  omega

omit h in
/-- The counter is in the pool. -/
theorem ctr (hq : (loneDisp rt S tbs off job cell σ lines e stop).Ctr q) : InRange (lonePool S e) poolBytes q := by
  rcases hq with hq | ⟨i, h0, hi, -⟩
  · have hq : InRange (reg (loneDisp rt S tbs off job cell σ lines e stop).m .rdi + BitVec.ofNat 64 poolCounter) 8 q :=
      hq
    rw [lone_rdi] at hq
    unfold InRange poolCounter at hq
    unfold InRange poolBytes
    bv_omega
  · have hi : i < 1 := hi
    omega

/-- The bytes that a claim has for itself. -/
theorem local_cases (hq : (loneDisp rt S tbs off job cell σ lines e stop).Local q) :
    (rspOf e).toNat - (S + 760) ≤ q.toNat ∧ q.toNat < (rspOf e).toNat + 8 ∨ InRange cell 8 q := by
  have h1 := h.low
  rcases hq with hq | hq | hq
  · have := h.stacks hq
    omega
  · rcases hq with hq | ⟨hq, -⟩
    · exact .inr hq
    · exact hq.elim
  · have := h.pool_iff.mp (ctr hq)
    omega

omit h in
/-- The bytes that no claim may touch. -/
theorem barred_cases (hq : (loneDisp rt S tbs off job cell σ lines e stop).Barred q) :
    InRange (lonePool S e) poolBytes q ∨ InRange (gotAddr "__tls_get_addr") 8 q := by
  rcases hq with (hq | hq | ⟨i, hi, h0, -⟩ | hq | ⟨hT, -⟩) | hq
  · have hq : InRange (reg (loneDisp rt S tbs off job cell σ lines e stop).m .rdi) poolBytes q := hq
    rw [lone_rdi] at hq
    exact .inl hq
  · have hT : 2 ≤ 1 := hq.1
    omega
  · have hi : i < 1 := hi
    omega
  · exact .inr hq
  · have hT : 2 ≤ 1 := hT
    omega
  · exact hq.elim

/-- The bytes that no claim may write. -/
theorem fixed_cases (hq : (loneDisp rt S tbs off job cell σ lines e stop).Fixed q) :
    (DispatchStatics cell q ∨ InRange (addrOf globalPanicCountLabel) 8 q) ∨ InRange (lonePool S e) poolBytes q ∨
      ((rspOf e).toNat + 8 ≤ q.toNat ∧ q.toNat < (rspOf e).toNat + 16) ∨ ¬ GotApart q 1 := by
  have h2 := h.high
  rcases hq with hq | hq | hq | ⟨w, -, hq⟩ | hq | hq | ⟨hT, -⟩ | hq
  · exact .inl (.inl hq)
  · have hq : InRange (lonePool S e - BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 vtableCall) 8 q := hq
    rw [BitVec.sub_add_cancel] at hq
    exact .inr (.inl (Nat.lt_of_lt_of_le hq (by decide)))
  · exact .inl (.inr hq)
  · exact .inl (.inl (.inr (.inr hq)))
  · have hq : InRange (rspOf (loneDisp rt S tbs off job cell σ lines e stop).m) 8 q := hq
    have e0 : (rspOf e + 8#64).toNat = (rspOf e).toNat + 8 := by
      rw [BitVec.toNat_add]
      show ((rspOf e).toNat + 8) % 2 ^ 64 = _
      omega
    rw [lone_rsp, NativeRustcX64.Sym.inRange_iff (by rw [e0]; omega), e0] at hq
    exact .inr (.inr (.inl (by omega)))
  · exact .inr (.inr (.inr hq))
  · have hT : 2 ≤ 1 := hT
    omega
  · exact hq.elim

omit h in
/-- A byte off the runtime's state is none that the runtime may change. -/
theorem off_mem (ho : OffRt σ 1 tbs off lines q) (hm : (e.dmem.get? q).isSome) :
    ¬ RtMem σ 1 lines e.dmem q ∧ ∀ w < 1, ¬ InRange (scratchCell (tbs w) off) scratchCellBytes q := by
  refine ⟨?_, fun w hw hx => ho.2.2 w hw (.inl hx)⟩
  rintro (hx | hx | ⟨w, hw, hx⟩)
  · exact ho.1 hx
  · rw [← Option.not_isSome, hm] at hx
    cases hx
  · exact ho.2.2 w hw (.inr hx)

/-- A byte of a GOT slot is none that the runtime may change, and in no scratch. -/
theorem got_mem (hq : ¬ GotApart q 1) :
    ¬ RtMem σ 1 lines e.dmem q ∧ ∀ w < 1, ¬ InRange (scratchCell (tbs w) off) scratchCellBytes q := by
  obtain ⟨l, hl, i, hi, hx⟩ : ∃ l ∈ runtimeSyms, ∃ i < 8, InRange q 1 (gotAddr l + BitVec.ofNat 64 i) :=
    Classical.byContradiction fun hn => hq fun l hl i hi hx => hn ⟨l, hl, i, hi, hx⟩
  obtain rfl := lone_one hx
  obtain ⟨-, -, g1, g2, -⟩ := h.rt
  obtain ⟨w1, -, w3⟩ := g1 l hl
  refine ⟨?_, fun w hw hx => (h.got w hw).1 l hl i hi hx⟩
  rintro (hx | hx | ⟨w, hw, hx⟩)
  · exact w3 i hi hx
  · rw [← Option.not_isSome, w1.1 i hi] at hx
    cases hx
  · exact g2 _ ((h.tls w hw).2.1 (line_pos hx)) l hl i hi hx

omit h in
/-- A byte of the slot of `__tls_get_addr` is one of a GOT slot. -/
theorem slot_got (hq : InRange (gotAddr "__tls_get_addr") 8 q) : ¬ GotApart q 1 := fun hx => by
  refine hx "__tls_get_addr" (by simp [runtimeSyms]) (q - gotAddr "__tls_get_addr").toNat hq ?_
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  unfold InRange
  simp

/-- **A byte of a GOT slot that the job reads**, not the slot of `__tls_get_addr`: none of the dispatch's own. -/
theorem got_free {l : Label} (hl : l ∈ runtimeSyms) (hne : l ≠ "__tls_get_addr") (hq : InRange (gotAddr l) 8 q) :
    ¬ (loneDisp rt S tbs off job cell σ lines e stop).Local q ∧ (e.dmem.get? q).isSome ∧ ¬ RtMem σ 1 lines e.dmem q ∧
      ¬ (loneDisp rt S tbs off job cell σ lines e stop).Barred q ∧
        ∀ w < 1, ¬ InRange (scratchCell (tbs w) off) scratchCellBytes q := by
  obtain ⟨-, -, g1, -, g3⟩ := h.rt
  obtain ⟨w1, w2, -⟩ := g1 l hl
  have hself : q = gotAddr l + BitVec.ofNat 64 (q - gotAddr l).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
  have hng : ¬ GotApart q 1 := fun hx => hx l hl (q - gotAddr l).toNat hq (by
    rw [← hself]
    unfold InRange
    simp)
  have hap : Apart (gotAddr l) 8 (gotAddr "__tls_get_addr") 8 :=
    pairwise_symm (R := fun l l' => Apart (gotAddr l) 8 (gotAddr l') 8) (fun _ _ h => Or.symm h) g3 _ hl _
      (by simp [runtimeSyms]) hne
  have h3 := apart_off hap w2 (g1 "__tls_get_addr" (by simp [runtimeSyms])).2.1 hq
  obtain ⟨m1, m2⟩ := h.got_mem hng
  have hs : ¬ LoneStk S e q := fun hx => hng (h.stk q hx).1.2.1
  refine ⟨fun hx => ?_, by rw [hself]; exact w1.1 _ hq, m1, fun hx => ?_, m2⟩
  · rcases h.local_cases hx with hx | hx
    · exact hs (show _ ∧ _ by omega)
    · exact hng (h.fixed q (.inl (.inr (.inr hx)))).2.1.2.1
  · rcases barred_cases hx with hx | hx
    · have hp := h.pool_iff.mp hx
      exact hs (show _ ∧ _ by omega)
    · exact h3 hx

/-- **The dispatch's entry.** -/
theorem entryOk : LocalJob.EntryOk (loneDisp rt S tbs off job cell σ lines e stop) := by
  have h1 := h.low
  have cellIn : ∀ {q : BitVec 64}, InRange cell 8 q → ¬ LoneStk S e q ∧ OffRt σ 1 tbs off lines q ∧
      (e.dmem.get? q).isSome := fun {q} hq => h.fixed q (.inl (.inr (.inr hq)))
  have id : ∀ {q : BitVec 64}, (loneDisp rt S tbs off job cell σ lines e stop).Id q → InRange cell 8 q := fun hq =>
    hq.elim (fun hq => hq) fun hq => hq.1.elim
  have low : ∀ {q : BitVec 64}, (rspOf e).toNat - (S + 760) ≤ q.toNat ∧ q.toNat < (rspOf e).toNat + 16 →
      OffRt σ 1 tbs off lines q ∧ (e.dmem.get? q).isSome := fun {q} hq => h.stk q hq
  refine ⟨h.rt, h.tls, fun q hq => ?_, fun q hq hs => ?_, fun q hq => ?_, fun q hq => ?_⟩
  · rcases h.local_cases hq with hq | hq
    · exact low (by omega)
    · exact (cellIn hq).2
  · have hs := h.stacks hs
    exact (cellIn (id hq)).1 (show _ ∧ _ by omega)
  · rcases barred_cases hq with hq | hq
    · have hq := h.pool_iff.mp hq
      obtain ⟨o1, o2⟩ := low (q := q) (by omega)
      refine ⟨fun hs => ?_, fun hx => (cellIn (id hx)).1 (show _ ∧ _ by omega), off_mem o1 o2⟩
      have hs := h.stacks hs
      omega
    · have hg := slot_got hq
      refine ⟨fun hs => ?_, fun hx => hg (cellIn (id hx)).2.1.2.1, h.got_mem hg⟩
      have hs := h.stacks hs
      exact hg (low (q := q) (by omega)).1.2.1
  · rcases h.fixed_cases hq with hq | hq | hq | hq
    · obtain ⟨o0, o1, o2⟩ := h.fixed q hq
      refine ⟨fun hs => ?_, off_mem o1 o2⟩
      have hs := h.stacks hs
      exact o0 (show _ ∧ _ by omega)
    · have hq := h.pool_iff.mp hq
      obtain ⟨o1, o2⟩ := low (q := q) (by omega)
      refine ⟨fun hs => ?_, off_mem o1 o2⟩
      have hs := h.stacks hs
      omega
    · obtain ⟨o1, o2⟩ := low (q := q) (by omega)
      refine ⟨fun hs => ?_, off_mem o1 o2⟩
      have hs := h.stacks hs
      omega
    · refine ⟨fun hs => ?_, h.got_mem hq⟩
      have hs := h.stacks hs
      exact hq (low (q := q) (by omega)).1.2.1

/-- **A byte off the claim's stack and this thread's number** is none of the dispatch's own. -/
theorem free (h1 : ¬ LoneStk S e q ∨ (rspOf e).toNat + 8 ≤ q.toNat) (h2 : ¬ InRange cell 8 q)
    (h3 : ¬ InRange (gotAddr "__tls_get_addr") 8 q) : ¬ (loneDisp rt S tbs off job cell σ lines e stop).Local q ∧
      ¬ (loneDisp rt S tbs off job cell σ lines e stop).Barred q := by
  have hl := h.low
  have key : ¬ ((rspOf e).toNat - (S + 760) ≤ q.toNat ∧ q.toNat < (rspOf e).toNat + 8) := fun hx => by
    rcases h1 with h1 | h1
    · exact h1 (show _ ∧ _ by omega)
    · omega
  refine ⟨fun hx => (h.local_cases hx).elim key h2, fun hx => (barred_cases hx).elim (fun hx => ?_) h3⟩
  have := h.pool_iff.mp hx
  exact key (by omega)

/-- **A byte off the claim's stack, the words of a dispatch and the GOT slots** may be written. -/
theorem unfixed (h1 : ¬ LoneStk S e q)
    (h2 : ¬ (DispatchStatics cell q ∨ InRange (addrOf globalPanicCountLabel) 8 q)) (h3 : GotApart q 1) :
    ¬ (loneDisp rt S tbs off job cell σ lines e stop).Fixed q := fun hx => by
  have hl := h.low
  rcases h.fixed_cases hx with hx | hx | hx | hx
  · exact h2 hx
  · have := h.pool_iff.mp hx
    exact h1 (show _ ∧ _ by omega)
  · exact h1 (show _ ∧ _ by omega)
  · exact hx h3

end LoneRoom

end

end

#guard_axioms LoneRoom.entryOk

end ProverAsm.Runtime
