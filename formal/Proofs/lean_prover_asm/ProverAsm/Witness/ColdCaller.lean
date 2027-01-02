module

public import ProverAsm.Witness.ColdFill
public import ProverAsm.Witness.CallerCall
public import ProverAsm.Contract.Prove.ProveToOod
public import ProverX64V3Clmul.Runtime.Witness.Joint.Grants
import ProverAsm.Witness.LaterCall
import ProverAsm.Contract.Prove.PublishCaller
import ProverAsm.Heavy

/-!
# A caller's memory in a process with no pool (x86-64)

The process of `ColdFill.lean`: `TOPOLOGY` says two threads, `POOL` is not set up, `TABLES` is built and its two buffers are live; no worker exists. Here the caller of `cpu::prove` has made its program too.

- `σK`, `dK`: the model's allocator has handed out one block of the caller and the program's six blocks; the memory has the program in them and at `progAt`;
- **`After σ d`**: what each later state has in common with that process: the runtime took nothing but its own memory, and the memory is the same but for the runtime's own, the caller's objects and the stack. `after_call`: it
  holds at `σK`, `dK`.
- From `After`: the runtime's precondition (`After.rt`), the image (`After.image`), the pool not set up (`After.pool`), and the memory that the calls of the prover share, in its state before the first use of the pool
  (`After.shared`).

It is a state that is built, and no run is shown to reach it.
-/

namespace ProverAsm.Witness.ColdCaller

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.EntryProve
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverAsm.Witness.ColdFill ProverAsm.Witness.CallerProgram
open ProverAsm.Model.End (HeapBlock)
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Build.X64
open ProverX64V3Clmul.Runtime.Witness.Joint

@[expose] public section

section
variable [Kraken.Labels] {G C : Label → Nat} {bp : Nat}

/-- **The byte at `p`**, the bump value `bp`: the bump word, the size of the caller's block, the program's blocks, the caller's objects, and else that of `ColdFill`. -/
noncomputable def byteK (ws : List Nat) (bp : Nat) (G C : Label → Nat) (p : BitVec 64) : UInt8 :=
  if 0x10000000 ≤ p.toNat ∧ p.toNat < 0x10000008 then UInt8.ofNat (bp / 256 ^ (p.toNat - 0x10000000))
  else if 0x10100038 ≤ p.toNat ∧ p.toNat < 0x10100040 then UInt8.ofNat (0x710 / 256 ^ (p.toNat - 0x10100038))
  else if newHeap ≤ p.toNat ∧ p.toNat < newHeap + 368 then heapBytes.getD (p.toNat - newHeap) 0
  else if progAt ≤ p.toNat ∧ p.toNat < progAt + 0x270 then (progBytes ws).getD (p.toNat - progAt) 0
  else ((dC G C).get? p).getD 0

/-- The data memory: every byte below `0x40001000`. -/
noncomputable def dK (ws : List Nat) (bp : Nat) (G C : Label → Nat) : DataMem := writeBytes ∅ 0#64 (fun i ↦ byteK ws bp G C (BitVec.ofNat 64 i)) 0x40001000

/-- **The runtime's state**: it has handed out a block of the caller and the program's six blocks. -/
noncomputable def σK : RtState :=
  grant (grant (grant (grant (grant (grant (grant σC (BitVec.ofNat 64 (0x10100030 + 16)) 0x710) (BitVec.ofNat 64 (0x10100750 + 16)) 48) (BitVec.ofNat 64 (0x10100790 + 16)) 1) (BitVec.ofNat 64 (0x101007B0 + 16)) 32)
    (BitVec.ofNat 64 (0x101007E0 + 16)) 4) (BitVec.ofNat 64 (0x10100800 + 16)) 128) (BitVec.ofNat 64 (0x10100890 + 16)) 24

/-- The caller's objects and the stack. -/
def Args (q : BitVec 64) : Prop := (0x28000000 ≤ q.toNat ∧ q.toNat < 0x28001000) ∨ (0x3F000008 ≤ q.toNat ∧ q.toNat < 0x40000010)

/-- **What a later state of the process has in common with `σC`, `dC`.** -/
structure After (G C : Label → Nat) (σ : RtState) (d : DataMem) : Prop where
  inv : ∃ h, HeapInv σ d h
  apart : LiveApart σ d
  got : GotSlots σ d
  own : ∀ q, σ.own q → σC.own q
  live : ∀ b ∈ σ.live, b ∈ σC.live ∨ ∀ q, InRange b.1 b.2 q → σC.own q
  old : ∀ b ∈ σC.live, b ∈ σ.live
  threads : SameThreads σC σ
  same : ∀ q, ¬ σC.own q → ¬ Args q → d.get? q = (dC G C).get? q
  below : ∀ q, (d.get? q).isSome ↔ q.toNat < 0x40001000

/-- The ready state's memory: the dispatcher's thread-locals and `TABLES`' buffers. -/
def memC (C : Label → Nat) (p : BitVec 64) : Prop :=
  OwnThread tbP (tbP + addrOf workerIdDtpoffLabel) (C scratchDtpoffLabel) p ∨ InRegions [(BitVec.ofNat 64 0x10000020, 0x80000), (BitVec.ofNat 64 0x10080030, 0x80000)] p

/-- **The shared memory.** -/
def sharedK (C : Label → Nat) : BitVec 64 → Prop := sharedMem tbP (memC C) none

/-- The process of `ColdFill`, with the arguments of a call of `cpu::prove`. -/
noncomputable def mS (G C : Label → Nat) : MachineData := { regs := { rsp := 0x40000008, rsi := UInt64.ofNat progAt }, dmem := dC G C }

/-- The scratches: the dispatcher's, empty. -/
noncomputable def scK (C : Label → Nat) : Scratches := ⟨fun _ ↦ tbP, C scratchDtpoffLabel, fun _ ↦ scratchEmpty⟩

end

end

public section

section
variable [Kraken.Labels] {ws : List Nat} {G C : Label → Nat} {bp : Nat}

theorem dK_get (p : BitVec 64) : (dK ws bp G C).get? p = if p.toNat < 0x40001000 then some (byteK ws bp G C p) else none := by
  rw [dK, get?_writeBytes _ _ _ _ _ (by decide), BitVec.sub_zero, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_empty, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem dK_some {p : BitVec 64} (h : p.toNat < 0x40001000) : ((dK ws bp G C).get? p).isSome := by
  rw [dK_get, ite_eq_left h]
  rfl

theorem dC_some {p : BitVec 64} : ((dC G C).get? p).isSome ↔ p.toNat < 0x40001000 := by
  rw [show (dC G C).get? p = _ from dX_get p]
  split <;> simp [*]

theorem dK_old {p : BitVec 64} (h0 : ¬ (0x10000000 ≤ p.toNat ∧ p.toNat < 0x10000008)) (h1 : ¬ (0x10100038 ≤ p.toNat ∧ p.toNat < 0x10100040)) (h2 : ¬ (newHeap ≤ p.toNat ∧ p.toNat < newHeap + 368))
    (h3 : ¬ (progAt ≤ p.toNat ∧ p.toNat < progAt + 0x270)) : (dK ws bp G C).get? p = (dC G C).get? p := by
  rw [dK_get]
  by_cases h : p.toNat < 0x40001000
  · have hs := (dC_some (G := G) (C := C)).2 h
    rw [ite_eq_left h]
    unfold byteK
    rw [ite_eq_right h0, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
    cases hv : (dC G C).get? p with
    | none => rw [hv] at hs; cases hs
    | some _ => rfl
  · rw [ite_eq_right h, show (dC G C).get? p = _ from dX_get p, ite_eq_right h]

theorem dK_bump {w : Nat} {p : BitVec 64} (h : ¬ (0x10000000 ≤ p.toNat ∧ p.toNat < 0x10000008)) : (dK ws bp G C).get? p = (dK ws w G C).get? p := by
  rw [dK_get, dK_get]
  unfold byteK
  rw [ite_eq_right h, ite_eq_right h]

/-- **The program's bytes are there.** -/
theorem has_program : HasProgram ws (dK ws bp G C) where
  heap i hi := by
    have e : (BitVec.ofNat 64 newHeap + BitVec.ofNat 64 i).toNat = newHeap + i := nat_add (by unfold newHeap; omega)
    rw [dK_get, e, ite_eq_left (by unfold newHeap; omega)]
    unfold byteK
    rw [e, ite_eq_right (by unfold newHeap; omega), ite_eq_right (by unfold newHeap; omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
  prog i hi := by
    have e : (BitVec.ofNat 64 progAt + BitVec.ofNat 64 i).toNat = progAt + i := nat_add (by unfold progAt; omega)
    rw [dK_get, e, ite_eq_left (by unfold progAt; omega)]
    unfold byteK
    rw [e, ite_eq_right (by unfold progAt; omega), ite_eq_right (by unfold progAt; omega), ite_eq_right (by unfold progAt newHeap; omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem bumpK (hv : bp < 2 ^ 64) : ProverAsm.Runtime.WordAt (dK ws bp G C) bumpW 8 bp :=
  wordAt_of_digits (Nat.lt_of_lt_of_le hv (by decide)) fun i hi ↦ by
    have e : (bumpW + BitVec.ofNat 64 i).toNat = 0x10000000 + i := nat_add (A := 0x10000000) (by omega)
    rw [dK_get, e, ite_eq_left (by omega)]
    unfold byteK
    rw [e, ite_eq_left (by omega), Nat.add_sub_cancel_left]

/-! ## The heap -/

/-- The runtime's facts at the bump value `bp`. -/
def HeapK (ws : List Nat) (G C : Label → Nat) (σ : RtState) (bp : Nat) : Prop := HeapInv σ (dK ws bp G C) bp ∧ LiveApart σ (dK ws bp G C) ∧ GotSlots σ (dK ws bp G C)

theorem slot_low (hF : HostFacts G C) {l : Label} (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) : (gotAddr l + BitVec.ofNat 64 i).toNat < 0x1000000 := by
  obtain ⟨e, h1, h2⟩ := hF.slot l (List.mem_append_right _ hl)
  rw [e, nat_add (by omega)]
  omega

theorem heap0K (hF : HostFacts G C) : HeapK ws G C σC 0x10100030 := by
  obtain ⟨-, ⟨l1, l2, l3⟩, hg⟩ := rtC (B := 0) hF
  refine ⟨LaterCall.heapInv_above (heap_inv (T := topoAt) (Q := gptAt) (G := G) (C := C)) (bumpK (by decide)) (fun p h1 h2 ↦ dK_old (by omega) (by omega) (by unfold newHeap; omega) (by unfold progAt; omega)) fun p _ h2 ↦ dK_some (by
      have h3 : heapEnd = 0x20000000 := rfl
      omega), ⟨l1, l2, fun b hb ↦ ⟨fun i hi ↦ dK_some (dC_some.1 ((l3 b hb).1 i hi)), (l3 b hb).2⟩⟩, GotSlots.frame hg fun l hl i hi ↦ ?_⟩
  have := slot_low hF hl hi
  exact dK_old (by omega) (by omega) (by unfold newHeap; omega) (by unfold progAt; omega)

theorem nextK {σ : RtState} {h n h' : Nat} (H : HeapK ws G C σ h) (hsize : ∀ bp, ProverAsm.Runtime.WordAt (dK ws bp G C) (BitVec.ofNat 64 (h + 8)) 8 n) (h0 : 0 < n) (hn : h + n ≤ 0x1fffffe0) (hb : bumpNext h n = h')
    (h64 : h' < 2 ^ 64) : HeapK ws G C (grant σ (BitVec.ofNat 64 (h + 16)) n) h' := by
  subst hb
  have A := HeapInv.alloc (m := { regs := {}, dmem := dK ws h G C }) (d := dK ws (bumpNext h n) G C) H.1 H.2.1 H.2.2 h0 hn (bumpK h64) (hsize _) (fun p h1 _ ↦ dK_bump h1) fun p hp ↦ dK_some (by
    have hp : ((dK ws h G C).get? p).isSome := hp
    rw [dK_get] at hp
    by_contra hc
    rw [ite_eq_right hc] at hp
    cases hp)
  exact ⟨A.2, A.1.apart, A.1.got⟩

theorem size_pad : ProverAsm.Runtime.WordAt (dK ws bp G C) (BitVec.ofNat 64 (0x10100030 + 8)) 8 0x710 :=
  wordAt_of_digits (by decide) fun i hi ↦ by
    have e : (BitVec.ofNat 64 (0x10100030 + 8) + BitVec.ofNat 64 i).toNat = 0x10100038 + i := nat_add (A := 0x10100038) (by omega)
    rw [dK_get, e, ite_eq_left (by omega)]
    unfold byteK
    rw [e, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

/-- The heads of the program's blocks, and the sizes. -/
def heads : List (Nat × Nat) := [(0x10100750, 48), (0x10100790, 1), (0x101007B0, 32), (0x101007E0, 4), (0x10100800, 128), (0x10100890, 24)]

omit [Kraken.Labels] in
theorem heads_ok : ∀ b ∈ heads, newHeap ≤ b.1 ∧ b.1 + 16 + b.2 ≤ newHeap + 368 ∧ 0 < b.2 ∧ b.1 + b.2 ≤ 0x1fffffe0 ∧ ProverAsm.Model.End.Repr.bsWord heapBytes (b.1 + 8 - newHeap) 8 = b.2 := by
  decide +kernel

theorem size_head {h n : Nat} (hn : (h, n) ∈ heads) : ProverAsm.Runtime.WordAt (dK ws bp G C) (BitVec.ofNat 64 (h + 8)) 8 n := by
  obtain ⟨k1, k2, k3, k4, k5⟩ := heads_ok _ hn
  dsimp only at k1 k2 k3 k4 k5
  have hr : ∀ i < 8, (dK ws bp G C).get? (BitVec.ofNat 64 (h + 8) + BitVec.ofNat 64 i) = some (heapBytes.getD (h + 8 - newHeap + i) 0) := fun i hi ↦ by
    have := (has_program (ws := ws) (bp := bp) (G := G) (C := C)).heap (h + 8 - newHeap + i) (by omega)
    rw [← ProverAsm.Runtime.add_ofNat_add, ← BitVec.ofNat_add, Nat.add_sub_cancel' (by omega)] at this
    exact this
  exact ⟨fun i hi ↦ by rw [hr i hi]; rfl, (CallerProgram.word_eq hr).trans k5⟩

/-- **The runtime at the call.** -/
theorem heapK (hF : HostFacts G C) : HeapK ws G C σK 0x101008C0 :=
  nextK (nextK (nextK (nextK (nextK (nextK (nextK (heap0K hF) (n := 0x710) (h' := 0x10100750) (fun _ ↦ size_pad) (by decide) (by decide) (by decide) (by decide))
    (n := 48) (h' := 0x10100790) (fun _ ↦ size_head (by decide)) (by decide) (by decide) (by decide) (by decide)) (n := 1) (h' := 0x101007B0) (fun _ ↦ size_head (by decide)) (by decide) (by decide) (by decide) (by decide))
    (n := 32) (h' := 0x101007E0) (fun _ ↦ size_head (by decide)) (by decide) (by decide) (by decide) (by decide)) (n := 4) (h' := 0x10100800) (fun _ ↦ size_head (by decide)) (by decide) (by decide) (by decide) (by decide))
    (n := 128) (h' := 0x10100890) (fun _ ↦ size_head (by decide)) (by decide) (by decide) (by decide) (by decide)) (n := 24) (h' := 0x101008C0) (fun _ ↦ size_head (by decide)) (by decide) (by decide) (by decide) (by decide)

omit [Kraken.Labels] in
theorem live_grants (σ : RtState) :
    (grant (grant (grant (grant (grant (grant σ (BitVec.ofNat 64 (0x10100750 + 16)) 48) (BitVec.ofNat 64 (0x10100790 + 16)) 1) (BitVec.ofNat 64 (0x101007B0 + 16)) 32)
      (BitVec.ofNat 64 (0x101007E0 + 16)) 4) (BitVec.ofNat 64 (0x10100800 + 16)) 128) (BitVec.ofNat 64 (0x10100890 + 16)) 24).live = callerBlocks.reverse ++ σ.live := by
  have h1 : BitVec.ofNat 64 (0x10100890 + 16) = 0x101008A0#64 := by decide
  have h2 : BitVec.ofNat 64 (0x10100800 + 16) = 0x10100810#64 := by decide
  have h3 : BitVec.ofNat 64 (0x101007E0 + 16) = 0x101007F0#64 := by decide
  have h4 : BitVec.ofNat 64 (0x101007B0 + 16) = 0x101007C0#64 := by decide
  have h5 : BitVec.ofNat 64 (0x10100790 + 16) = 0x101007A0#64 := by decide
  have h6 : BitVec.ofNat 64 (0x10100750 + 16) = 0x10100760#64 := by decide
  unfold grant
  rw [h1, h2, h3, h4, h5, h6]
  rfl

omit [Kraken.Labels] in
theorem live_eqK : σK.live = callerBlocks.reverse ++ ((BitVec.ofNat 64 (0x10100030 + 16), 0x710) :: σC.live) := live_grants _

omit [Kraken.Labels] in
theorem live_blocksK {b : HeapBlock} (h : b ∈ callerBlocks) : b ∈ σK.live := by
  rw [live_eqK]
  exact List.mem_append_left _ (List.mem_reverse.2 h)

omit [Kraken.Labels] in
theorem ownC_at {q : BitVec 64} (h : σC.own q) : 0x10000000 ≤ q.toNat ∧ q.toNat < 0x20000000 := by
  have := own_iff.1 h
  omega

omit [Kraken.Labels] in
/-- None of these bytes is the runtime's. -/
theorem free_ownC {q : BitVec 64} (h : q.toNat < 0x10000000 ∨ 0x20000000 ≤ q.toNat) : ¬ σC.own q := fun ho ↦ by
  have := ownC_at ho
  omega

/-- **The state at the call is one of the process.** -/
theorem after_call (hF : HostFacts G C) : After G C σK (dK ws 0x101008C0 G C) where
  inv := ⟨_, (heapK hF).1⟩
  apart := (heapK hF).2.1
  got := (heapK hF).2.2
  own q h := h.1.1.1.1.1.1.1
  live b hb := by
    rw [live_eqK] at hb
    rcases List.mem_append.1 hb with hb | hb
    · exact .inr fun q hq ↦ own_iff.2 (by have := CallerCall.block_at (List.mem_reverse.1 hb) hq; omega)
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact .inr fun q hq ↦ own_iff.2 (by have := rgN (A := 0x10100030 + 16) (n := 0x710) hq (by decide); omega)
      · exact .inl hb
  old b hb := by
    rw [live_eqK]
    exact List.mem_append_right _ (List.mem_cons_of_mem _ hb)
  threads := ⟨rfl, rfl⟩
  same q h1 h2 := by
    have h1 : ¬ _ := fun h ↦ h1 (own_iff.2 h)
    unfold Args at h2
    exact dK_old (by omega) (by omega) (by unfold newHeap; omega) (by unfold progAt; omega)
  below q := by
    rw [dK_get]
    split <;> simp [*]

end

section
variable [Host] {ws : List Nat} {G C : Label → Nat} {bp : Nat}

/-! ## What each later state has -/

variable {σ : RtState} {d : DataMem} {q : BitVec 64} {S : Nat} {m : MachineData}

theorem After.live_at (E : After G C σ d) {b : BitVec 64 × Nat} (hb : b ∈ σ.live) (h : InRange b.1 b.2 q) : 0x10000000 ≤ q.toNat ∧ q.toNat < 0x20000000 := by
  rcases E.live b hb with hb | hb
  · have := ColdFill.live_at hb h
    omega
  · exact ownC_at (hb q h)

theorem After.mapped (E : After G C σ d) {A n : Nat} (h : A + n ≤ 0x40001000) : Mapped d (BitVec.ofNat 64 A) n := fun i hi ↦ (E.below _).2 (by rw [nat_add (by omega)]; omega)

theorem After.hole (E : After G C σ d) : HoleUnmapped d := fun p hp ↦ by
  have hp : 2 ^ 62 ≤ p.toNat := hp.1
  cases hv : d.get? p with
  | none => rfl
  | some _ => have := (E.below p).1 (by rw [hv]; rfl); omega

/-- **The runtime's precondition**, for a stack between `0x3F000008` and `0x40000010`. -/
theorem After.rt (hF : HostFacts G C) (E : After G C σ d) (hm : m.dmem = d) {R : Nat} (hR : rspOf m = BitVec.ofNat 64 R) (h1 : 0x3F000008 + S ≤ R) (h2 : R + 8 ≤ 0x40000010) (B : Nat) :
    RtPre (wrt B) S σ m ∧ ∀ q, scratchRet m S q → R - S ≤ q.toNat ∧ q.toNat < R + 8 := by
  have e : rspOf m - BitVec.ofNat 64 S = BitVec.ofNat 64 (R - S) := by
    rw [hR]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have hs : ∀ q, scratchRet m S q → R - S ≤ q.toNat ∧ q.toNat < R + 8 := fun q hq ↦ by
    unfold scratchRet at hq
    rw [e] at hq
    have := rgN hq (by omega)
    omega
  have e2 : (rspOf m).toNat = R := by rw [hR, nat_ofNat (by omega)]
  subst hm
  refine ⟨⟨⟨by omega, by omega, fun i hi ↦ (E.below _).2 ?_⟩, E.inv, E.apart, fun q hq ho ↦ ?_, E.got, fun l hl i hi hq ↦ ?_⟩, hs⟩
  · rw [e, nat_add (by omega)]
    omega
  · have := hs q hq
    have := ownC_at (E.own q ho)
    omega
  · have := hs _ hq
    have := slot_low hF hl hi
    omega

/-- What the program only reads is as at the first entry. -/
theorem After.fixed (hF : HostFacts G C) (E : After G C σ d) {r : BitVec 64 × Nat} (hr : r ∈ proveImageAll.fixed) (hq : InRange r.1 r.2 q) : d.get? q = (dP G C).get? q := by
  obtain ⟨A, e, h⟩ := region_at hF (List.mem_append_left _ hr)
  have hb := hq
  rw [e] at hb
  have hb := rgN hb (by omega)
  exact (E.same q (free_ownC (by omega)) (by unfold Args; omega)).trans (dC_fixed hF hr hq)

/-- **The image at a call** with the stack `S`, whose program is at `progAt`. -/
theorem After.image (hF : HostFacts G C) (E : After G C σ d) (hm : m.dmem = d) (hr : reg m .rsi = BitVec.ofNat 64 progAt) (hs : ∀ q, scratchRet m S q → 0x3F000008 ≤ q.toNat ∧ q.toNat < 0x40000010) :
    CallImage proveImageAll σ tbP (C scratchDtpoffLabel) S 0 (fun _ ↦ False) 0 0 m := by
  subst hm
  have I := (loaded hF).callImage
  have off : ∀ r ∈ (proveImageAll.fixed ++ proveImageAll.writable) ++ proveImageAll.cells tbP, Mapped m.dmem r.1 r.2 ∧ ∀ q, InRange r.1 r.2 q → OffRun σ S 0 (fun _ ↦ False) 0 0 m q := fun r hr' ↦ by
    have hi : ∀ q, InRange r.1 r.2 q → q.toNat < 0x5000000 ∨ (0x30000000 ≤ q.toNat ∧ q.toNat < 0x300000A0) := fun q hq ↦ imageC hF ⟨r, hr', hq⟩
    refine ⟨fun i h ↦ (E.below _).2 (by have := hi _ (ProverAsm.Runtime.inRange_add h); omega), fun q hq ↦ ?_⟩
    have h1 := hi q hq
    refine ⟨fun ho ↦ by have := ownC_at (E.own q ho); omega, fun b hb hx ↦ by have := E.live_at hb hx; omega, ?_⟩
    rintro (hc | hc | hc | hc)
    · exact hc
    · rw [hr] at hc
      have := rgN (A := progAt) (n := 32) hc (by decide)
      unfold progAt at this
      omega
    · exact absurd hc (Nat.not_lt_zero _)
    · have := hs q hc
      omega
  exact {
    link := I.link
    file := I.file.of_same fun r hr q hq ↦ E.fixed hF hr hq
    loader := I.loader.of_same fun r hr q hq ↦ E.fixed hF hr hq
    held := {
      held := fun r hr ↦ off r (List.mem_append_left _ hr)
      cells := fun r hr ↦ off r (List.mem_append_right _ hr)
      cellsNoWrap := I.held.cellsNoWrap
      cellsGot := I.held.cellsGot
      cellsOff := I.held.cellsOff
      cellsApart := I.held.cellsApart } }

/-! ## The pool, not set up -/

/-- The process of `ColdFill` itself. -/
theorem after_self (hF : HostFacts G C) : After G C σC (dC G C) where
  inv := ⟨_, heap_inv⟩
  apart := (rtC (B := 0) hF).2.1
  got := (rtC (B := 0) hF).2.2
  own _ h := h
  live _ h := .inl h
  old _ h := h
  threads := ⟨rfl, rfl⟩
  same _ _ _ := rfl
  below _ := dC_some

/-- A byte of the dispatcher's thread-locals, by address. -/
theorem own_thread_at (hF : HostFacts G C) (h : OwnThread tbP (tbP + addrOf workerIdDtpoffLabel) (C scratchDtpoffLabel) q) : 0x30000000 ≤ q.toNat ∧ q.toNat < 0x300000A0 := by
  have hc := fun c (hc : c ∈ proveImageAll.locals) ↦ (hF.cell c hc).2
  rcases h with h | h | h | h
  · obtain ⟨e, h1⟩ := scratch_addr hF
    rw [e] at h
    have := rgN (n := 40) h (by omega)
    omega
  · have h1 := hc _ proveImageAll_statics.worker
    have := localC hF proveImageAll_statics.worker h
    dsimp only at *
    omega
  · have h1 := hc _ proveImageAll_statics.inTask
    have := localC hF proveImageAll_statics.inTask h
    dsimp only at *
    omega
  · have h1 := hc _ proveImageAll_statics.hooks
    have := localC hF proveImageAll_statics.hooks h
    dsimp only at *
    omega

omit [Host] in
theorem bufs_at (h : InRegions [(BitVec.ofNat 64 0x10000020, 0x80000), (BitVec.ofNat 64 0x10080030, 0x80000)] q) :
    (0x10000020 ≤ q.toNat ∧ q.toNat < 0x10080020) ∨ (0x10080030 ≤ q.toNat ∧ q.toNat < 0x10100030) := by
  obtain ⟨b, hb, hq⟩ := h
  exact ColdFill.live_at (b := b) hb hq

theorem mem_at (hF : HostFacts G C) (h : memC C q) :
    (0x10000020 ≤ q.toNat ∧ q.toNat < 0x10080020) ∨ (0x10080030 ≤ q.toNat ∧ q.toNat < 0x10100030) ∨ (0x30000000 ≤ q.toNat ∧ q.toNat < 0x300000A0) := by
  rcases h with h | h
  · exact .inr (.inr (own_thread_at hF h))
  · have := bufs_at h
    omega

theorem mem_safe (hF : HostFacts G C) : MemSafe proveImageAll σC (memC C) := fun p hp ↦ by
  have h := mem_at hF hp
  refine ⟨fun ho ↦ by have := own_iff.1 ho; omega, WarmProve.got_byte hF (by omega), ?_⟩
  rcases hp with hp | hp
  · exact (ownThread_safe (loaded hF) proveImageAll_statics p hp).2.2
  · have := bufs_at hp
    rintro ⟨r, hr, hq⟩
    obtain ⟨A, e, h1⟩ := region_at hF hr
    rw [e] at hq
    have := rgN hq (by omega)
    omega

/-- **The statics are ready**, before the first use of the pool. -/
theorem ready (hF : HostFacts G C) : ReadyState σC tbP (tbP + addrOf workerIdDtpoffLabel) (C scratchDtpoffLabel) (memC C) (dC G C) := by
  have R := entry_ready hF
  have c := coldC (B := 0) hF
  have hs : ((envLockLabel, 12) : Label × Nat) ∈ proveImageAll.statics ∧ ((envLockLabel, 12) : Label × Nat) ≠ (topologyLabel, 24) ∧ ((envLockLabel, 12) : Label × Nat) ≠ (gPowTablesLabel, 56) := by decide +kernel
  have low : ∀ l ∈ startStatics, ∀ q, InRange (addrOf l.1) l.2 q → 0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000 := fun l hl q hq ↦ by
    have h1 := WarmProve.static_rg hF (WarmProve.start_statics l hl) hq
    have h2 := WarmProve.static_at hF (WarmProve.start_statics l hl)
    omega
  exact {
    topology := .inr ⟨2, by decide, topology_at hF⟩
    pool := .inl ⟨c.once, c.std, c.worker, c.threads, scratchEmpty, tlsC hF, fun p hp ↦ absurd hp ColdFill.no_line⟩
    starts := ⟨fun l hl i hi ↦ dC_some.2 (by have := low l hl _ (ProverAsm.Runtime.inRange_add hi); omega), R.starts.noWrap, fun q ⟨l, hl, hq⟩ ↦
      ⟨fun ho ↦ by have := low l hl q hq; have := ownC_at ho; omega, fun b hb hx ↦ by have := low l hl q hq; have := ColdFill.live_at hb hx; omega⟩⟩
    tables := (tables_at hF).1
    tablesMem := fun p hp ↦ .inr (by rwa [(tables_at hF).2.2] at hp)
    panic := c.panic
    env := R.env.of_agree fun i hi ↦ dC_static hF hs.1 hs.2.1 hs.2.2 (ProverAsm.Runtime.inRange_add (Nat.lt_of_lt_of_le hi (by decide)))
    random := c.random
    inTask := (taskC hF).2.2
    thread := fun p hp ↦ .inl hp }

/-- `TABLE` is not built. -/
theorem dlog (hF : HostFacts G C) : ProverX64V3Clmul.Hints.DlogTableAt σC (dC G C) none := by
  have hs : ((ProverX64V3Clmul.Hints.tableLabel, ProverX64V3Clmul.Hints.tableBytes) : Label × Nat) ∈ proveImageAll.statics ∧
      ((ProverX64V3Clmul.Hints.tableLabel, ProverX64V3Clmul.Hints.tableBytes) : Label × Nat) ≠ (topologyLabel, 24) ∧
      ((ProverX64V3Clmul.Hints.tableLabel, ProverX64V3Clmul.Hints.tableBytes) : Label × Nat) ≠ (gPowTablesLabel, 56) := by decide +kernel
  obtain ⟨h0, h1, h2⟩ := hs
  obtain ⟨-, t2, -, t4, t5⟩ := dlogTable_first (loaded hF)
  have low : ∀ q, InRange (addrOf ProverX64V3Clmul.Hints.tableLabel) ProverX64V3Clmul.Hints.tableBytes q → q.toNat < 0x5000000 := fun q hq ↦ by
    have h1 := WarmProve.static_rg hF h0 hq
    have h2 := WarmProve.static_at hF h0
    dsimp only at h1 h2
    omega
  refine ⟨fun i hi ↦ dC_some.2 (by have := low _ (ProverAsm.Runtime.inRange_add hi); omega), t2, fun q ⟨r, hr, hq⟩ ho ↦ ?_, t4, ProverAsm.Runtime.WordAt.of_agree t5 fun i hi ↦ ?_⟩
  · obtain rfl := List.mem_singleton.1 hr
    have := low q hq
    have := ownC_at ho
    omega
  · rw [show (656#64 : BitVec 64) = BitVec.ofNat 64 656 from rfl, ProverAsm.Runtime.add_ofNat_add]
    exact dC_static hF h0 h1 h2 (ProverAsm.Runtime.inRange_add (by show 656 + i < 664; omega))

theorem After.topology (hF : HostFacts G C) (E : After G C σ d) : TopologyAt 2 d := ProverX64V3Clmul.Runtime.TopologyAt.of_agree (topology_at hF) fun i hi ↦ by
  have h := static_low hF two_statics.1 (q := addrOf topologyLabel + BitVec.ofNat 64 i) (Nat.lt_of_lt_of_le (ProverAsm.Runtime.inRange_add hi) (by decide))
  exact E.same _ (free_ownC (by omega)) (by unfold Args; omega)

theorem After.uninit (hF : HostFacts G C) (E : After G C σ d) : PoolUninit d := (coldC (B := 0) hF).once.of_agree fun i hi ↦ by
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ProverAsm.Runtime.add_ofNat_add]
  have h := static_low hF dispatch_statics.1 (q := addrOf poolLabel + BitVec.ofNat 64 (8 + i)) (ProverAsm.Runtime.inRange_add (by show 8 + i < 16; omega))
  exact E.same _ (free_ownC (by omega)) (by unfold Args; omega)

theorem After.tables (hF : HostFacts G C) (E : After G C σ d) : ProverAsm.Contract.Layout.TablesBuilt d := by
  refine (wordOf_congr fun i hi ↦ ?_).trans (tables_at hF).2.1
  rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, ProverAsm.Runtime.add_ofNat_add]
  have h := static_low hF two_statics.2.1 (q := addrOf gPowTablesLabel + BitVec.ofNat 64 (48 + i)) (ProverAsm.Runtime.inRange_add (by show 48 + i < 56; omega))
  exact E.same _ (free_ownC (by omega)) (by unfold Args; omega)

/-- The dispatcher's thread-locals are as they were. -/
theorem After.local_ (E : After G C σ d) (h : 0x30000000 ≤ q.toNat ∧ q.toNat < 0x300000A0) : d.get? q = (dC G C).get? q := E.same q (free_ownC (by omega)) (by unfold Args; omega)

/-- **The pool where the build starts**: not set up, two threads detected, one worker. -/
theorem After.pool (hF : HostFacts G C) (E : After G C σ d) (hm : m.dmem = d) (hi : CallImage proveImageAll σ tbP (C scratchDtpoffLabel) S 0 (fun _ ↦ False) 0 0 m) :
    WarmBaseAt (some 2) σ m tbP (C scratchDtpoffLabel) S 0 (fun _ ↦ False) 0 0 1 0 0 (tbP + addrOf workerIdDtpoffLabel) (scK C) := by
  subst hm
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := readyC (B := 0) (S := 0) hF
  have hw : ∀ i < 8, (tbP + addrOf workerIdDtpoffLabel + BitVec.ofNat 64 i).toNat < 0x300000A0 ∧ 0x30000000 ≤ (tbP + addrOf workerIdDtpoffLabel + BitVec.ofNat 64 i).toNat := fun i hi ↦
    (own_thread_at hF (.inr (.inl (ProverAsm.Runtime.inRange_add hi)))).symm
  have cell : ∀ {q}, InRange (scratchCell tbP (C scratchDtpoffLabel)) scratchCellBytes q → 0x30000000 ≤ q.toNat ∧ q.toNat < 0x300000A0 := fun h ↦ own_thread_at hF (.inl h)
  have word : ∀ {i q}, i < 1 → ThreadWord (fun _ ↦ tbP) i q → 0x30000000 ≤ q.toNat ∧ q.toNat < 0x300000A0 := fun hi h ↦ h.elim (fun h ↦ own_thread_at hF (.inr (.inl h))) fun h ↦ by omega
  exact {
    image := hi
    poolReady := ⟨rfl, E.topology hF, h3.of_agree fun i hi ↦ E.local_ (hw i hi).symm, fun i hi ↦ by
        obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := h4 i hi
        obtain ⟨s1, s2, s3, ⟨len, s4, s4'⟩, ⟨v, s5, s5'⟩, s6, s7, s8, s9, s10⟩ := t1
        have hc : ∀ {o n v}, o + n ≤ 40 → ProverAsm.Runtime.WordAt (dC G C) (scratchCell tbP (C scratchDtpoffLabel) + BitVec.ofNat 64 o) n v →
            ProverAsm.Runtime.WordAt m.dmem (scratchCell tbP (C scratchDtpoffLabel) + BitVec.ofNat 64 o) n v := fun ho h ↦ h.of_agree fun i hi ↦ E.local_ (cell (by
          rw [ProverAsm.Runtime.add_ofNat_add]
          exact ProverAsm.Runtime.inRange_add (show _ < 40 by omega)))
        refine ⟨⟨?_, hc (o := 8) (by decide) s2, hc (o := 16) (by decide) s3, ⟨len, hc (o := 24) (by decide) s4, s4'⟩, ⟨v, hc (o := 32) (by decide) s5, s5'⟩, s6, s7, fun i hi ↦ absurd hi (Nat.not_lt_zero _),
          fun i hi ↦ (E.below _).2 (Nat.lt_trans (cell (ProverAsm.Runtime.inRange_add hi)).2 (by decide)), s10⟩, fun h ↦ absurd h (Nat.lt_irrefl 0), t3, fun p hp ↦ ⟨fun ho ↦ (t4 p hp).1 (E.own p ho), (t4 p hp).2⟩, ?_, fun p hp ↦
          ⟨(E.below _).2 (by have := word hi hp; omega), fun ho ↦ (t6 p hp).2.1 (E.own p ho), (t6 p hp).2.2⟩, fun p hp b hb hx ↦ ?_⟩
        · have h0 := hc (o := 0) (n := 8) (v := 0) (by decide) (by rw [show scratchCell tbP (C scratchDtpoffLabel) + BitVec.ofNat 64 0 = scratchCell tbP (C scratchDtpoffLabel) from BitVec.add_zero _]; exact s1)
          rwa [show scratchCell tbP (C scratchDtpoffLabel) + BitVec.ofNat 64 0 = scratchCell tbP (C scratchDtpoffLabel) from BitVec.add_zero _] at h0
        · exact (congrFun E.threads.1 i).trans t5
        · have := E.live_at hb hx
          have := hp.elim cell (word hi)
          omega, h5, h6, fun i hi ↦ (E.below _).2 (by
        have := static_low hF dispatch_statics.1 (q := addrOf poolLabel + BitVec.ofNat 64 i) (Nat.lt_of_lt_of_le (ProverAsm.Runtime.inRange_add hi) (by decide))
        omega), h8.of_agree fun i hi ↦ by
        have := static_low hF (s := (globalPanicCountLabel, 8)) (by decide +kernel) (q := addrOf globalPanicCountLabel + BitVec.ofNat 64 i) (ProverAsm.Runtime.inRange_add hi)
        exact E.same _ (free_ownC (by omega)) (by unfold Args; omega), h9⟩
    tbs := rfl
    offEq := rfl
    inTask := (taskC hF).2.2.of_agree fun i hi ↦ E.local_ (own_thread_at hF (.inr (.inr (.inl (ProverAsm.Runtime.inRange_add hi)))))
    hole := E.hole
    cells := fun i hi q hq ⟨r, hr, hx⟩ ↦ by
      obtain ⟨A, e, h1⟩ := region_at hF (List.mem_append_left _ hr)
      rw [e] at hx
      have := rgN hx (by omega)
      have := hq.elim cell (word hi)
      omega
    threads := fun i h0 hi ↦ by omega }

/-! ## The shared memory -/

/-- **The shared state at the process's start here.** -/
theorem shared_self (hF : HostFacts G C) : (readyVocab tbP (tbP + addrOf workerIdDtpoffLabel) (C scratchDtpoffLabel) σC (mS G C)).Sh.At σC (dC G C) (sharedK C) := by
  have I := (after_self hF).image hF (m := mS G C) (S := 0) rfl rfl fun q hq ↦ by
    have := ((after_self hF).rt hF (m := mS G C) rfl (S := 0) (R := 0x40000008) rfl (by decide) (by decide) 0).2 q hq
    omega
  exact readyVocab_entry I (ReadyCall.first (ready hF) (mem_safe hF) (dlog hF)) (mem_safe hF) (fun p hp ↦ dC_some.2 (by have := mem_at hF hp; omega)) (rtC (B := 0) hF).2.1 (rtC (B := 0) hF).2.2 rfl

/-- **The addresses of what a call holds**: the shared memory, and the live blocks with a byte of it. None is the runtime's. -/
theorem After.held (hF : HostFacts G C) (E : After G C σ d) (h : HeldMem σ (sharedK C) q) : HeldMem σC (sharedK C) q ∧ (q.toNat < 0x10100030 ∨ (0x30000000 ≤ q.toNat ∧ q.toNat < 0x300000A0)) := by
  have off := (readyVocab tbP (tbP + addrOf workerIdDtpoffLabel) (C scratchDtpoffLabel) σC (mS G C)).Sh.off (shared_self hF)
  have img : ∀ {q}, InRegions (proveImageAll.writable ++ proveImageAll.cells tbP) q → q.toNat < 0x10100030 ∨ (0x30000000 ≤ q.toNat ∧ q.toNat < 0x300000A0) := fun ⟨r, hr, hq⟩ ↦ by
    have := imageC hF ⟨r, (List.mem_append.1 hr).elim (fun hr ↦ List.mem_append_left _ (List.mem_append_right _ hr)) (List.mem_append_right _), hq⟩
    omega
  rcases h with h | ⟨b, hb, hm, hq⟩
  · refine ⟨.inl h, ?_⟩
    rcases h with (h | h) | h
    · have := mem_at hF h
      omega
    · exact img (stat_image h)
    · rcases table_facts (tb := tbP) (m := mS G C) (dlog hF) h with h | ⟨b, hb, h⟩
      · exact img h
      · have := ColdFill.live_at hb h
        omega
  · rcases E.live b hb with hb | hb
    · refine ⟨.inr ⟨b, hb, hm, hq⟩, ?_⟩
      have := ColdFill.live_at hb hq
      omega
    · obtain ⟨p, hp, hx⟩ := hm
      exact absurd (hb p hx) (off p hp).2.1

/-- **The shared state at a later state**, from any start `σs`, `ms` with the same threads and memory of that kind. -/
theorem After.shared (hF : HostFacts G C) (E : After G C σ d) (hm : m.dmem = d) :
    (readyVocab tbP (tbP + addrOf workerIdDtpoffLabel) (C scratchDtpoffLabel) σ m).Sh.At σ m.dmem (sharedK C) := by
  subst hm
  have h0 := shared_self (G := G) hF
  have off := (readyVocab tbP (tbP + addrOf workerIdDtpoffLabel) (C scratchDtpoffLabel) σC (mS G C)).Sh.off h0
  refine vocab_restart ((readyVocab tbP (tbP + addrOf workerIdDtpoffLabel) (C scratchDtpoffLabel) σC (mS G C)).Sh.step h0 E.threads E.apart (fun p hp ↦ ?_) (fun p hp ho ↦ (off p hp).2.1 (E.own p ho)) (fun b hb _ ↦ E.old b hb)
    fun b hb ↦ (E.live b hb).imp_right fun hb ⟨p, hp, hx⟩ ↦ (off p hp).2.1 (hb p hx))
  have := (E.held hF (.inl hp)).2
  exact E.same p (off p hp).2.1 (by unfold Args; omega)

/-- **From one later state to a next one.** -/
theorem After.shared_step (hF : HostFacts G C) {σ' : RtState} {d' : DataMem} (E : After G C σ d) (E' : After G C σ' d') (hm : m.dmem = d) :
    (readyVocab tbP (tbP + addrOf workerIdDtpoffLabel) (C scratchDtpoffLabel) σ m).Sh.At σ' d' (sharedK C) := by
  subst hm
  have h0 := E.shared hF rfl
  have off := (readyVocab tbP (tbP + addrOf workerIdDtpoffLabel) (C scratchDtpoffLabel) σC (mS G C)).Sh.off (shared_self hF)
  refine (readyVocab tbP (tbP + addrOf workerIdDtpoffLabel) (C scratchDtpoffLabel) σ m).Sh.step h0 ⟨E'.threads.1.trans E.threads.1.symm, E'.threads.2.trans E.threads.2.symm⟩ E'.apart (fun p hp ↦ ?_)
    (fun p hp ho ↦ (off p hp).2.1 (E'.own p ho)) (fun b hb hm ↦ ?_) fun b hb ↦ (E'.live b hb).imp (E.old b) fun hb ⟨p, hp, hx⟩ ↦ (off p hp).2.1 (hb p hx)
  · have := (E.held hF (.inl hp)).2
    have h1 : ¬ Args p := by unfold Args; omega
    exact (E'.same p (off p hp).2.1 h1).trans (E.same p (off p hp).2.1 h1).symm
  · obtain ⟨p, hp, hx⟩ := hm
    exact (E.live b hb).elim (E'.old b) fun hb ↦ absurd (hb p hx) (off p hp).2.1

end

end

#guard_axioms after_call
#guard_axioms After.pool
#guard_axioms After.shared_step

end ProverAsm.Witness.ColdCaller
