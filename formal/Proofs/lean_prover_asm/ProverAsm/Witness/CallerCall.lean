module

public import ProverAsm.Contract.Prove.ProveToOod
public import ProverAsm.Contract.Prove.LayoutPlaced
public import ProverAsm.Witness.CallerProgram
public import ProverAsm.Witness.CallHost
public import ProverAsm.Witness.ColdLib
public import ProverAsm.Witness.LaterCall
public import ProverAsm.Witness.Place.All
public import ProverAsm.Model.Segments.EventsFit
public import ProverX64V3Clmul.Execute.ExecOnce.FromProgram
public import ProverX64V3Clmul.Execute.ExecOnce.SeedOwn
import ProverAsm.Contract.Prove.PublishCaller
import ProverAsm.Runtime.LibcWitness.HeapAlloc
import ProverAsm.Witness.ColdLibFacts
import ProverAsm.Witness.ColdLibHolds
import ProverX64V3Clmul.Execute.ExecOnce.ExecPlacedOf
import ProverX64V3Clmul.Execute.ExecOnce.WholeImageOf
import ProverAsm.Heavy

/-!
# A Rust caller's call of `cpu::prove`: a state that meets the premises

**`programCall_witness`**: one host, one state of the runtime and one memory with `ProgramCall callerShape`, the premise of the theorems from `cpu::prove`'s entry on the state at
the call; the program is the input's, and it has a function range and a source line. On the same host the other premises of the theorems for a Rust caller (package `prover_end`) hold
too, but the execution itself (`CallerPremises`): the placed code, the linked file, the contracts of the library, the stacks, the input, and what some of them ask of the hints and
of the witness's blocks. So these premises do not exclude each other. The theorem has no premise.

**It shows consistency only. It says nothing of a real process**, not that a run of a caller leads to this state, and not that an execution from it exists.

- The state is that of `Witness/LaterCall.lean`, after an earlier call of Prove: a pool of two threads that is set up, `TOPOLOGY` detected, `TABLES` built, `TABLE` not built. The
  program's six blocks are the next six of the model's allocator (`heapQ`).
- **No fresh setup returns on this host.** With `TOPOLOGY` not detected its setup stops, and `pthread_create` makes no thread, so a fresh setup of `POOL` does not return either. Both
  are allowed ends of the contracts. This state has both setups behind it.
- The `Program`, the result and the public input are at `0x28000400`, `0x28000500` and `0x28000640`, no heap blocks.
- The input is a program of one instruction. There is **no hint and no witness stream**, so the clauses on the hint map, on the witness and on its blocks ask nothing here. `bytecode.blocks` has one inner `Vec`, and it is empty: the layout says nothing of these values.
- The host is `ColdLib.host2`: a model library, not glibc; `getenv` always returns null; three functions with no ingested code are stand-ins that jump to `abort`, and the other labels
  without code have a stub of `nop`s; `drain` is run by one thread. No contract for random bytes is here: these theorems do not ask for one. A fresh
  setup of `TOPOLOGY` can ask for random bytes (`hashmap_random_keys`, by reading); its contract allows a return or a stop entry. In this state that setup does not run.

**`shimCall_witness`** is the same for the layout of the C entry's program (`shimShape`), with no function and no source line. `call_premises` is both, on `host2` by name.

`programCallQ` is for each host with these addresses (`HostFacts`, `ThreadFacts`, `InWindows`) and the placed code.
-/

namespace ProverAsm.Witness.CallerCall

open NativeRustcX64 NativeRustc.ElfWitness ProverAsm.Runtime ProverAsm.Runtime.LibcWitness
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverX64V3Clmul.Execute.ExecOnce
open ProverAsm.Contract.Prove.PlacedCode (ListPlaced MorePlaced)
open ProverAsm.Model.End (HeapBlock fieldOf)
open ProverAsm.Model.End.Repr (CallShape callRepr callerRepr callerShape shimShape)
open ProverAsm.Witness.EntryProve (HostFacts tbP cell_at)
open ProverAsm.Witness.EntryLoaded (wInput nat_ofNat nat_add)
open ProverAsm.Witness.WarmProve (ThreadFacts warmLocals cellW)
open ProverAsm.Witness.FirstCall (stackX)
open ProverAsm.Witness.LaterCall ProverAsm.Witness.CallerProgram
open ProverAsm.Runtime.LibcWitness.Two (End)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)

-- the layout is named: `callerShape`
attribute [-instance] ProverAsm.Model.End.Repr.shimShape
attribute [local instance] callerShape

@[expose] public section

/-! ## The memory -/

section
variable [Host] [End] {ws : List Nat} {G C : Label → Nat} {bp : Nat}

/-- **The byte at `p`**, the bump value `bp`: the bump word, the program's blocks, the caller's three objects (the result and the public input are `0`), and else that of `LaterCall`. -/
noncomputable def byteQ (ws : List Nat) (bp : Nat) (G C : Label → Nat) (p : BitVec 64) : UInt8 :=
  if 0x10000000 ≤ p.toNat ∧ p.toNat < 0x10000008 then UInt8.ofNat (bp / 256 ^ (p.toNat - 0x10000000))
  else if newHeap ≤ p.toNat ∧ p.toNat < newHeap + 368 then heapBytes.getD (p.toNat - newHeap) 0
  else if progAt ≤ p.toNat ∧ p.toNat < progAt + 0x270 then (progBytes ws).getD (p.toNat - progAt) 0
  else ((dL G C).get? p).getD 0

/-- The data memory: every byte below `0x40001000`. -/
noncomputable def dQ (ws : List Nat) (bp : Nat) (G C : Label → Nat) : DataMem := writeBytes ∅ 0#64 (fun i ↦ byteQ ws bp G C (BitVec.ofNat 64 i)) 0x40001000

/-- **The state of the runtime**: it has handed out the program's six blocks. -/
def σQ : RtState :=
  grant (grant (grant (grant (grant (grant σL (BitVec.ofNat 64 (0x10100750 + 16)) 48) (BitVec.ofNat 64 (0x10100790 + 16)) 1) (BitVec.ofNat 64 (0x101007B0 + 16)) 32)
    (BitVec.ofNat 64 (0x101007E0 + 16)) 4) (BitVec.ofNat 64 (0x10100800 + 16)) 128) (BitVec.ofNat 64 (0x10100890 + 16)) 24

/-- **The state at the call.** RDI: the result; RSI: the `Program`; RDX, RCX: no witness streams; R8: the public input; R9: the rate. -/
noncomputable def mQ (ws : List Nat) (G C : Label → Nat) : MachineData where
  regs := { rsp := 0x40000008, rdi := 0x28000500, rsi := 0x28000400, rdx := 8, rcx := 0, r8 := 0x28000640, r9 := 1 }
  dmem := dQ ws 0x101008C0 G C
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

end

end

public section

section
variable [Host] [End] {ws : List Nat} {G C : Label → Nat} {bp : Nat}

theorem dQ_get (p : BitVec 64) : (dQ ws bp G C).get? p = if p.toNat < 0x40001000 then some (byteQ ws bp G C p) else none := by
  rw [dQ, get?_writeBytes _ _ _ _ _ (by decide), BitVec.sub_zero, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_empty, BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem dQ_some {p : BitVec 64} (h : p.toNat < 0x40001000) : ((dQ ws bp G C).get? p).isSome := by
  rw [dQ_get, ite_eq_left h]
  rfl

theorem dQ_mapped {A n : Nat} (h : A + n ≤ 0x40001000) : Mapped (dQ ws bp G C) (BitVec.ofNat 64 A) n := fun i hi ↦
  dQ_some (by rw [nat_add (by omega)]; omega)

/-- What `LaterCall`'s memory has mapped. -/
theorem dQ_of_some {p : BitVec 64} (h : ((dL G C).get? p).isSome) : ((dQ ws bp G C).get? p).isSome := dQ_some (by
  rw [dL_get] at h
  by_contra hc
  rw [ite_eq_right hc] at h
  cases h)

/-- **Off the bump word, the blocks and the objects it is `LaterCall`'s memory.** -/
theorem dQ_old {p : BitVec 64} (h1 : ¬ (0x10000000 ≤ p.toNat ∧ p.toNat < 0x10000008)) (h2 : ¬ (newHeap ≤ p.toNat ∧ p.toNat < newHeap + 368))
    (h3 : ¬ (progAt ≤ p.toNat ∧ p.toNat < progAt + 0x270)) : (dQ ws bp G C).get? p = (dL G C).get? p := by
  rw [dQ_get, dL_get]
  by_cases h : p.toNat < 0x40001000
  · rw [ite_eq_left h, ite_eq_left h]
    unfold byteQ
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, dL_get, ite_eq_left h]
    rfl
  · rw [ite_eq_right h, ite_eq_right h]

/-- Below the heap, and from the threads' blocks on. -/
theorem dQ_far {p : BitVec 64} (h : p.toNat < 0x10000000 ∨ 0x30000000 ≤ p.toNat) : (dQ ws bp G C).get? p = (dL G C).get? p :=
  dQ_old (by omega) (by unfold newHeap; omega) (by unfold progAt; omega)

/-- The bump value is in the bump word only. -/
theorem dQ_bump {w : Nat} {p : BitVec 64} (h : ¬ (0x10000000 ≤ p.toNat ∧ p.toNat < 0x10000008)) : (dQ ws bp G C).get? p = (dQ ws w G C).get? p := by
  rw [dQ_get, dQ_get]
  unfold byteQ
  rw [ite_eq_right h, ite_eq_right h]

/-- **The program's bytes are there.** -/
theorem has_program : HasProgram ws (dQ ws bp G C) where
  heap i hi := by
    have e : (BitVec.ofNat 64 newHeap + BitVec.ofNat 64 i).toNat = newHeap + i := nat_add (by unfold newHeap; omega)
    rw [dQ_get, e, ite_eq_left (by unfold newHeap; omega)]
    unfold byteQ
    rw [e, ite_eq_right (by unfold newHeap; omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]
  prog i hi := by
    have e : (BitVec.ofNat 64 progAt + BitVec.ofNat 64 i).toNat = progAt + i := nat_add (by unfold progAt; omega)
    rw [dQ_get, e, ite_eq_left (by unfold progAt; omega)]
    unfold byteQ
    rw [e, ite_eq_right (by unfold progAt; omega), ite_eq_right (by unfold progAt newHeap; omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem bumpQ (hv : bp < 2 ^ 64) : ProverAsm.Runtime.WordAt (dQ ws bp G C) bumpW 8 bp :=
  wordAt_of_digits (Nat.lt_of_lt_of_le hv (by decide)) fun i hi ↦ by
    have e : (bumpW + BitVec.ofNat 64 i).toNat = 0x10000000 + i := nat_add (A := 0x10000000) (by omega)
    rw [dQ_get, e, ite_eq_left (by omega)]
    unfold byteQ
    rw [e, ite_eq_left (by omega), Nat.add_sub_cancel_left]

/-! ## The heap -/

/-- The runtime's facts at the bump value `bp`. -/
@[expose] def HeapQ (ws : List Nat) (G C : Label → Nat) (σ : RtState) (bp : Nat) : Prop := HeapInv σ (dQ ws bp G C) bp ∧ LiveApart σ (dQ ws bp G C) ∧ GotSlots σ (dQ ws bp G C)

omit [End] in
theorem slot_low (hF : HostFacts G C) {l : Label} (hl : l ∈ runtimeSyms) {i : Nat} (hi : i < 8) :
    160 ≤ (gotAddr l + BitVec.ofNat 64 i).toNat ∧ (gotAddr l + BitVec.ofNat 64 i).toNat < 4744 := by
  obtain ⟨e, h1, h2⟩ := hF.slot l (List.mem_append_right _ hl)
  rw [e, nat_add (by omega)]
  omega

theorem heap0Q (hF : HostFacts G C) : HeapQ ws G C σL 0x10100750 := by
  obtain ⟨hi, ⟨l1, l2, l3⟩, hg⟩ := heapL hF
  refine ⟨heapInv_above hi (bumpQ (by decide)) (fun p h1 h2 ↦ dQ_old (by omega) (by unfold newHeap; omega) (by unfold progAt; omega)) fun p _ h2 ↦ dQ_some (by
      have h3 : heapEnd = 0x20000000 := rfl
      omega), ⟨l1, l2, fun b hb ↦ ⟨fun i hi ↦ dQ_of_some ((l3 b hb).1 i hi), (l3 b hb).2⟩⟩, GotSlots.frame hg fun l hl i hi ↦ dQ_far (.inl ?_)⟩
  have := (slot_low hF hl hi).2
  omega

/-- The bump values at which the program's blocks are handed out, and their sizes. -/
def heads : List (Nat × Nat) := [(0x10100750, 48), (0x10100790, 1), (0x101007B0, 32), (0x101007E0, 4), (0x10100800, 128), (0x10100890, 24)]

omit [Host] [End] in
theorem heads_ok : ∀ e ∈ heads, newHeap ≤ e.1 ∧ e.1 + 16 ≤ newHeap + 368 ∧ 0 < e.2 ∧ e.1 + e.2 ≤ 0x1fffffe0 ∧
    ProverAsm.Model.End.Repr.bsWord heapBytes (e.1 + 8 - newHeap) 8 = e.2 := by decide +kernel

theorem nextQ {σ : RtState} {h n h' : Nat} (H : HeapQ ws G C σ h) (hn : (h, n) ∈ heads) (hb : bumpNext h n = h') (h64 : h' < 2 ^ 64) :
    HeapQ ws G C (grant σ (BitVec.ofNat 64 (h + 16)) n) h' := by
  subst hb
  obtain ⟨k1, k2, k3, k4, k5⟩ := heads_ok _ hn
  dsimp only at k1 k2 k3 k4 k5
  have hsize : ProverAsm.Runtime.WordAt (dQ ws (bumpNext h n) G C) (BitVec.ofNat 64 (h + 8)) 8 n := by
    have hr : ∀ i < 8, (dQ ws (bumpNext h n) G C).get? (BitVec.ofNat 64 (h + 8) + BitVec.ofNat 64 i) = some (heapBytes.getD (h + 8 - newHeap + i) 0) := fun i hi ↦ by
      have := (has_program (ws := ws) (bp := bumpNext h n) (G := G) (C := C)).heap (h + 8 - newHeap + i) (by omega)
      rw [← heap_split, Nat.add_sub_cancel' (by omega)] at this
      exact this
    exact ⟨fun i hi ↦ by rw [hr i hi]; rfl, (word_eq hr).trans k5⟩
  have A := HeapInv.alloc (m := { fsBase := ProverAsm.Runtime.LibcWitness.modelTp, regs := {}, dmem := dQ ws h G C }) (d := dQ ws (bumpNext h n) G C) H.1 H.2.1 H.2.2 k3 k4 (bumpQ h64) hsize
    (fun p h1 _ ↦ dQ_bump h1) fun p hp ↦ dQ_some (by
      have hp : ((dQ ws h G C).get? p).isSome := hp
      rw [dQ_get] at hp
      by_contra hc
      rw [ite_eq_right hc] at hp
      cases hp)
  exact ⟨A.2, A.1.apart, A.1.got⟩

/-- **The runtime at the call.** -/
theorem heapQ (hF : HostFacts G C) : HeapQ ws G C σQ 0x101008C0 :=
  nextQ (nextQ (nextQ (nextQ (nextQ (nextQ (heap0Q hF) (n := 48) (h' := 0x10100790) (by decide) (by decide) (by decide))
    (n := 1) (h' := 0x101007B0) (by decide) (by decide) (by decide)) (n := 32) (h' := 0x101007E0) (by decide) (by decide) (by decide))
    (n := 4) (h' := 0x10100800) (by decide) (by decide) (by decide)) (n := 128) (h' := 0x10100890) (by decide) (by decide) (by decide))
    (n := 24) (h' := 0x101008C0) (by decide) (by decide) (by decide)

omit [Host] [End] in
/-- Its own bytes are some of those before. -/
theorem own_subQ {q : BitVec 64} (h : σQ.own q) : σL.own q := h.1.1.1.1.1.1

omit [Host] [End] in
theorem live_eqQ : σQ.live = callerBlocks.reverse ++ σL.live := by
  have h1 : BitVec.ofNat 64 (0x10100890 + 16) = 0x101008A0#64 := by decide
  have h2 : BitVec.ofNat 64 (0x10100800 + 16) = 0x10100810#64 := by decide
  have h3 : BitVec.ofNat 64 (0x101007E0 + 16) = 0x101007F0#64 := by decide
  have h4 : BitVec.ofNat 64 (0x101007B0 + 16) = 0x101007C0#64 := by decide
  have h5 : BitVec.ofNat 64 (0x10100790 + 16) = 0x101007A0#64 := by decide
  have h6 : BitVec.ofNat 64 (0x10100750 + 16) = 0x10100760#64 := by decide
  unfold σQ grant
  rw [h1, h2, h3, h4, h5, h6]
  rfl

omit [Host] [End] in
theorem live_blocks {b : HeapBlock} (h : b ∈ callerBlocks) : b ∈ σQ.live := by
  rw [live_eqQ]
  exact List.mem_append_left _ (List.mem_reverse.2 h)

omit [Host] [End] in
theorem live_oldQ {b : HeapBlock} (h : b ∈ σL.live) : b ∈ σQ.live := by
  rw [live_eqQ]
  exact List.mem_append_right _ h

omit [Host] [End] in
theorem live_casesQ {b : HeapBlock} (h : b ∈ σQ.live) : b ∈ callerBlocks ∨ b ∈ σL.live := by
  rw [live_eqQ] at h
  exact (List.mem_append.1 h).imp_left List.mem_reverse.1

omit [Host] [End] in
/-- The addresses of the program's blocks. -/
theorem block_at {b : HeapBlock} (hb : b ∈ callerBlocks) {q : BitVec 64} (h : InRange b.1 b.2 q) : 0x10100760 ≤ q.toNat ∧ q.toNat < 0x101008B8 := by
  simp only [callerBlocks, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · have := rgN (A := 0x10100760) (n := 48) h (by decide)
    omega
  · have := rgN (A := 0x101007A0) (n := 1) h (by decide)
    omega
  · have := rgN (A := 0x101007C0) (n := 32) h (by decide)
    omega
  · have := rgN (A := 0x101007F0) (n := 4) h (by decide)
    omega
  · have := rgN (A := 0x10100810) (n := 128) h (by decide)
    omega
  · have := rgN (A := 0x101008A0) (n := 24) h (by decide)
    omega

omit [Host] [End] in
/-- The live blocks are in the heap. -/
theorem live_atQ {b : HeapBlock} (hb : b ∈ σQ.live) {q : BitVec 64} (h : InRange b.1 b.2 q) : 0x10000080 ≤ q.toNat ∧ q.toNat < 0x101008B8 := by
  rcases live_casesQ hb with hb | hb
  · have := block_at hb h
    omega
  · have := live_atL hb h
    omega

/-! ## The stack and the caller's objects -/

theorem stack_atQ {q : BitVec 64} (h : scratchRet (mQ ws G C) stackX q) : 0x3FFE0008 ≤ q.toNat ∧ q.toNat < 0x40000010 := stack_atL (G := G) (C := C) h

/-- The caller's three objects. -/
abbrev objects (m : MachineData) : List (BitVec 64 × Nat) := [(reg m .rdi, 296), (reg m .rsi, 216), (reg m .r8, 48)]

theorem object_at {o : BitVec 64 × Nat} (ho : o ∈ objects (mQ ws G C)) {q : BitVec 64} (h : InRange o.1 o.2 q) : 0x28000400 ≤ q.toNat ∧ q.toNat < 0x28000670 := by
  simp only [objects, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl
  · have := rgN (A := 0x28000500) (n := 296) h (by decide)
    omega
  · have := rgN (A := 0x28000400) (n := 216) h (by decide)
    omega
  · have := rgN (A := 0x28000640) (n := 48) h (by decide)
    omega

/-- The call's own bytes. -/
theorem mine_at {q : BitVec 64} (h : callMine stackX (mQ ws G C) q) : (0x28000400 ≤ q.toNat ∧ q.toNat < 0x28000670) ∨ (0x3FFE0008 ≤ q.toNat ∧ q.toNat < 0x40000010) :=
  h.elim (fun h ↦ .inr (stack_atQ h)) fun ⟨_, ho, h⟩ ↦ .inl (object_at ho h)

omit [End] in
theorem got_objects (hF : HostFacts G C) {A n : Nat} (hA : 4744 ≤ A) (hn : A + n < 2 ^ 64) : GotApart (BitVec.ofNat 64 A) n := fun l hl i hi h ↦ by
  have h1 := rgN h hn
  have h2 := slot_low hF hl hi
  omega

theorem rtQ (hF : HostFacts G C) (B : Nat) : RtPre (wrt B) stackX σQ (mQ ws G C) := by
  obtain ⟨⟨s1, s2, s3⟩, -, -, -, -, hgo⟩ := rtL hF
  refine ⟨⟨s1, s2, fun i hi ↦ dQ_of_some (s3 i hi)⟩, ⟨_, (heapQ hF).1⟩, (heapQ hF).2.1, fun p hp ho ↦ ?_, (heapQ hF).2.2, hgo⟩
  have h1 := stack_atQ hp
  have h2 := (Two.own2 (own_sub (own_subQ ho))).1
  omega

omit [Host] [End] in
/-- A slice without elements. -/
theorem slice_nil {α : Type} {elem : DataMem → BitVec 64 → α → Prop} {d : DataMem} : ProverAsm.Statement.SliceAt 48 8 elem d 8 [] :=
  ⟨by decide, by decide, (by decide : 8 + 48 * 0 ≤ 2 ^ 64), fun i h ↦ absurd h (Nat.not_lt_zero _)⟩

/-- **The memory with the first words `ws` holds the program in the layout `L`**, in the blocks `bl`, some of the six. -/
structure Shaped (L : CallShape) (ws : List Nat) (bl : List HeapBlock) : Prop where
  head : HeadOk ws
  prog : ∀ d, HasProgram ws d → (@callRepr L).programAt d (BitVec.ofNat 64 progAt) wProgram bl
  sub : ∀ b ∈ bl, b ∈ callerBlocks

omit [Host] [End] in
theorem shaped_caller : Shaped callerShape progWords callerBlocks := ⟨headOk.1, fun _ ↦ caller_program, fun _ h ↦ h⟩

omit [Host] [End] in
theorem shaped_shim : Shaped shimShape shimWords shimBlocks := ⟨headOk.2, fun _ ↦ shim_program, by decide⟩

variable {L : CallShape} {bl : List HeapBlock}

/-- **`cpu::prove`'s precondition.** -/
theorem preQ (hP : Shaped L ws bl) (hF : HostFacts G C) (B : Nat) :
    ProverX64V3Clmul.Shim.CpuProvePreGot (@callRepr L) (wrt B) stackX σQ wInput wProgram bl wInput.rho (mQ ws G C) := by
  have no_own : ∀ {q : BitVec 64}, 0x20000000 ≤ q.toNat → ¬ σQ.own q := fun h ho ↦ by
    have := (Two.own2 (own_sub (own_subQ ho))).1
    omega
  refine ⟨rtQ hF B, ⟨show (0x40000008#64).toNat % 16 = 8 by decide, rfl⟩, hP.prog _ has_program, fun b hb ↦ live_blocks (hP.sub b hb), fun b hb i hi hs ↦ ?_, slice_nil,
    ⟨[], fun _ _ ↦ slice_nil, fun _ h ↦ absurd h List.not_mem_nil⟩, rfl, fun j hj ↦ ?_, rfl, fun o ho ↦ ?_,
    ⟨got_objects hF (A := 0x28000500) (by decide) (by decide), got_objects hF (A := 0x28000400) (by decide) (by decide)⟩, show (0x40000008#64).toNat % 16 = 8 by decide⟩
  · have h1 := stack_atQ hs
    have hn : b.2 < 2 ^ 64 := by
      have := ((heapQ (ws := ws) hF).2.1.2.2 b (live_blocks (hP.sub b hb))).2.2.2.1
      omega
    have h2 := block_at (hP.sub b hb) (inRange_add hi)
    omega
  · -- the public input is `0`
    have hz : ∀ j < 6, (ProverAsm.Statement.publicInputWords wInput.input).getD j 0 = 0 := by decide +kernel
    rw [hz j hj]
    have h0 : ProverAsm.Runtime.WordAt (dQ ws 0x101008C0 G C) (BitVec.ofNat 64 0x28000640 + BitVec.ofNat 64 (8 * j)) 8 0 := EntryProve.zero_word fun i hi ↦ by
      have e : (BitVec.ofNat 64 0x28000640 + BitVec.ofNat 64 (8 * j) + BitVec.ofNat 64 i).toNat = 0x28000640 + (8 * j + i) := by
        rw [add_ofNat_add, nat_add (by omega)]
      rw [dQ_get, e, ite_eq_left (by omega)]
      unfold byteQ
      rw [e, ite_eq_right (by omega), ite_eq_right (by unfold newHeap; omega), ite_eq_left (by unfold progAt; omega), List.getD_eq_default _ _ (by
        rw [prog_length hP.head]
        unfold progAt
        omega)]
    exact h0.2
  · have key : ∃ A, o.1 = BitVec.ofNat 64 A ∧ 0x28000400 ≤ A ∧ A + o.2 ≤ 0x28000670 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl | rfl
      · exact ⟨0x28000500, rfl, by decide, (by decide : 0x28000500 + 296 ≤ 0x28000670)⟩
      · exact ⟨0x28000400, rfl, by decide, (by decide : 0x28000400 + 216 ≤ 0x28000670)⟩
      · exact ⟨0x28000640, rfl, by decide, (by decide : 0x28000640 + 48 ≤ 0x28000670)⟩
    obtain ⟨A, e, h1, h2⟩ := key
    rw [e]
    refine ⟨dQ_mapped (by omega), by unfold NoWrap; rw [nat_ofNat (by omega)]; omega, fun i hi ↦ ⟨no_own (by rw [nat_add (by omega)]; omega), fun hs ↦ ?_⟩⟩
    have := stack_atQ hs
    rw [nat_add (by omega)] at this
    omega

end

-- other modules have instances of `Labels` too
attribute [local instance high] instLabelsOfHost

section
variable [Host] {ws : List Nat} {G C : Label → Nat} [End] {L : CallShape} {bl : List HeapBlock}

/-! ## The image -/

/-- **The image at the call.** -/
theorem callImageQ (hF : HostFacts G C) (hX : InWindows) : CallImage entryImage σQ tbP (C scratchDtpoffLabel) stackX 0 (fun _ ↦ False) 0 0 (mQ ws G C) := by
  have L := callImageL hF hX
  have H := imageL hF hX
  have far : ∀ {r q}, r ∈ (entryImage.fixed ++ entryImage.writable) ++ entryImage.cells tbP → InRange r.1 r.2 q → (dQ ws 0x101008C0 G C).get? q = (dL G C).get? q := fun hr hq ↦
    dQ_far (((H _ hr).2 _ hq).1.imp_right And.left)
  have off : ∀ r ∈ (entryImage.fixed ++ entryImage.writable) ++ entryImage.cells tbP, Mapped (dQ ws 0x101008C0 G C) r.1 r.2 ∧
      ∀ q, InRange r.1 r.2 q → OffRun σQ stackX 0 (fun _ ↦ False) 0 0 (mQ ws G C) q := fun r hr ↦ by
    obtain ⟨h1, h2⟩ := H r hr
    refine ⟨fun i hi ↦ dQ_of_some (h1 i hi), fun q hq ↦ ?_⟩
    obtain ⟨k1, k2, k3⟩ := h2 q hq
    refine ⟨fun ho ↦ k2 (own_subQ ho), fun b hb hx ↦ ?_, ?_⟩
    · have := live_atQ hb hx
      omega
    · rintro (hc | hc | hc | hc)
      · exact hc
      · have := object_at (ws := ws) (G := G) (C := C) (o := (0x28000400#64, 216)) (List.mem_cons_of_mem _ List.mem_cons_self) (Nat.lt_of_lt_of_le (show (q - 0x28000400#64).toNat < 32 from hc) (by decide : 32 ≤ 216))
        omega
      · exact absurd hc (Nat.not_lt_zero _)
      · have := stack_atQ hc
        omega
  have slot : ∀ {l v}, l ∈ EntryProve.slotLabels → ProverAsm.Runtime.WordAt (dL G C) (gotAddr l) 8 v → ProverAsm.Runtime.WordAt (dQ ws 0x101008C0 G C) (gotAddr l) 8 v := fun {l v} hl h ↦
    h.of_agree fun i hi ↦ dQ_far (.inl (by
      obtain ⟨e, h1, h2⟩ := hF.slot l hl
      rw [e, nat_add (by omega)]
      omega))
  exact {
    link := L.link
    file := L.file.of_same fun r hr q hq ↦ far (List.mem_append_left _ (List.mem_append_left _ hr)) hq
    loader := {
      got := fun l hl ↦ slot (List.mem_append_left _ (List.mem_append_left _ ((List.append_nil proveImageAll.got) ▸ hl))) (L.loader.got l hl)
      weak := fun l hl ↦ .inl (slot (List.mem_append_left _ (List.mem_append_right _ ((List.append_nil proveImageAll.weak) ▸ hl)))
        (slotL hF (List.mem_append_left _ (List.mem_append_right _ ((List.append_nil proveImageAll.weak) ▸ hl)))))
      tls := fun l hl ↦ (L.loader.tls l hl).of_agree fun i hi ↦ far (r := (addrOf l, 16)) (List.mem_append_left _ (List.mem_append_left _ (tls_fixed hl))) (by
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ProverAsm.Runtime.add_ofNat_add]
        exact ProverAsm.Runtime.inRange_add (by omega))
      scratch := L.loader.scratch
      cxa := L.loader.cxa }
    held := {
      held := fun r hr ↦ off r (List.mem_append_left _ hr)
      cells := fun r hr ↦ off r (List.mem_append_right _ hr)
      cellsNoWrap := L.held.cellsNoWrap
      cellsGot := L.held.cellsGot
      cellsOff := L.held.cellsOff
      cellsApart := L.held.cellsApart } }

/-- The precondition with the blocks of the witness's vectors named: none. -/
theorem preOwnedQ (hP : Shaped L ws bl) (hF : HostFacts G C) (B : Nat) :
    ProverX64V3Clmul.Shim.CpuProvePreGot (@owned L []) (wrt B) stackX σQ wInput wProgram bl wInput.rho (mQ ws G C) := by
  obtain ⟨h1, h2, h3, h4, h5, -, -, h6⟩ := preQ hP hF B
  exact ⟨h1, h2, h3, h4, h5, slice_nil, ⟨[], fun _ _ ↦ slice_nil, fun _ h ↦ absurd h List.not_mem_nil⟩, h6⟩

/-! ## The shared memory -/

/-- The shared memory. -/
@[expose] def sharedQ (G C : Label → Nat) : BitVec 64 → Prop := sharedMem tbP (memL G C) none

/-- The addresses of the shared memory. -/
theorem shared_at (hF : HostFacts G C) (hT : ThreadFacts C) (hX : InWindows) {p : BitVec 64} (h : sharedQ G C p) :
    p.toNat < 0x101004E0 ∨ (0x30000000 ≤ p.toNat ∧ p.toNat < 0x300000A0) := by
  rcases h with (h | h) | h
  · exact keptByte_at hF hT (.inl h)
  · obtain ⟨r, hr, hq⟩ := stat_image h
    have hr : r ∈ (entryImage.fixed ++ entryImage.writable) ++ entryImage.cells tbP := (List.mem_append.1 hr).elim
      (fun hr ↦ List.mem_append_left _ (List.mem_append_right _ (proveAll_sub_entry.writable hr))) fun hr ↦ List.mem_append_right _ (proveAll_sub_entry.cells tbP hr)
    have := ((imageL hF hX r hr).2 p hq).1
    omega
  · exact keptByte_at hF hT (.inr h)

/-- The bytes that the call holds: the shared memory, and the live blocks with a byte of it. -/
theorem held_atQ (hF : HostFacts G C) (hT : ThreadFacts C) (hX : InWindows) {q : BitVec 64} (h : HeldMem σQ (sharedQ G C) q) :
    q.toNat < 0x101004E0 ∨ (0x30000000 ≤ q.toNat ∧ q.toNat < 0x300000A0) := by
  rcases h with h | ⟨b, hb, ⟨p, hp, hin⟩, hq⟩
  · exact shared_at hF hT hX h
  · have h1 := shared_at hF hT hX hp
    rcases live_casesQ hb with hb | hb
    · have := block_at hb hin
      omega
    · rcases live_atL hb hq with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl⟩
      · omega
      · omega
      · have := (input_iff p).2 hin
        unfold inputR at this
        omega

/-- No block of the program has a byte of it. -/
theorem blocks_off (hF : HostFacts G C) (hT : ThreadFacts C) (hX : InWindows) {b : HeapBlock} (hb : b ∈ callerBlocks) : ¬ Meets (sharedQ G C) b := fun ⟨p, hp, hin⟩ ↦ by
  have h1 := shared_at hF hT hX hp
  have h2 := block_at hb hin
  omega

/-- **The shared state at the call**: that of `LaterCall`, after the caller has made its program. -/
theorem sharedStateQ (hF : HostFacts G C) (hT : ThreadFacts C) (hX : InWindows) :
    (readyVocab tbP (tbP + addrOf workerIdDtpoffLabel) (C scratchDtpoffLabel) σQ (mQ ws G C)).Sh.At σQ (mQ ws G C).dmem (sharedQ G C) := by
  have h0 : (readyVocab tbP cellW (C scratchDtpoffLabel) σL (mL G C)).Sh.At σL (mL G C).dmem (sharedQ G C) :=
    readyVocab_entry ((callImageL hF hX).of_sub proveAll_sub_entry) (ReadyCall.first (readyL hF hT) (mem_safeL hF hT) (dlogL hF)) (mem_safeL hF hT)
      (fun p hp ↦ dL_some (by have := mem_atL hF hT hp; omega)) (apartL hF) (heapL hF).2.2 rfl
  refine vocab_restart ((readyVocab tbP cellW (C scratchDtpoffLabel) σL (mL G C)).Sh.step h0 ⟨rfl, rfl⟩ (heapQ hF).2.1 (fun p hp ↦ ?_)
    (fun p hp ho ↦ ((readyVocab tbP cellW (C scratchDtpoffLabel) σL (mL G C)).Sh.off h0 p hp).2.1 (own_subQ ho)) (fun b hb _ ↦ live_oldQ hb)
    fun b hb ↦ (live_casesQ hb).elim (fun hb ↦ .inr (blocks_off hF hT hX hb)) .inl)
  have h1 := shared_at hF hT hX hp
  have h2 := ((readyVocab tbP cellW (C scratchDtpoffLabel) σL (mL G C)).Sh.off h0 p hp).2.1
  refine dQ_old (fun hb ↦ h2 ?_) (by unfold newHeap; omega) (by unfold progAt; omega)
  -- the bump word is the runtime's
  have e : p = bumpW + BitVec.ofNat 64 (p.toNat - 0x10000000) := BitVec.eq_of_toNat_eq (by
    rw [show bumpW = BitVec.ofNat 64 0x10000000 from rfl, nat_add (by omega)]
    omega)
  rw [e]
  exact (heapL hF).1.ownBump _ (by omega)

/-- **No byte that the image fixes is held.** -/
theorem fixed_offQ (hF : HostFacts G C) (hT : ThreadFacts C) (hX : InWindows) {r : BitVec 64 × Nat} (hr : r ∈ entryImage.fixed) {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    ¬ callMine stackX (mQ ws G C) q ∧ ¬ HeldMem σQ (sharedQ G C) q := by
  have L := callImageL hF hX
  have hlt := region_lt hF hX (List.mem_append_left _ hr) hq
  have wr : ¬ InRegions (proveImageAll.writable ++ proveImageAll.cells tbP) q := fun ⟨w, hw, h⟩ ↦ (List.mem_append.1 hw).elim
    (fun hw ↦ L.link.off r hr w (proveAll_sub_entry.writable hw) q hq h) fun hw ↦ L.held.cellsOff r (List.mem_append_left _ hr) w (proveAll_sub_entry.cells tbP hw) q hq h
  refine ⟨fun h ↦ by have := mine_at h; omega, ?_⟩
  rintro (((h | h) | h) | ⟨b, hb, -, h⟩)
  · have := mem_atL hF hT h
    omega
  · exact wr (stat_image h)
  · rcases table_facts (tb := tbP) (m := mL G C) (dlogL hF) h with h | ⟨b, hb, h⟩
    · exact wr h
    · have := live_atL hb h
      omega
  · have := live_atQ hb h
    omega

theorem inputsOwnedQ (hP : Shaped L ws bl) (hF : HostFacts G C) (hT : ThreadFacts C) (hX : InWindows) :
    InputsOff (@owned L []) (sharedQ G C) (fun _ ↦ False) stackX σQ wProgram bl (mQ ws G C) :=
  ⟨fun b hb ↦ blocks_off hF hT hX (hP.sub b hb), [], fun _ _ ↦ slice_nil, fun _ h ↦ absurd h List.not_mem_nil⟩

/-- **`SharedCall`.** -/
theorem sharedCallQ (hP : Shaped L ws bl) (hF : HostFacts G C) (hT : ThreadFacts C) (hX : InWindows) :
    SharedCall (@callRepr L) tbP (tbP + addrOf workerIdDtpoffLabel) (C scratchDtpoffLabel) σQ (mQ ws G C) (sharedQ G C) stackX σQ wProgram bl (mQ ws G C) where
  shared := ⟨sharedStateQ hF hT hX, fun p hp ↦ by
    have h := held_atQ hF hT hX hp
    exact ⟨fun hs ↦ by have := stack_atQ hs; omega, fun o ho hx ↦ by have := object_at ho hx; omega⟩⟩
  inputs := ⟨fun b hb ↦ blocks_off hF hT hX (hP.sub b hb), [], fun _ _ ↦ slice_nil, fun _ h ↦ absurd h List.not_mem_nil⟩
  hole := fun p hp ↦ by
    have hp : 2 ^ 62 ≤ p.toNat := hp.1
    show ((dQ ws 0x101008C0 G C).get? p).isNone = true
    rw [dQ_get, ite_eq_right (by omega)]
    rfl
  image := (callImageQ hF hX).of_sub proveAll_sub_entry
  off := fun q h ⟨r, hr, hq⟩ ↦ by
    obtain ⟨h1, h2⟩ := fixed_offQ hF hT hX (proveAll_sub_entry.fixed hr) hq
    exact h.elim h1 h2
  live := fun q h b hb hx ↦ by
    have h1 := mine_at h
    have h2 := live_atQ hb hx
    omega

/-- A word of a static object is as in `LaterCall`. -/
theorem static_wordQ (hF : HostFacts G C) {s : Label × Nat} (hs : s ∈ proveImageAll.statics) {i : Nat} (hi : i < s.2) :
    (dQ ws 0x101008C0 G C).get? (addrOf s.1 + BitVec.ofNat 64 i) = (dL G C).get? (addrOf s.1 + BitVec.ofNat 64 i) := dQ_far (.inl (by
  have h1 := WarmProve.static_rg hF hs (inRange_add hi)
  have h2 := WarmProve.static_at hF hs
  omega))

/-- **`ProgramCall` at the state `mQ`**, for the program in the layout `L`, on each host with these addresses and the placed code. -/
theorem programCallQ (hP : Shaped L ws bl) (hF : HostFacts G C) (hT : ThreadFacts C) (hX : InWindows) (hl : ListPlaced) (B : Nat) :
    @ProgramCall L _ (wrt B) stackX σQ wInput wProgram bl tbP (C scratchDtpoffLabel) (sharedQ G C) (mQ ws G C) where
  pre := preQ hP hF B
  shared := sharedCallQ hP hF hT hX
  apart := {
    res := .inl (by decide : (0x28000400#64).toNat + 216 ≤ (0x28000500#64).toNat)
    blocks := fun b hb q hq hx ↦ by
      have h1 := block_at (hP.sub b hb) hq
      have h2 := object_at (ws := ws) (G := G) (C := C) (o := (0x28000400#64, 216)) (List.mem_cons_of_mem _ List.mem_cons_self) hx
      omega
    pub := .inr (by decide : (0x28000400#64).toNat + 216 ≤ (0x28000640#64).toNat)
    pubRes := .inr (by decide : (0x28000500#64).toNat + 296 ≤ (0x28000640#64).toNat)
    pubGot := got_objects hF (A := 0x28000640) (by decide) (by decide) }
  loaded := by
    refine .of_callImage (((callImageQ hF hX).of_sub (prove_sub_all.trans proveAll_sub_entry)).exec
      (ObjectsAt.of_callImage (callImageQ hF hX) (prove_sub_all.trans proveAll_sub_entry) execOnly_sub_entry)) (fun q hq hz ↦ ?_) (sharedCallQ hP hF hT hX).hole (exec_link hF)
      (execCode_of_listPlaced hl).2.2
    obtain ⟨r, hr, hin⟩ := hq
    have hr : r ∈ proveImage.fixed ∨ r ∈ execOnly.readOnly := by
      simp only [execImage, Image.fixed, Image.readOnly, Image.loaderWords, Image.add, ProverAsm.Statement.tableRegions, List.map_append, List.mem_append] at hr ⊢
      simp only [execOnly, List.map_nil, List.not_mem_nil, or_false, false_or] at hr ⊢
      tauto
    have hr : r ∈ entryImage.fixed := hr.elim (fun hr ↦ proveAll_sub_entry.fixed (prove_sub_all.fixed hr)) fun hr ↦ List.mem_append_left _ (execOnly_sub_entry.readOnly hr)
    obtain ⟨h1, h2⟩ := fixed_offQ hF hT hX hr hin
    exact hz.elim h1 h2
  tables := by
    refine ((gPow_once (bp := 0x10100750) hF).of_agree (d' := (mQ ws G C).dmem) fun i hi ↦ ?_).2
    rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, ProverAsm.Runtime.add_ofNat_add]
    exact static_wordQ hF (s := (gPowTablesLabel, 56)) (by decide +kernel) (by omega)

/-- **The pool is set up there, with two threads.** -/
theorem poolQ (hF : HostFacts G C) (hT : ThreadFacts C) : TopologyAt 2 (mQ ws G C).dmem ∧ ¬ PoolUninit (mQ ws G C).dmem := by
  have T : TopologyAt 2 (dL G C) := ProverX64V3Clmul.Runtime.TopologyAt.of_agree (WarmProve.topology_at hF) fun i hi ↦
    dL_static hF (s := (topologyLabel, 24)) (by decide +kernel) (by decide +kernel) (ProverAsm.Runtime.inRange_add (Nat.lt_of_lt_of_le hi (by decide)))
  refine ⟨ProverX64V3Clmul.Runtime.TopologyAt.of_agree T fun i hi ↦ static_wordQ hF (s := (topologyLabel, 24)) (by decide +kernel) (Nat.lt_of_lt_of_le hi (by decide)), fun h ↦ ?_⟩
  have h : PoolUninit (dL G C) := h.of_agree fun i hi ↦ by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ProverAsm.Runtime.add_ofNat_add]
    exact (static_wordQ hF (s := (poolLabel, 16)) (by decide +kernel) (by omega)).symm
  have h0 := (poolL hF hT).1.2.1 (by decide)
  exact absurd (h.2.symm.trans h0.pool.2.1.2) (by decide)

end

/-! ## One host with all premises -/

/-- **The premises of the theorems from a call of `cpu::prove` whose `Program` has the layout `L`** (for a Rust caller, package `prover_end`: `each_execution_from_caller`, `warm_execution_from_caller`, `publication_own_caller`,
`executor_at_caller`), but the execution: the placed code, the linked file, the library and the stacks, the state at the call, and the input. The first asks the fields up to `valid`.
`Lw`: the blocks that the witness's vectors own. -/
structure CallPremises (L : CallShape) [Host] (rt : Runtime) (T Sw k cd : Nat) (σ : RtState) (x : ProverAsm.Statement.Input) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock)
    (tb : BitVec 64) (off : Nat) (H : BitVec 64 → Prop) (m : MachineData) (Lw : List HeapBlock) : Prop where
  list : ListPlaced
  more : MorePlaced
  prove : NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProve.code k
  execution : NativeRustcX64.Placed ProverX64V3Clmul.Prove.CpuProveExecution.code cd
  link : BuildRunLink
  secs : ∃ szs secs p q v, LayoutSecs szs secs p q v
  runtime : RuntimeContracts rt rt.budget Sw tb (tb + addrOf workerIdDtpoffLabel) off
  df : ProverX64V3Clmul.DispKit.LibDf rt rt.budget tb off
  getenv : GetenvDbgProfSpec rt rt.budget
  stack : max (rt.budget + 128448) (2 * rt.budget + 9936) ≤ T
  worker : rt.budget + 51888 ≤ Sw
  call : @ProgramCall L _ rt T σ x program bl tb off H m
  ofInput : ProverX64V3Clmul.Shim.ProgramOf x program
  spelled : ProverX64V3Clmul.Shim.Spelled x
  valid : ProverAsm.Statement.ValidInput x
  rate : 1 ≤ x.rho ∧ x.rho ≤ 4
  halts : ∃ ex, LeanVM.Prover.Exec.execute x.prog x.input x.adv = .ok ex
  reads : ProverAsm.Model.Segments.eventsFit x.adv = true
  warm : ¬ PoolUninit m.dmem
  preOwned : ProverX64V3Clmul.Shim.CpuProvePreGot (@owned L Lw) rt T σ x program bl x.rho m
  inputsOwned : InputsOff (@owned L Lw) H (fun _ ↦ False) T σ program bl m
  blocksLive : ∀ c ∈ Lw, c ∈ σ.live
  noLib : ∀ a, ¬ Host.library.entry a
  thread : Host.tp = ProverAsm.Runtime.LibcWitness.modelTp
  base : m.fsBase = Host.tp

/-- **For a Rust caller.** -/
abbrev CallerPremises [Host] (rt : Runtime) (T Sw k cd : Nat) (σ : RtState) (x : ProverAsm.Statement.Input) (program : ProverAsm.Model.Shim.Program) (bl : List HeapBlock)
    (tb : BitVec 64) (off : Nat) (H : BitVec 64 → Prop) (m : MachineData) (Lw : List HeapBlock) : Prop := CallPremises callerShape rt T Sw k cd σ x program bl tb off H m Lw

/-- **The program is one that the C entry's `start` can make of the input.** -/
theorem CallPremises.made {L : CallShape} [Host] {rt : Runtime} {T Sw k cd : Nat} {σ : RtState} {x : ProverAsm.Statement.Input} {program : ProverAsm.Model.Shim.Program} {bl : List HeapBlock}
    {tb : BitVec 64} {off : Nat} {H : BitVec 64 → Prop} {m : MachineData} {Lw : List HeapBlock} (P : CallPremises L rt T Sw k cd σ x program bl tb off H m Lw) :
    ProverX64V3Clmul.Shim.StartProgram x program := (ProverX64V3Clmul.Shim.startProgram_iff P.valid).2 ⟨P.spelled, P.ofInput⟩

open ProverAsm.Witness.PlaceCells in
private theorem warm_in2 : (∀ c ∈ warmLocals, (c.1, startOf Place.All.cellsAt c.1) ∈ Place.All.cellsAt ∧ startOf Place.All.cellsAt c.1 + c.2 ≤ 152) ∧
    ∀ a ∈ warmLocals, ∀ b ∈ warmLocals, a ≠ b → startOf Place.All.cellsAt a.1 + a.2 ≤ startOf Place.All.cellsAt b.1 ∨ startOf Place.All.cellsAt b.1 + b.2 ≤ startOf Place.All.cellsAt a.1 := by
  constructor <;> decide +kernel

section
open ProverAsm.Witness.ColdLib ProverAsm.Witness.CallHost ProverAsm.Witness.PlaceCells

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **The premises hold on `ColdLib.host2`**, for each layout `L` in which the memory with the first words `ws` holds the program: the pool set up with two threads, and 1312 bytes for the
runtime. -/
theorem call_premises [End] {L : CallShape} {ws : List Nat} {bl : List HeapBlock} (hP : Shaped L ws bl) : ∃ k cd Sw : Nat,
    CallPremises L (wrt 1312) stackX Sw k cd σQ wInput wProgram bl tbP (startOf Place.All.cellsAt scratchDtpoffLabel) (sharedQ Place.All.slotOf (startOf Place.All.cellsAt))
      (mQ ws Place.All.slotOf (startOf Place.All.cellsAt)) [] ∧ TopologyAt 2 (mQ ws Place.All.slotOf (startOf Place.All.cellsAt)).dmem := by
  obtain ⟨_, _, B, Sw, -, hB, hSw, -, hR, -⟩ := cold_holds (Sl := 0) (lib := 0) (by decide) (startOf Place.All.cellsAt scratchDtpoffLabel)
  obtain rfl : B = 1312 := hB
  have hX : InWindows := fun l hl ↦ windows2 l hl
  have hT : ThreadFacts (startOf Place.All.cellsAt) := ⟨fun l hl ↦ ⟨cells2 (warm_in2.1 l hl).1, (warm_in2.1 l hl).2⟩, warm_in2.2⟩
  obtain ⟨k, hk⟩ := PlacedLists.proveFns_of (fun _ h ↦ placed2 h) (ProverX64V3Clmul.Prove.CpuProve.entryLabel, _) (List.mem_of_getElem? (i := 0) rfl)
  obtain ⟨cd, hcd⟩ := execution2
  obtain ⟨p1, p2⟩ := poolQ (ws := ws) hostFacts2 hT
  exact ⟨k, cd, Sw, {
      list := list2
      more := more2
      prove := hk
      execution := hcd
      link := build_run_link hostFacts2 windows2
      secs := layout_secs hostFacts2
      runtime := hR
      df := .of_contracts dfKept2 hR
      getenv := getenv2 _ _
      stack := by decide
      worker := hSw
      call := programCallQ hP hostFacts2 hT hX list2 1312
      ofInput := program_of
      spelled := spelled
      valid := CallInput.valid_input
      rate := CallInput.rate_ok
      halts := CallInput.executes
      reads := by decide
      warm := p2
      preOwned := preOwnedQ hP hostFacts2 1312
      inputsOwned := inputsOwnedQ hP hostFacts2 hT hX
      blocksLive := fun _ h ↦ absurd h List.not_mem_nil
      noLib := fun _ h ↦ h
      thread := rfl
      base := rfl }, p1⟩

/-- **All premises of the theorem on a Rust caller's call hold together**, with no premise: for a program with a function range and a source line, that is the input's; the pool set up
with two threads; the statement's executor halts on the input. What this does not show is in the module's text. -/
theorem programCall_witness : ∃ (_ : Host) (rt : Runtime) (T Sw k cd : Nat) (σ : RtState) (x : ProverAsm.Statement.Input) (program : ProverAsm.Model.Shim.Program)
    (bl : List HeapBlock) (tb : BitVec 64) (off : Nat) (H : BitVec 64 → Prop) (m : MachineData) (Lw : List HeapBlock), CallerPremises rt T Sw k cd σ x program bl tb off H m Lw ∧
      TopologyAt 2 m.dmem ∧ (∀ a, ¬ Host.library.entry a) ∧ m.fsBase = Host.tp := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨k, cd, Sw, h1, h2⟩ := call_premises shaped_caller
  exact ⟨host2, _, _, Sw, k, cd, _, _, _, _, _, _, _, _, _, h1, h2, fun _ h ↦ False.elim h, rfl⟩

/-- **The same premises hold together at the C entry's call of `cpu::prove`** (`shimShape`): the program has no function and no source line. The state is not shown to be one that a run of the
C entry reaches. -/
theorem shimCall_witness : ∃ (_ : Host) (rt : Runtime) (T Sw k cd : Nat) (σ : RtState) (x : ProverAsm.Statement.Input) (program : ProverAsm.Model.Shim.Program)
    (bl : List HeapBlock) (tb : BitVec 64) (off : Nat) (H : BitVec 64 → Prop) (m : MachineData) (Lw : List HeapBlock), CallPremises shimShape rt T Sw k cd σ x program bl tb off H m Lw ∧
      TopologyAt 2 m.dmem := by
  obtain ⟨_⟩ := WarmProve.end_exists
  obtain ⟨k, cd, Sw, h⟩ := call_premises shaped_shim
  exact ⟨host2, _, _, Sw, k, cd, _, _, _, _, _, _, _, _, _, h⟩

end

end

#guard_axioms caller_program
#guard_axioms heapQ
#guard_axioms programCallQ
#guard_axioms programCall_witness
#guard_axioms shimCall_witness

end ProverAsm.Witness.CallerCall
