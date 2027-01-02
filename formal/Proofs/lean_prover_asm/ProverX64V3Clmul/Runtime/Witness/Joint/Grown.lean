module

public import ProverX64V3Clmul.Runtime.Witness.Joint.WarmState
public import ProverX64V3Clmul.Runtime.Witness.Joint.States.BusCalls
import ProverAsm.Contract.Prove.ReadyState
import ProverX64V3Clmul.Runtime.Join
import ProverX64V3Clmul.Runtime.OwnFrame
import ProverX64V3Clmul.Runtime.Publish
import ProverAsm.Runtime.LibcWitness.DispatchRoom
import ProverAsm.Heavy

/-!
# A call with two threads on the model's heap: the clauses that the contracts of the bus share (x86-64)

A state with two threads and a ready pool (`FillTwo.lean`'s: that of a later call of the prover), in which a call's arguments are

- blocks that the model library hands out after the later call's (`sizes`, `granted`): so they are live, with the headers that the library's `free` reads, and the runtime is the model library's (`wrt`);
- objects at `0x100000` to `0x400000`, in the caller's frames.

RSP is at `0x800008`, with at most `0x400000` bytes of stack. `es` has the bytes of the arguments. They are functions, and no check evaluates them.

The runtime is `holeLib` (`States/BusCalls.lean`), which owns the hole too: `held σ` is the heap's state `σ` with the hole.

`Ok` has what the clauses need of a byte: it is data memory, off the stack, the runtime, the GOT slots, the scratches, and off what a dispatch reads and the pool's threads write. Each byte of an argument (`arg_ok`),
of the dispatcher's `IN_TASK` (`task_ok`) and of an object that the program only reads (`fix_ok`) is so. The clauses follow: `rt`, `ready`, `regions`, `regionsRo`, `rodata`, `scratch`, `shared`, `tables`, `vtables`.

The host is the model of a process with two threads, where the one library is code (`LibcWitness/Two.lean`): the second thread and the ready pool are in the runtime's state, and that thread has not started. The
contracts of one thread and the library of the threads' model are not joined here. The library is not glibc, and nothing here uses where its code stands.
-/

namespace ProverAsm.Witness.Grown

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness hiding pl off
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE own2)
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.EntryProve ProverAsm.Witness.ImageWindows
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Witness.Commit (Ent storeAll LayOk holdsAt_storeAll get?_storeAll_out)
open ProverAsm.Witness.LayoutBuild (inRange_bound)
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverAsm.Witness.WarmProve (ThreadFacts scW cellW)
open ProverAsm.Witness.LaterCall (σL own_sub)
open ProverAsm.Witness.ColdFill
open ProverAsm.Witness.WriterStart (low_of ownK image_where)
open ProverX64V3Clmul.Runtime.Witness.Joint (Granted granted blocksAt nexts)
open ProverAsm.Witness.States (holeLib)
open XmssAsm.Witness (HoldsAt)

/-- The bump value of the later call's heap. -/
local notation "hpB" => (0x10100750 : Nat)

@[expose] public section

/-- **The arguments of a call**: the sizes `ns` of its heap blocks, and its bytes `es`, each region in the caller's frames or at the start of a block. -/
structure Args (ns : List Nat) (es : List Ent) : Prop where
  pos : ∀ n ∈ ns, 0 < n
  room : nexts hpB ns ≤ 0x1fffff00
  len : ∀ e ∈ es, e.2.2.length = e.2.1
  lay : LayOk (es.map fun e ↦ (e.1, e.2.1))
  place : ∀ e ∈ es, (0x100000 ≤ e.1.toNat ∧ e.1.toNat + e.2.1 ≤ 0x400000) ∨ ∃ b ∈ blocksAt hpB ns, e.1 = b.1 ∧ e.2.1 ≤ b.2

/-- The memory: the arguments' bytes over the heap's `d`. Irreducible, so that no check evaluates its bytes. -/
@[irreducible] def mem (d : DataMem) (es : List Ent) : DataMem := storeAll d es

/-- A region of the call's arguments. -/
def Arg (ns : List Nat) (r : BitVec 64 × Nat) : Prop :=
  0 < r.2 ∧ ((0x100000 ≤ r.1.toNat ∧ r.1.toNat + r.2 ≤ 0x400000) ∨ r ∈ blocksAt hpB ns)

/-- The dispatcher's `IN_TASK`. -/
abbrev itR [Kraken.Labels] [End] : BitVec 64 × Nat := (tbE 0 + addrOf inTaskDtpoffLabel, 1)

/-- A nonempty object that the program only reads. -/
def Fix [Kraken.Labels] (r : BitVec 64 × Nat) : Prop := 0 < r.2 ∧ r ∈ proveImageAll.fixed

/-- **The heap after the call's blocks.** -/
abbrev Heap [Host] [End] (G C : Label → Nat) (σ : RtState) (d : DataMem) (ns : List Nat) : Prop := Granted σL σ (dT G C) d (nexts hpB ns) (blocksAt hpB ns)

/-- The runtime's state: the heap's with the hole. -/
abbrev held (σ : RtState) : RtState := σ.addOwn InHole

/-- What the clauses need of a byte. -/
structure Ok [Host] [End] (C : Label → Nat) (S : Nat) (σ : RtState) (m : MachineData) (q : BitVec 64) : Prop where
  mapped : (m.dmem.get? q).isSome
  stack : ¬ scratchRet m S q
  own : ¬ (held σ).own q
  got : GotApart q 1
  regs : ¬ InRegions ((scW C).regions 2) q
  work : ¬ (DispatchReads pE wE 2 cellW m.dmem q ∨ WorkerMem (held σ) wE 2 tbE m.dmem q)

end

public section

/-! ## Regions -/

theorem apart_of {a a' : BitVec 64} {n n' : Nat} (h : NoWrap a n) (h' : NoWrap a' n') (hp : 0 < n) (hp' : 0 < n') (hd : ∀ q, InRange a n q → ¬ InRange a' n' q) : Apart a n a' n' := by
  unfold NoWrap at h h'
  unfold Apart
  by_contra hx
  by_cases hl : a.toNat ≤ a'.toNat
  · exact hd a' ((NativeRustcX64.Sym.inRange_iff h).2 (by omega)) ((NativeRustcX64.Sym.inRange_iff h').2 (by omega))
  · exact hd a ((NativeRustcX64.Sym.inRange_iff h).2 (by omega)) ((NativeRustcX64.Sym.inRange_iff h').2 (by omega))

/-- The blocks of `ns`, by address. -/
theorem blocksAt_at : ∀ (ns : List Nat) (h : Nat), nexts h ns ≤ 2 ^ 63 → ∀ b ∈ blocksAt h ns, h + 16 ≤ b.1.toNat ∧ b.1.toNat + b.2 ≤ nexts h ns
  | [], _, _, _, hb => by cases hb
  | n :: ns, h, hn, b, hb => by
    have h1 := ProverX64V3Clmul.Runtime.Witness.Joint.le_nexts ns (bumpNext h n)
    have hn : nexts (bumpNext h n) ns ≤ 2 ^ 63 := hn
    have h2 : h + 16 + n ≤ bumpNext h n := by unfold bumpNext; omega
    show _ ∧ _ ≤ nexts (bumpNext h n) ns
    rcases List.mem_cons.1 hb with rfl | hb
    · dsimp only
      rw [nat_ofNat (by omega)]
      omega
    · have := blocksAt_at ns (bumpNext h n) hn b hb
      omega

section
variable {ns : List Nat} {es : List Ent} {q : BitVec 64} {r : BitVec 64 × Nat}

theorem Args.block (hA : Args ns es) {b : BitVec 64 × Nat} (hb : b ∈ blocksAt hpB ns) : 0x10100760 ≤ b.1.toNat ∧ b.1.toNat + b.2 ≤ 0x1fffff00 := by
  have h1 := hA.room
  have := blocksAt_at ns hpB (by omega) b hb
  omega

theorem Args.wrap (hA : Args ns es) (h : Arg ns r) : NoWrap r.1 r.2 := by
  unfold NoWrap
  rcases h.2 with h | h
  · omega
  · have := hA.block h
    omega

/-- A byte of an argument, by address. -/
theorem Args.byte (hA : Args ns es) (h : Arg ns r) (hq : InRange r.1 r.2 q) :
    (0x100000 ≤ q.toNat ∧ q.toNat < 0x400000) ∨ (0x10100760 ≤ q.toNat ∧ q.toNat < 0x1fffff00) := by
  have hw := hA.wrap h
  have h1 := (NativeRustcX64.Sym.inRange_iff hw).1 hq
  rcases h.2 with h | h
  · omega
  · have := hA.block h
    omega

theorem Args.ent (hA : Args ns es) {e : Ent} (he : e ∈ es) (hq : InRange e.1 e.2.1 q) :
    (0x100000 ≤ q.toNat ∧ q.toNat < 0x400000) ∨ ∃ b ∈ blocksAt hpB ns, InRange b.1 b.2 q := by
  rcases hA.place e he with h | ⟨b, hb, e1, e2⟩
  · have := inRange_bound rfl hq (by omega)
    omega
  · rw [e1] at hq
    exact .inr ⟨b, hb, Nat.lt_of_lt_of_le hq e2⟩

theorem mem_holds (hA : Args ns es) {d : DataMem} {e : Ent} (he : e ∈ es) : HoldsAt (mem d es) e.1 e.2.2 := by
  unfold mem
  exact holdsAt_storeAll es _ hA.len hA.lay e he

theorem mem_out (hA : Args ns es) {d : DataMem} (h : ∀ e ∈ es, ¬ InRange e.1 e.2.1 q) : (mem d es).get? q = d.get? q := by
  unfold mem
  refine get?_storeAll_out q es _ fun e he i hi e' ↦ h e he (e' ▸ ?_)
  rw [hA.len e he] at hi
  exact ProverAsm.Runtime.inRange_add hi

theorem mem_kept (hA : Args ns es) {d : DataMem} : Kept d (mem d es) := fun q hq ↦ by
  by_cases h1 : ∃ e ∈ es, InRange e.1 e.2.1 q
  · obtain ⟨e, he, hq⟩ := h1
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    rw [mem_holds hA he i (by rw [hA.len e he]; exact hi)]
    rfl
  · rw [mem_out hA fun e he hx ↦ h1 ⟨e, he, hx⟩]
    exact hq

end

section
variable [Host] [End] {G C : Label → Nat} {S : Nat} {q : BitVec 64} {σ : RtState} {d : DataMem} {ns : List Nat} {es : List Ent} {m : MachineData} {r : BitVec 64 × Nat}

theorem heap_exists (hF : HostFacts G C) (hA : Args ns es) : ∃ σ d, Heap G C σ d ns := by
  obtain ⟨-, h2, h3⟩ := rtT (B := 0) hF
  exact granted ns σL (dT G C) hpB (WarmState.heapT hF) h2 h3 hA.pos hA.room

/-- **The call's state**: the memory, RSP, the room below it. -/
structure At (G C : Label → Nat) (S : Nat) (σ : RtState) (d : DataMem) (ns : List Nat) (es : List Ent) (m : MachineData) : Prop where
  hF : HostFacts G C
  hT : ThreadFacts C
  args : Args ns es
  heap : Heap G C σ d ns
  dmem : m.dmem = mem d es
  rsp : rspOf m = 0x800008#64
  room : S ≤ 0x400000

variable (h : At G C S σ d ns es m)
include h

theorem At.ownAt (ho : (held σ).own q) : (0x10000000 ≤ q.toNat ∧ q.toNat < 0x20000000) ∨ 2 ^ 62 ≤ q.toNat :=
  Or.imp (fun ho ↦ ownK (h.heap.own q ho)) (·.1) ho

/-- A byte of a block is the later call's runtime's, and no more this one's. -/
theorem At.block_own {b : BitVec 64 × Nat} (hb : b ∈ blocksAt hpB ns) (hq : InRange b.1 b.2 q) : σL.own q ∧ ¬ (held σ).own q := by
  have hw := h.args.block hb
  have hq' := (NativeRustcX64.Sym.inRange_iff (by omega)).1 hq
  refine ⟨?_, Or.rec (fun ho ↦ ?_) fun ho ↦ by have := ho.1; omega⟩
  all_goals obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
  · exact h.heap.from' b hb i hi
  · exact h.heap.apart.1 b ((h.heap.live b).2 (.inl hb)) i hi ho

/-- **Off the arguments and the runtime's bytes the memory is that of the later call.** -/
theorem At.same (hq : q.toNat < 0x100000 ∨ (0x400000 ≤ q.toNat ∧ ¬ σL.own q)) : m.dmem.get? q = (dT G C).get? q := by
  have hn : ¬ σL.own q := hq.elim (fun hq ↦ WarmState.free_own (.inl (by omega))) (·.2)
  rw [h.dmem]
  refine (mem_out h.args fun e he hx ↦ ?_).trans (h.heap.same q hn)
  rcases h.args.ent he hx with h1 | ⟨b, hb, hx⟩
  · omega
  · exact hn (h.block_own hb hx).1

theorem At.ownSame (ho : σ.own q) : m.dmem.get? q = d.get? q := by
  rw [h.dmem]
  refine mem_out h.args fun e he hx ↦ ?_
  have h1 := h.ownAt (.inl ho)
  rcases h.args.ent he hx with h2 | ⟨b, hb, hx⟩
  · omega
  · exact (h.block_own hb hx).2 (.inl ho)

theorem At.some (hq : q.toNat < 0x40001000) : (m.dmem.get? q).isSome := by
  rw [h.dmem]
  exact mem_kept h.args q (h.heap.kept q (dT_some hq))

theorem At.fixSame (hr : r ∈ proveImageAll.fixed) (hq : InRange r.1 r.2 q) : m.dmem.get? q = (dT G C).get? q := by
  rcases image_where h.hF (List.mem_append_left _ hr) hq with h1 | h1
  · exact h.same (.inl (by omega))
  · exact h.same (.inr ⟨by omega, WarmState.free_own (by omega)⟩)

theorem At.holds {e : Ent} (he : e ∈ es) : HoldsAt m.dmem e.1 e.2.2 := by
  rw [h.dmem]
  exact mem_holds h.args he

theorem At.file : FileAt proveImageAll m.dmem := (fileT h.hF).of_same fun _ hr _ hq ↦ h.fixSame hr hq

/-! ## The runtime and the pool -/

theorem At.stackAt (hq : scratchRet m S q) : 0x400008 ≤ q.toNat ∧ q.toNat < 0x800010 := by
  have := h.room
  unfold scratchRet at hq
  rw [h.rsp, show (0x800008#64 : BitVec 64) = BitVec.ofNat 64 0x800008 from rfl, low_of (by omega) (by decide)] at hq
  have := rgN hq (by omega)
  omega

/-- The hole is unmapped. -/
theorem At.hole : HoleUnmapped m.dmem := fun p hp ↦ by
  have hp : 2 ^ 62 ≤ p.toNat := hp.1
  show (m.dmem.get? p).isNone
  rw [h.same (.inr ⟨by omega, WarmState.free_own (by omega)⟩), dT_get, ite_eq_right (by omega)]
  rfl

theorem At.live : LiveApart (held σ) m.dmem := by
  have H := h.heap.apart
  have hm : ∀ b ∈ σ.live, ∀ i < b.2, (m.dmem.get? (b.1 + BitVec.ofNat 64 i)).isSome := fun b hb i hi ↦ by
    rw [h.dmem]
    exact mem_kept h.args _ ((H.2.2 b hb).1 i hi)
  refine ⟨fun b hb i hi ho ↦ ho.elim (H.1 b hb i hi) fun ho ↦ ?_, H.2.1, fun b hb ↦ ⟨hm b hb, (H.2.2 b hb).2⟩⟩
  have h1 := hm b hb i hi
  rw [Option.isNone_iff_eq_none.1 (h.hole _ ho)] at h1
  cases h1

theorem At.rt : RtPre holeLib S (held σ) m := by
  have hS := h.room
  refine ⟨⟨by rw [h.rsp]; exact Nat.le_trans hS (by decide), by rw [h.rsp]; decide, fun i hi ↦ ?_⟩, ⟨σ, rfl, ⟨_, h.heap.inv.frame fun p hp ↦ h.ownSame hp⟩, fun q hq ↦ Option.isNone_iff_eq_none.1 (h.hole q hq)⟩, h.live, fun q hq ho ↦ ?_,
    ⟨fun l hl ↦ ⟨(h.heap.got.1 l hl).1.of_agree fun i hi ↦ ?_, (h.heap.got.1 l hl).2.1, fun i hi ho ↦ ?_⟩, h.heap.got.2⟩, fun l hl i hi hs ↦ ?_⟩
  · have := h.stackAt (ProverAsm.Runtime.inRange_add hi)
    exact h.some (by omega)
  · have := h.stackAt hq
    have := h.ownAt ho
    omega
  · obtain ⟨e, -, h1⟩ := h.hF.slot l (List.mem_append_right _ hl)
    have e' : (gotAddr l + BitVec.ofNat 64 i).toNat = G l + i := by rw [e, nat_add (by omega)]
    rw [h.same (.inl (by omega))]
    exact (h.heap.same _ (WarmState.free_own (.inl (by omega)))).symm
  · obtain ⟨e, -, h1⟩ := h.hF.slot l (List.mem_append_right _ hl)
    have e' : (gotAddr l + BitVec.ofNat 64 i).toNat = G l + i := by rw [e, nat_add (by omega)]
    have := h.ownAt ho
    omega
  · have := h.stackAt hs
    obtain ⟨e, -, h1⟩ := h.hF.slot l (List.mem_append_right _ hl)
    rw [e, nat_add (by omega)] at this
    omega

theorem At.arr : ∀ q, InRange wE (workerBytes * 2) q → m.dmem.get? q = (dT G C).get? q := fun q hq ↦ by
  have := rgN (A := 0x10000310) (n := 48) (Nat.lt_of_lt_of_le hq (by decide)) (by decide)
  exact h.same (.inr ⟨by omega, WarmState.free_own (by omega)⟩)

theorem At.notYet {i : Nat} (hi : i < 2) : ¬ ProverAsm.Runtime.WordAt m.dmem (onceAddr wE i) 4 0 := fun hw ↦ by
  have ha : ∀ i < 2, ∀ j < 4, 0x10000310 ≤ (onceAddr wE i + BitVec.ofNat 64 j).toNat ∧ (onceAddr wE i + BitVec.ofNat 64 j).toNat < 0x10000340 := by decide
  refine absurd (hw.of_agree fun j hj ↦ ?_) (WarmProve.not_started (G := G) (C := C) hi)
  have := ha i hi j hj
  rw [h.same (.inr ⟨by omega, WarmState.free_own (by omega)⟩), dT_heap (by omega)]
  exact (LaterCall.dL_high h.hF (by omega) (by omega)).symm

/-- What a dispatch reads and the threads write is as at the later call. -/
theorem At.back (hq : DispatchReads pE wE 2 cellW m.dmem q ∨ WorkerMem (held σ) wE 2 tbE m.dmem q) : DispatchReads pE wE 2 cellW (dT G C) q ∨ WorkerMem σL wE 2 tbE (dT G C) q := by
  have key := fun hq ↦ (ProverX64V3Clmul.Runtime.poolMem_congr_of (p := pE) (fun _ ↦ h.arr) q).mp hq
  rcases hq with (hq | hq) | ⟨i, hi, ⟨-, -, hw, -⟩ | hq⟩ | ⟨h2, hq⟩
  · exact .inl (.inl (key hq))
  · exact .inl (.inr hq)
  · exact absurd hw (h.notYet hi)
  · exact .inr (.inl ⟨i, hi, .inr hq⟩)
  · unfold StartMem at hq
    rw [show (held σ).thr = σL.thr from h.heap.threads.2] at hq
    exact .inr (.inr ⟨h2, hq⟩)

theorem At.ready : PoolReady (held σ) 2 pE wE cellW (scW C) m.dmem := by
  refine PoolReady.of_agree_lines (poolT h.hF h.hT) h.heap.threads h.live (fun i hi q hq ↦ h.some ?_) (fun q hq _ ↦ h.same (.inr ?_)) (fun _ _ _ hl ↦ (h.heap.live _).2 (.inr hl))
    (fun _ hl _ ↦ (h.heap.live _).2 (.inr hl)) (fun q _ ho ↦ ho.imp (h.heap.own q) fun ho ↦ ?_) (fun b hb ↦ ((h.heap.live b).1 hb).symm.imp_right fun hb i hi q hq hx ↦ ?_)
    fun q ⟨i, _, hi, hx⟩ ↦ h.same (.inr ?_)
  · have := word_at h.hT hi hq
    omega
  · rcases hq with hq | ⟨i, hi, hq⟩
    · have := work_low h.hF h.hT (.inl hq)
      exact ⟨by omega, WarmState.free_own (by omega)⟩
    · have := regs_low h.hT ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, hq⟩
      exact ⟨by omega, WarmState.free_own (by omega)⟩
  · have := ho.1
    rw [dT_get, ite_eq_right (by omega)]
    rfl
  · have h1 := WarmState.tls_at h.hT hi hq
    have h2 := h.args.block hb
    have := (NativeRustcX64.Sym.inRange_iff (by omega)).1 hx
    omega
  · have := word_at h.hT hi (.inl hx)
    exact ⟨by omega, WarmState.free_own (by omega)⟩

/-! ## The bytes -/

theorem At.arg_ok (hr : Arg ns r) (hq : InRange r.1 r.2 q) : Ok C S σ m q := by
  have hb := h.args.byte hr hq
  refine ⟨h.some (by omega), fun hx ↦ by have := h.stackAt hx; omega, fun ho ↦ ?_, WarmProve.got_byte h.hF (by omega), fun hx ↦ by have := regs_low h.hT hx; omega,
    fun hx ↦ by have := work_low h.hF h.hT (h.back hx); omega⟩
  rcases hr.2 with hr | hr
  · have := (NativeRustcX64.Sym.inRange_iff (by omega)).1 hq
    have := h.ownAt ho
    omega
  · exact (h.block_own hr hq).2 ho

theorem At.task_ok (hq : InRange itR.1 itR.2 q) : Ok C S σ m q := by
  have hq : InRange (tbP + addrOf inTaskDtpoffLabel) 1 q := by rw [WarmProve.tb_eq]; exact hq
  have h1 := WriterStart.task_at h.hF hq
  have h2 := localC h.hF proveImageAll_statics.inTask hq
  have h3 := (h.hF.cell _ proveImageAll_statics.inTask).2
  have h4 := task_off h.hF h.hT hq
  dsimp only at h2 h3
  exact ⟨h.some (by omega), fun hx ↦ by have := h.stackAt hx; omega, fun ho ↦ by have := h.ownAt ho; omega, WarmProve.got_byte h.hF (by omega), h4.2, fun hx ↦ h4.1 (h.back hx)⟩

theorem At.fix_ok (hr : r ∈ proveImageAll.fixed) (hq : InRange r.1 r.2 q) : Ok C S σ m q := by
  have h1 := image_where h.hF (List.mem_append_left _ hr) hq
  refine ⟨h.some (by omega), fun hx ↦ by have := h.stackAt hx; omega, fun ho ↦ by have := h.ownAt ho; omega, got_one ((link_ok h.hF).got r (List.mem_append_left _ hr)) hq,
    fun hx ↦ by have := regs_low h.hT hx; omega, fun hx ↦ ?_⟩
  rcases work_at h.hF (h.back hx) with hx | ⟨i, hi, hx⟩ | ⟨s, hs, -, hx⟩
  · omega
  · have := word_at h.hT hi hx
    omega
  · exact (WarmProve.fixed_off h.hF hr hq).2 s hs hx

/-! ## The clauses -/

/-- The regions that a contract of the bus names. -/
@[expose] def Kind (ns : List Nat) (r : BitVec 64 × Nat) : Prop := Arg ns r ∨ r = itR ∨ Fix r

theorem At.ok (hr : Kind ns r) (hq : InRange r.1 r.2 q) : Ok C S σ m q := by
  rcases hr with hr | rfl | hr
  · exact h.arg_ok hr hq
  · exact h.task_ok hq
  · exact h.fix_ok hr.2 hq

theorem At.wrap (hr : Kind ns r) : NoWrap r.1 r.2 ∧ 0 < r.2 := by
  rcases hr with hr | rfl | hr
  · exact ⟨h.args.wrap hr, hr.1⟩
  · refine ⟨?_, Nat.one_pos⟩
    have e := (taskC h.hF).1
    have h3 := (taskC h.hF).2.1
    rw [WarmProve.tb_eq] at e
    show (tbE 0 + addrOf inTaskDtpoffLabel).toNat + 1 ≤ 2 ^ 64
    rw [e, nat_ofNat (by omega)]
    omega
  · exact ⟨(link_ok h.hF).noWrap r (List.mem_append_left _ hr.2), hr.1⟩

theorem At.offStack {a : BitVec 64} {n : Nat} (hw : NoWrap a n) (hp : 0 < n) (hq : ∀ q, InRange a n q → ¬ scratchRet m S q) : OffStack m S a n := by
  refine ⟨hw, apart_of hw ?_ hp (by omega) hq⟩
  have := h.room
  unfold NoWrap
  rw [h.rsp, show (0x800008#64 : BitVec 64) = BitVec.ofNat 64 0x800008 from rfl, low_of (by omega) (by decide), nat_ofNat (by omega)]
  omega

/-- What a clause asks of each region. -/
theorem At.reg (hr : Kind ns r) : OffStack m S r.1 r.2 ∧ (∀ i < r.2, ¬ (held σ).own (off r.1 i)) ∧ GotApart r.1 r.2 :=
  ⟨h.offStack (h.wrap hr).1 (h.wrap hr).2 fun _ hq ↦ (h.ok hr hq).stack, fun _ hi ↦ (h.ok hr (ProverAsm.Runtime.inRange_add hi)).own, fun l hl i hi hx ↦
    (h.ok hr hx).got l hl i hi (by unfold InRange; rw [BitVec.sub_self]; decide)⟩

/-- An argument and what is no argument have no common byte. -/
theorem At.arg_apart {r' : BitVec 64 × Nat} (hr : Arg ns r) (hr' : r' = itR ∨ Fix r') : Apart r.1 r.2 r'.1 r'.2 := by
  have k : Kind ns r' := .inr hr'
  refine apart_of (h.args.wrap hr) (h.wrap k).1 hr.1 (h.wrap k).2 fun q hq hx ↦ ?_
  have h1 := h.args.byte hr hq
  rcases hr' with rfl | hr'
  · have hx : InRange (tbP + addrOf inTaskDtpoffLabel) 1 q := by rw [WarmProve.tb_eq]; exact hx
    have := WriterStart.task_at h.hF hx
    omega
  · have := image_where h.hF (List.mem_append_left _ hr'.2) hx
    omega

theorem At.task_apart (hr : Fix r) : Apart itR.1 itR.2 r.1 r.2 := by
  refine apart_of (h.wrap (.inr (.inl rfl))).1 (h.wrap (.inr (.inr hr))).1 Nat.one_pos hr.1 fun q hq hx ↦ ?_
  have hq : InRange (tbP + addrOf inTaskDtpoffLabel) 1 q := by rw [WarmProve.tb_eq]; exact hq
  have := WriterStart.task_at h.hF hq
  have := image_where h.hF (List.mem_append_left _ hr.2) hx
  omega

/-- **`Regions`** for arguments `rs` that are apart from each other, `IN_TASK`, and objects `ts` that the program only reads. -/
theorem At.regions {rs ts : List (BitVec 64 × Nat)} (hr : ∀ r ∈ rs, Arg ns r) (hp : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (ht : ∀ t ∈ ts, Fix t)
    (hpt : ts.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) : Regions (held σ) m S (rs ++ [itR] ++ ts) := by
  refine ⟨fun r hx ↦ h.reg ?_, List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨hp, List.pairwise_singleton _ _, fun r hx r' hx' ↦ h.arg_apart (hr r hx) (.inl (List.mem_singleton.1 hx'))⟩, hpt,
    fun r hx t hx' ↦ ?_⟩⟩
  · rcases List.mem_append.1 hx with hx | hx
    · exact (List.mem_append.1 hx).imp (hr r) fun hx ↦ .inl (List.mem_singleton.1 hx)
    · exact .inr (.inr (ht r hx))
  · rcases List.mem_append.1 hx with hx | hx
    · exact h.arg_apart (hr r hx) (.inr (ht t hx'))
    · obtain rfl := List.mem_singleton.1 hx
      exact h.task_apart (ht t hx')

/-- **`RegionsRo`** for the arguments and `IN_TASK`, and objects that are only read. -/
theorem At.regionsRo {rs ts : List (BitVec 64 × Nat)} (hr : ∀ r ∈ rs, Arg ns r) (hp : rs.Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2) (ht : ∀ t ∈ ts, Fix t) :
    RegionsRo (held σ) m S (rs ++ [itR]) ts := by
  refine ⟨?_, fun t hx ↦ h.reg (.inr (.inr (ht t hx))), fun t hx r hx' ↦ Or.symm ?_⟩
  · have := h.regions hr hp (ts := []) (fun _ hx ↦ absurd hx List.not_mem_nil) List.Pairwise.nil
    rwa [List.append_nil] at this
  · rcases List.mem_append.1 hx' with hx' | hx'
    · exact h.arg_apart (hr r hx') (.inr (ht t hx))
    · obtain rfl := List.mem_singleton.1 hx'
      exact h.task_apart (ht t hx)

/-- **`ScratchPre`.** -/
theorem At.scratch {L : List (BitVec 64 × Nat)} (hL : ∀ r ∈ L, Kind ns r) : ScratchPre 2 (scW C) L := fun _ hq ⟨r, hr, hx⟩ ↦ (h.ok (hL r hr) hx).regs hq

omit [End] h in
theorem panicByte (hq : InRange (addrOf globalPanicCountLabel) 8 q) : DispatchReads pE wE 2 cellW m.dmem q := .inr (.inr (.inr (.inr hq)))

theorem At.workAt (hq : DispatchReads pE wE 2 cellW m.dmem q ∨ WorkerMem (held σ) wE 2 tbE m.dmem q) :
    ¬ scratchRet m S q ∧ ¬ (held σ).own q ∧ GotApart q 1 ∧ ¬ InRegions ((scW C).regions 2) q := by
  have hb := h.back hq
  have h1 := work_low h.hF h.hT hb
  obtain ⟨-, h2, h3, -⟩ := workT (S := 0) h.hF h.hT (by decide) hb
  exact ⟨fun hx ↦ by have := h.stackAt hx; omega, fun ho ↦ ho.elim (fun ho ↦ h2 (h.heap.own q ho)) fun ho ↦ by have := ho.1; omega, h3, work_regs h.hF h.hT hb⟩

/-- **`RodataSafe`** for objects that are only read and the count of panics. -/
theorem At.rodata {L : List (BitVec 64 × Nat)} (hL : ∀ r ∈ L, r ∈ proveImageAll.fixed ∨ r = (TranscriptTier.panicCountAddr, 8)) : RodataSafe (held σ) pE wE 2 m.dmem L := fun r hr ↦ by
  rcases hL r hr with hr | rfl
  · exact ⟨fun i hi ↦ (h.fix_ok hr (ProverAsm.Runtime.inRange_add hi)).mapped, fun i hi ↦
      ⟨(h.fix_ok hr (ProverAsm.Runtime.inRange_add hi)).own, fun hp ↦ (h.fix_ok hr (ProverAsm.Runtime.inRange_add hi)).work (.inl (.inl hp))⟩⟩
  · refine ⟨fun i hi ↦ h.some ?_, fun i hi ↦ ⟨(h.workAt (.inl (panicByte (ProverAsm.Runtime.inRange_add hi)))).2.1, fun hp ↦ ?_⟩⟩
    · have := work_low h.hF h.hT (h.back (.inl (panicByte (ProverAsm.Runtime.inRange_add hi))))
      have e : addrOf globalPanicCountLabel = TranscriptTier.panicCountAddr := rfl
      rw [e] at this
      show (TranscriptTier.panicCountAddr + BitVec.ofNat 64 i).toNat < _
      omega
    · exact statT h.hF h.hT ((ProverX64V3Clmul.Runtime.poolMem_congr_of (p := pE) (fun _ ↦ h.arr) _).mp hp) (.inr (.inr (.inr (ProverAsm.Runtime.inRange_add hi))))

/-- **`PanicFree`**, with the scratches. -/
theorem At.panic {L : List (BitVec 64 × Nat)} (hL : ∀ r ∈ L, Kind ns r) : PanicFree S (L ++ (scW C).regions 2) m := by
  have hw : NoWrap TranscriptTier.panicCountAddr 8 := (link_ok h.hF).noWrap _ (List.mem_append_right _ (List.mem_map.2 ⟨_, WarmProve.dispatch_statics _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), rfl⟩))
  refine ⟨h.offStack hw (by decide) fun q hq ↦ (h.workAt (.inl (panicByte hq))).1, fun q hq ⟨r, hr, hx⟩ ↦ ?_⟩
  obtain ⟨r0, hr0, hq⟩ := hq
  obtain rfl := List.mem_singleton.1 hr0
  rcases List.mem_append.1 hr with hr | hr
  · exact (h.ok (hL r hr) hx).work (.inl (panicByte hq))
  · exact (h.workAt (.inl (panicByte hq))).2.2.2 ⟨r, hr, hx⟩

theorem At.start : StartReady (held σ) 2 tbE m.dmem := by
  refine fun h2 ↦ ⟨fun q hq ↦ ?_, ?_, ?_⟩
  · rcases hq with hq | hq
    · have := work_low h.hF h.hT (h.back (.inr (.inr ⟨h2, hq⟩)))
      exact h.some (by omega)
    · obtain ⟨r, hr, hx⟩ := WarmProve.ro_fixed hq
      exact (h.fix_ok hr hx).mapped
  · have := (placementT h.hF h.hT).starts h2
    unfold StartApart StartMem at this ⊢
    rwa [show (held σ).thr = σL.thr from h.heap.threads.2]
  · have hl : LoaderAt proveImageAll (C scratchDtpoffLabel) m := (loaded h.hF).loader.of_same fun _ hr _ hq ↦ (h.fixSame hr hq).trans ((dT_fixed h.hF hr hq).trans (dC_fixed h.hF hr hq))
    have h1 := h.file.slot _ threadSlots_mem.1
    have h2 := h.file.slot _ threadSlots_mem.2
    exact ⟨fun l hm ↦ hl.got l (WarmProve.got_syms l hm), h1, h2, fun l hm ↦ hl.tls l (WarmProve.thread_tls l hm)⟩

/-- **`SharedApart`**, the objects that are only read among `ro`. -/
theorem At.shared {L ro : List (BitVec 64 × Nat)} (hL : ∀ r ∈ L, Arg ns r ∨ r = itR ∨ (Fix r ∧ r ∈ ro)) : SharedApart (held σ) S pE wE 2 cellW (scW C) L m ro := by
  have k : ∀ r ∈ L, Kind ns r := fun r hr ↦ (hL r hr).imp_right (·.imp_right (·.1))
  refine ⟨fun q hq ↦ statT h.hF h.hT ((ProverX64V3Clmul.Runtime.poolMem_congr_of (p := pE) (fun _ ↦ h.arr) _).mp hq), (staticsT h.hF).1, (staticsT h.hF).2, fun q hq ↦ ?_, fun _ q hq ↦ ?_, h.start⟩
  · obtain ⟨h1, h2, h3, h4⟩ := h.workAt hq
    refine ⟨h1, h2, h3, fun ⟨r, hr, hx⟩ ↦ ?_⟩
    rcases List.mem_append.1 hr with hr | hr
    · exact h4 ⟨r, hr, hx⟩
    · exact (h.ok (k r hr) hx).work hq
  · obtain ⟨r0, hr0, hx0⟩ := WarmProve.ro_fixed hq
    have o := h.fix_ok hr0 hx0
    have h1 := image_where h.hF (List.mem_append_left _ hr0) hx0
    refine ⟨o.stack, o.own, o.got, o.regs, fun r hr hx ↦ ?_⟩
    rcases hL r hr with hr | rfl | hr
    · have := h.args.byte hr hx
      omega
    · have hx : InRange (tbP + addrOf inTaskDtpoffLabel) 1 q := by rw [WarmProve.tb_eq]; exact hx
      have := WriterStart.task_at h.hF hx
      omega
    · exact hr.2

/-- **The scratches are off the stack.** -/
theorem At.regsOff : ∀ r ∈ (scW C).regions 2, OffStack m S r.1 r.2 := fun r hr ↦ by
  have hm := hr
  obtain ⟨i, hi, hr⟩ := List.mem_flatMap.1 hr
  have hi : i < 2 := List.mem_range.1 hi
  rcases List.mem_cons.1 hr with rfl | hr
  · refine h.offStack ?_ (show 0 < scratchCellBytes by decide) fun q hq hx ↦ ?_
    · have : scratchCell ((scW C).tbs i) (scW C).off = tbE i + addrOf scratchDtpoffLabel := WarmProve.cell_eq h.hT i
      have hb := WarmProve.local_block h.hT hi WarmProve.scratch_mem (q := tbE i + addrOf scratchDtpoffLabel) (by unfold InRange; rw [BitVec.sub_self]; decide)
      have hc : scratchCellBytes = 40 := rfl
      unfold NoWrap
      dsimp only
      rw [this]
      omega
    · have := regs_low h.hT ⟨_, hm, hq⟩
      have := h.stackAt hx
      omega
  · obtain rfl := List.mem_singleton.1 hr
    have hl : lineBlock ((scW C).lines i) = (0x40#64, 0) := rfl
    have hS := h.room
    rw [hl]
    refine ⟨by unfold NoWrap; decide, .inl ?_⟩
    rw [h.rsp, show (0x800008#64 : BitVec 64) = BitVec.ofNat 64 0x800008 from rfl, low_of (by omega) (by decide)]
    have e : (BitVec.ofNat 64 (0x800008 - S)).toNat = 0x800008 - S := nat_ofNat (by omega)
    show 0x40 + 0 ≤ (BitVec.ofNat 64 (0x800008 - S)).toNat
    rw [e]
    omega

/-- **`TablesAt`** for tables of the image. -/
theorem At.tables {ts : List (Label × List UInt8)} (ht : ∀ t ∈ ts, t ∈ proveImageAll.tables ∧ 0 < t.2.length) : TablesAt m S ts := fun t hx ↦ by
  have hf := table_fixed (ht t hx).1
  have k : Kind ns ((Kraken.label! t.1).toBitVec, t.2.length) := .inr (.inr ⟨(ht t hx).2, hf⟩)
  have o := (h.reg k).1
  exact ⟨h.file.table t (ht t hx).1, fun i hi ↦ (h.ok k (ProverAsm.Runtime.inRange_add hi)).mapped, o.1, o.2⟩

/-- **`VtablesAt`** for vtables of the image. -/
theorem At.vtables {vs : List (Label × Label)} (hv : ∀ v ∈ vs, (v.1, vtableCall, v.2) ∈ proveImageAll.slots ∧ (addrOf v.1, vtableCall + 8) ∈ proveImageAll.fixed) : VtablesAt m.dmem vs := fun v hx ↦ by
  have hw : ProverAsm.Runtime.WordAt m.dmem (addrOf v.1 + BitVec.ofNat 64 vtableCall) 8 (addrOf v.2).toNat := h.file.slot (v.1, vtableCall, v.2) (hv v hx).1
  have hn : NoWrap (addrOf v.1) (vtableCall + 8) := (link_ok h.hF).noWrap _ (List.mem_append_left _ (hv v hx).2)
  exact ⟨hw, hn⟩

/-- **`TlsIndexAt`** for an index of the image. -/
theorem At.index {l : Label} (hl : l ∈ proveImageAll.tls) : TlsIndexAt m.dmem (addrOf l) := by
  have hf := tls_fixed hl
  have hd : LoaderAt proveImageAll (C scratchDtpoffLabel) m := (loaded h.hF).loader.of_same fun _ hr _ hq ↦ (h.fixSame hr hq).trans ((dT_fixed h.hF hr hq).trans (dC_fixed h.hF hr hq))
  exact ⟨fun i hi ↦ (h.fix_ok hf (ProverAsm.Runtime.inRange_add hi)).mapped, (link_ok h.hF).noWrap _ (List.mem_append_left _ hf), hd.tls l hl⟩

/-- `IN_TASK` is clear. -/
theorem At.inTask : ProverAsm.Runtime.WordAt m.dmem itR.1 1 0 := by
  show ProverAsm.Runtime.WordAt m.dmem (tbE 0 + addrOf inTaskDtpoffLabel) 1 0
  rw [← WarmProve.tb_eq]
  refine (show ProverAsm.Runtime.WordAt (dT G C) (tbP + addrOf inTaskDtpoffLabel) 1 0 from (entryT (B := 0) (S := 0) h.hF h.hT (by decide)).inTask).of_agree fun i hi ↦ ?_
  have := WriterStart.task_at h.hF (ProverAsm.Runtime.inRange_add hi)
  exact h.same (.inr ⟨by omega, WarmState.free_own (by omega)⟩)

/-- The second thread exists. -/
theorem At.second : (held σ).tls 1 ≠ 0 := by
  rw [show (held σ).tls = σL.tls from h.heap.threads.1]
  exact LaterCall.tls_oneL

end

end

#guard_axioms At.rt
#guard_axioms At.ready
#guard_axioms At.regions
#guard_axioms At.shared

end ProverAsm.Witness.Grown
