import ProverX64V3Clmul.Runtime.Witness.Joint.BuildRun.Cold
import ProverAsm.Contract.Bus.LayoutMove
import ProverAsm.Contract.Prove.ImageListsAll
import ProverAsm.Contract.Prove.LayoutFormat
import ProverAsm.Contract.Prove.LayoutWarm
import ProverAsm.Contract.Prove.RunLibs
import ProverAsm.Contract.Prove.RunPlaced
import ProverAsm.Heavy

/-!
# The premises on `layout_of` hold together, with a pool of two threads and a run with a row in each table

The run is that of `Args.lean`. The process is that of `Start.lean`, a later call with a ready pool of two threads, in three states of `prove_execution` around its call of `layout_of`:

- `m69`: directive 69, before the call. The library has handed out the run's blocks, and none of the layout's.
- `mE`: the entry of `layout_of`, in the same memory: the frame has the six row counts where the call passes them. The return address is not among the premises, so nothing is said of it.
- `m118`: directive 118, after the call. The layout's blocks are handed out and hold the layout.

**`layout_premises_run`** (C7.01), on the model host `host2`, where the library is code (`LibcWitness`):

- `LayoutCall` and `LayoutOfFormatPre` at `mE`: the placed code, the library's contracts from the one model library, the stacks, the image that the code reads;
- the premises on the accepted branch: `LayoutOfFragOk` from `m69` to `m118`, the build's arguments at `m118` with that layout, and the counts below the span.

**What it does not show**: that a run of the prover comes to these states, or that the code takes `m69` to `m118`. The states are built.
-/

namespace ProverX64V3Clmul.Runtime.Witness.BuildRun

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Runtime.LibcWitness hiding pl off
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Layout ProverAsm.Contract.Bus.Callees ProverAsm.Contract.Bus.LayoutDrop
open ProverAsm.Contract.Prove ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.EntryProve ProverAsm.Witness.ImageWindows
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Witness.Commit (Ent storeAll LayOk holdsAt_storeAll get?_storeAll_out w z)
open ProverAsm.Witness.LayoutBuild (rsp ex pg bk length_ws usz_ws wordAt_ws wordOf_ws inRange_bound)
open ProverAsm.Witness.EntryLoaded (nat_ofNat nat_add)
open ProverAsm.Witness.WarmProve (ThreadFacts scW cellW got_off)
open ProverAsm.Witness.LaterCall (σL)
open ProverAsm.Witness.ColdFill ProverAsm.Witness.LayoutHeap
open ProverAsm.Witness.WriterStart (low_of ownK image_where)
open ProverX64V3Clmul.Runtime.Witness.Joint (Granted granted blocksAt nexts)
open XmssAsm.Witness (HoldsAt)
open ProverAsm.Witness.WarmState (Seed piA heapT free_own tls_at blocksAt_chain)

set_option maxRecDepth 100000

/-- The bump value of the later call's heap. -/
local notation "hpB" => (0x10100750 : Nat)

/-- The bump value before the layout's blocks. -/
local notation "hpL" => (0x10300CF0 : Nat)

/-! ## A process like the later call's -/

/-- **The runtime at `σ` in the memory `D` is that of the later call with more blocks**: what the program only reads, the pool and its threads are as there. `h` is the heap's bump value. -/
structure Over [Host] [End] (G C : Label → Nat) (σ : RtState) (D : DataMem) (h : Nat) : Prop where
  inv : HeapInv σ D h
  apart : LiveApart σ D
  got : GotSlots σ D
  live : ∀ b ∈ σ.live, b ∈ σL.live ∨ (0x10100760 ≤ b.1.toNat ∧ b.1.toNat + b.2 ≤ 0x10400000)
  old : ∀ b ∈ σL.live, b ∈ σ.live
  own : ∀ q, σ.own q → σL.own q
  same : ∀ q, (q.toNat < 0x100000 ∨ (0x220018 ≤ q.toNat ∧ ¬ σL.own q)) → D.get? q = (dT G C).get? q
  some : ∀ q, q.toNat < 0x40001000 → (D.get? q).isSome
  threads : SameThreads σL σ

section
variable [Host] [End] {G C : Label → Nat} {σ : RtState} {d D : DataMem} {h S R B : Nat} {q : BitVec 64} {m : MachineData}

/-- Writes at the bytes `A`, which are the caller's or in blocks that the library handed out, keep such a process. -/
theorem Over.write {A : BitVec 64 → Prop} (hF : HostFacts G C) (O : Over G C σ d h) (out : ∀ q, ¬ A q → D.get? q = d.get? q) (hold : ∀ q, A q → (D.get? q).isSome)
    (at_ : ∀ q, A q → (0x100000 ≤ q.toNat ∧ q.toNat < 0x220018) ∨ (σL.own q ∧ ¬ σ.own q)) : Over G C σ D h where
  inv := O.inv.frame fun p hp ↦ out p fun ha ↦ (at_ p ha).elim (fun h ↦ by have := ownK (O.own p hp); omega) fun h ↦ h.2 hp
  apart := ⟨O.apart.1, O.apart.2.1, fun b hb ↦ ⟨fun i hi ↦ by
    have h1 := (O.apart.2.2 b hb).1 i hi
    by_cases ha : A (b.1 + BitVec.ofNat 64 i)
    · exact hold _ ha
    · rw [out _ ha]
      exact h1, (O.apart.2.2 b hb).2⟩⟩
  got := ⟨fun l hl ↦ ⟨(O.got.1 l hl).1.of_agree fun i hi ↦ out _ fun ha ↦ by
    obtain ⟨e, -, h⟩ := hF.slot l (List.mem_append_right _ hl)
    have h1 := at_ _ ha
    have h2 : σL.own (gotAddr l + BitVec.ofNat 64 i) → 0x10000000 ≤ (gotAddr l + BitVec.ofNat 64 i).toNat := fun h ↦ (ownK h).1
    rw [e, nat_add (by omega)] at h1 h2
    rcases h1 with h1 | h1
    · omega
    · have := h2 h1.1
      omega, (O.got.1 l hl).2⟩, O.got.2⟩
  live := O.live
  old := O.old
  own := O.own
  same q hq := (out q fun ha ↦ (at_ q ha).elim (fun h ↦ by omega) fun h ↦ hq.elim (fun hq ↦ by have := (ownK h.1).1; omega) fun hq ↦ hq.2 h.1).trans (O.same q hq)
  some q hq := by
    by_cases ha : A q
    · exact hold q ha
    · rw [out q ha]
      exact O.some q hq
  threads := O.threads

variable (O : Over G C σ D h)
include O

theorem Over.fixed (hF : HostFacts G C) {r : BitVec 64 × Nat} (hr : r ∈ proveImageAll.fixed) (hq : InRange r.1 r.2 q) :
    (q.toNat < 0x10000 ∨ (0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000)) ∧ D.get? q = (dT G C).get? q := by
  have := image_where hF (List.mem_append_left _ hr) hq
  refine ⟨by omega, O.same q ?_⟩
  rcases this with h | h
  · exact .inl (by omega)
  · exact .inr ⟨by omega, free_own (by omega)⟩

/-- **The pool is ready, with two threads.** -/
theorem Over.ready (hF : HostFacts G C) (hT : ThreadFacts C) : PoolReady σ 2 pE wE cellW (scW C) D := by
  refine PoolReady.of_agree_lines (poolT hF hT) O.threads O.apart (fun i hi q hq ↦ O.some q ?_) (fun q hq _ ↦ O.same q (.inr ?_)) (fun _ _ _ h ↦ O.old _ h)
    (fun _ h _ ↦ O.old _ h) (fun q _ h ↦ .inl (O.own q h)) (fun b hb ↦ (O.live b hb).imp_right fun hb i hi q hq hx ↦ ?_) fun q ⟨i, _, hi, hx⟩ ↦ O.same q (.inr ?_)
  · have := word_at hT hi hq
    omega
  · rcases hq with hq | ⟨i, hi, h⟩
    · have := work_low hF hT (.inl hq)
      exact ⟨by omega, free_own (by omega)⟩
    · have := regs_low hT ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, h⟩
      exact ⟨by omega, free_own (by omega)⟩
  · have := tls_at hT hi hq
    have := inRange_bound rfl hx (by omega)
    omega
  · have := word_at hT hi (.inl hx)
    exact ⟨by omega, free_own (by omega)⟩

omit [Host] [End] O in
theorem scr_at (hR : rspOf m = BitVec.ofNat 64 R) (h1 : 0xF0000 ≤ R ∧ R ≤ 0x100000) (hS : S ≤ 0x40000) (hq : scratchRet m S q) : 0xB0000 ≤ q.toNat ∧ q.toNat < 0x100008 := by
  unfold scratchRet at hq
  rw [hR, low_of (a := R) (by omega) (by omega)] at hq
  have := rgN hq (by omega)
  omega

theorem Over.rtPre (hF : HostFacts G C) (hm : m.dmem = D) (hR : rspOf m = BitVec.ofNat 64 R) (h1 : 0xF0000 ≤ R ∧ R ≤ 0x100000) (hS : S ≤ 0x40000) : RtPre (wrt B) S σ m := by
  subst hm
  have e : (rspOf m).toNat = R := by rw [hR, nat_ofNat (by omega)]
  refine ⟨⟨by omega, by omega, fun i hi ↦ ?_⟩, ⟨_, O.inv⟩, O.apart, fun q hq ho ↦ ?_, O.got, fun l hl i hi hs ↦ ?_⟩
  · have := scr_at hR h1 hS (ProverAsm.Runtime.inRange_add hi)
    exact O.some _ (by omega)
  · have := scr_at hR h1 hS hq
    have := ownK (O.own q ho)
    omega
  · have := scr_at hR h1 hS hs
    obtain ⟨e, -, h⟩ := hF.slot l (List.mem_append_right _ hl)
    rw [e, nat_add (by omega)] at this
    omega

/-- What a part of the image says at a call, with the caller's regions `areas` beside the frame. -/
theorem Over.read (hF : HostFacts G C) (hm : m.dmem = D) (hR : rspOf m = BitVec.ofNat 64 R) (h1 : 0xF0000 ≤ R ∧ R ≤ 0x100000) (hS : S ≤ 0x40000) {I : Image} (hI : I.Sub proveImageAll)
    {areas : List (BitVec 64 × Nat)} (ha : ∀ a ∈ areas, 0x100000 ≤ a.1.toNat ∧ a.1.toNat + a.2 ≤ 0x220018) : ImageRead I σ S areas m := by
  subst hm
  refine ⟨(linkC hF).link.of_sub hI, ((fileT hF).of_same fun r hr q hq ↦ (O.fixed hF hr hq).2).of_sub hI, fun r hr i hi ↦ ?_, fun r hr q hq ↦ ⟨fun ho ↦ ?_, fun hs ↦ ?_, fun ⟨a, h2, hx⟩ ↦ ?_⟩⟩
  · have := (O.fixed hF (hI.fixed hr) (ProverAsm.Runtime.inRange_add hi)).1
    exact O.some _ (by omega)
  all_goals have h3 := (O.fixed hF (hI.fixed hr) hq).1
  · have := ownK (O.own q ho)
    omega
  · have := scr_at hR h1 hS hs
    omega
  · have h4 := ha a h2
    have := inRange_bound rfl hx (by omega)
    omega

end

/-! ## Before the call -/

/-- The frame's first words at directive 69: the execution's address at `192`, the six row counts at `480`. -/
def frL : List Nat := List.replicate 24 0 ++ [ex.toNat] ++ List.replicate 35 0 ++ [2, 1, 1, 1, 1, 1] ++ List.replicate 238 0

/-- The regions of `Start.lean`'s state with this frame and no layout. -/
def entsF (s : Seed) : List Ent := (rsp, 2432, frL.flatMap w) :: (rsp + 2432#64, 208, z 208) :: (entsA s).drop 2

/-- The memory before the call, over the heap's `d`. Irreducible, so that no check evaluates its bytes. -/
@[irreducible] def dF (s : Seed) (d : DataMem) : DataMem := storeAll d (entsF s ++ runE)

/-- Where `prove_execution` writes its result. -/
abbrev resA : BitVec 64 := 0x230000

/-- **Directive 69**: the program in RSI, the lanes in RCX, the public input in R8, the rate in R9, the result in R14. -/
def m69 (s : Seed) (d : DataMem) : MachineData where
  regs := { rsp := UInt64.ofBitVec rsp, rsi := UInt64.ofBitVec pg, rcx := UInt64.ofBitVec bk, r8 := UInt64.ofBitVec piA, r9 := 1, r14 := UInt64.ofBitVec resA }
  dmem := dF s d
  fsBase := 0

/-- **The entry of `layout_of`**: the result at `2432` of the frame, the two sizes, the row counts at `480`. -/
def mE (s : Seed) (d : DataMem) : MachineData where
  regs := { rsp := 0xFFFF8, rdi := 0x100980, rsi := 3, rdx := 5, rcx := 0x1001E0 }
  dmem := dF s d
  fsBase := 0

/-- **Directive 118**: the registers that the fragment leaves, in the memory of `Start.lean`. -/
def m118 (s : Seed) (d : DataMem) : MachineData where
  regs := { rsp := UInt64.ofBitVec rsp, r12 := UInt64.ofBitVec pg, rbx := UInt64.ofBitVec bk, r13 := 1, rbp := 3, r14 := UInt64.ofBitVec resA }
  dmem := dE s d
  fsBase := 0

section
variable {s : Seed} {d : DataMem} {q : BitVec 64}

theorem regionsF : (entsF s ++ runE).map (fun e ↦ (e.1, e.2.1)) = (entsA s ++ runE).map fun e ↦ (e.1, e.2.1) := rfl

theorem entsF_len : ∀ e ∈ entsF s ++ runE, e.2.2.length = e.2.1 := fun e he ↦ by
  rcases List.mem_append.1 he with he | he
  · rcases List.mem_cons.1 he with rfl | he
    · rw [length_ws]
      decide
    · rcases List.mem_cons.1 he with rfl | he
      · exact List.length_replicate ..
      · exact (entsA_at e (List.mem_of_mem_drop he)).1
  · exact runE_len e he

theorem layOkF : LayOk ((entsF s ++ runE).map fun e ↦ (e.1, e.2.1)) := by
  have h := layOkE (s := s)
  rw [entsE, List.map_append] at h
  rw [regionsF]
  exact ⟨fun r hr ↦ h.1 r (List.mem_append_left _ hr), (List.pairwise_append.1 h.2).1⟩

theorem holdF {e : Ent} (he : e ∈ entsF s ++ runE) : HoldsAt (dF s d) e.1 e.2.2 := by
  unfold dF
  exact holdsAt_storeAll _ _ entsF_len layOkF e he

theorem outF (h : ∀ e ∈ entsF s ++ runE, ¬ InRange e.1 e.2.1 q) : (dF s d).get? q = d.get? q := by
  unfold dF
  refine get?_storeAll_out q _ _ fun e he i hi e' ↦ h e he (e' ▸ ?_)
  rw [entsF_len e he] at hi
  exact ProverAsm.Runtime.inRange_add hi

/-- A byte of the caller's regions, by address. -/
theorem entA_at {e : Ent} (he : e ∈ entsA s) (hq : InRange e.1 e.2.1 q) : 0x100000 ≤ q.toNat ∧ q.toNat < 0x220018 := by
  have h := (entsA_at e he).2
  have := inRange_bound rfl hq (by omega)
  omega

theorem entF_at {e : Ent} (he : e ∈ entsF s) (hq : InRange e.1 e.2.1 q) : 0x100000 ≤ q.toNat ∧ q.toNat < 0x220018 := by
  rcases List.mem_cons.1 he with rfl | he
  · exact entA_at (s := s) (e := (rsp, 2432, frWs.flatMap w)) List.mem_cons_self hq
  · rcases List.mem_cons.1 he with rfl | he
    · exact entA_at (s := s) (e := (rsp + 2432#64, 208, (layoutW hpL LN).flatMap w)) (List.mem_cons_of_mem _ List.mem_cons_self) hq
    · exact entA_at (List.mem_of_mem_drop he) hq

theorem run_block {e : Ent} (he : e ∈ runE) : (e.1, e.2.1) ∈ runR := runE_eq ▸ List.mem_map.2 ⟨e, he, rfl⟩

theorem f_fr : HoldsAt (dF s d) rsp (frL.flatMap w) := holdF (e := (rsp, 2432, frL.flatMap w)) List.mem_cons_self
theorem f_pg : HoldsAt (dF s d) pg (pgWs.flatMap w) := holdF (s := s) (e := (pg, 24, pgWs.flatMap w)) (List.mem_append_left _ (List.mem_of_getElem? (i := 3) rfl))
theorem f_ex : HoldsAt (dF s d) ex (execE.flatMap w) := holdF (s := s) (e := (ex, 296, execE.flatMap w)) (List.mem_append_left _ (List.mem_of_getElem? (i := 4) rfl))

/-! ### What the fragment reads -/

theorem execAt_69 : execAt (m69 s d) = ex := by
  show BitVec.ofNat 64 (wordOf (dF s d) (off rsp 192) 8) = ex
  rw [wordOf_ws (b := off rsp 192) f_fr 24 ex.toNat (by decide) (by decide) (by decide) (by decide)]
  decide

theorem progLen_69 : wordOf (dF s d) (off pg 16) 8 = 8 := wordOf_ws (b := off pg 16) f_pg 2 8 (by decide) (by decide) (by decide) (by decide)

theorem memLen_69 : proveLayoutOfLoc.memLen (m69 s d) = 32 := by
  show wordOf (dF s d) (off (execAt (m69 s d)) 24) 8 = 32
  rw [execAt_69]
  exact wordOf_ws (b := off ex 24) f_ex 3 32 (by decide) (by decide) (by decide) (by decide)

theorem rows_69 : proveLayoutOfLoc.rows (m69 s d) = #v[2, 1, 1, 1, 1, 1] := by
  apply Vector.ext
  intro i hi
  show (Vector.ofFn fun t : Fin 6 ↦ wordOf (dF s d) (off (execAt (m69 s d)) (80 + 32 * t.val)) 8)[i] = _
  rw [Vector.getElem_ofFn, execAt_69]
  interval_cases i
  · exact wordOf_ws (b := off ex 80) f_ex 10 2 (by decide) (by decide) (by decide) (by decide)
  · exact wordOf_ws (b := off ex 112) f_ex 14 1 (by decide) (by decide) (by decide) (by decide)
  · exact wordOf_ws (b := off ex 144) f_ex 18 1 (by decide) (by decide) (by decide) (by decide)
  · exact wordOf_ws (b := off ex 176) f_ex 22 1 (by decide) (by decide) (by decide) (by decide)
  · exact wordOf_ws (b := off ex 208) f_ex 26 1 (by decide) (by decide) (by decide) (by decide)
  · exact wordOf_ws (b := off ex 240) f_ex 30 1 (by decide) (by decide) (by decide) (by decide)

/-- **The sizes are the run's.** -/
theorem layoutRs_69 : proveLayoutOfLoc.layoutRs (m69 s d) = LN := by
  unfold LayoutOfLoc.layoutRs
  rw [show proveLayoutOfLoc.progLen (m69 s d) = 8 from progLen_69, memLen_69, rows_69, show Nat.log2 8 = 3 by decide, show Nat.log2 32 = 5 by decide]
  exact ln_eq

theorem frame_69 : proveLayoutOfLoc.frame (m69 s d) = [(BitVec.ofNat 64 0x100000, 144), (BitVec.ofNat 64 0x100098, 40), (BitVec.ofNat 64 0x1000C8, 2688)] := rfl

end

/-! ## The heap before and after the call -/

section
variable [Host] [End] {G C : Label → Nat} {σ₁ σ₂ : RtState} {d₁ d₂ : DataMem} {s : Seed} {q : BitVec 64} {S B : Nat}

/-- The run's blocks are handed out. -/
abbrev Grown₁ (G C : Label → Nat) (σ : RtState) (d : DataMem) : Prop := Granted σL σ (dT G C) d hpL runR

theorem grown₁ (hF : HostFacts G C) : ∃ σ d, Grown₁ G C σ d := by
  obtain ⟨-, h2, h3⟩ := rtT (B := 0) hF
  have h := granted (runR.map (·.2)) σL (dT G C) hpB (heapT hF) h2 h3 (fun n hn ↦ by
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hn
    exact (runR_at r hr).2.2) (by rw [runR_blocks.2]; decide)
  rwa [runR_blocks.1, runR_blocks.2] at h

section
variable (H₁ : Grown₁ G C σ₁ d₁)
include H₁

/-- **The process before the call**, with the caller's regions and the run's blocks written. -/
theorem over₁ (hF : HostFacts G C) : Over G C σ₁ (dF s d₁) hpL := by
  have O : Over G C σ₁ d₁ hpL := {
    inv := H₁.inv
    apart := H₁.apart
    got := H₁.got
    live := fun b hb ↦ ((H₁.live b).1 hb).symm.imp_right fun hb ↦ by have := runR_at b hb; omega
    old := fun b hb ↦ (H₁.live b).2 (.inr hb)
    own := H₁.own
    same := fun q hq ↦ H₁.same q (hq.elim (fun h ↦ free_own (.inl (by omega))) (·.2))
    some := fun q hq ↦ H₁.kept q (dT_some hq)
    threads := H₁.threads }
  refine O.write hF (A := fun q ↦ ∃ e ∈ entsF s ++ runE, InRange e.1 e.2.1 q) (fun q h ↦ outF fun e he hq ↦ h ⟨e, he, hq⟩) (fun q ⟨e, he, hq⟩ ↦ ?_) fun q ⟨e, he, hq⟩ ↦ ?_
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    rw [holdF he i (by rw [entsF_len e he]; exact hi)]
    rfl
  · rcases List.mem_append.1 he with he | he
    · exact .inl (entF_at he hq)
    · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
      exact .inr ⟨H₁.from' _ (run_block he) i hi, H₁.apart.1 _ ((H₁.live _).2 (.inl (run_block he))) i hi⟩

end

/-- The layout's blocks are handed out. -/
abbrev Grown₂ (s : Seed) (σ₁ : RtState) (d₁ : DataMem) (σ : RtState) (d : DataMem) : Prop := Granted σ₁ σ (dF s d₁) d hE ((layoutH hpL LN).map toB)

theorem grown₂ (O : Over G C σ₁ (dF s d₁) hpL) : ∃ σ d, Grown₂ s σ₁ d₁ σ d := by
  have h := granted ((layoutH hpL LN).map (·.2.1)) σ₁ (dF s d₁) hpL O.inv O.apart O.got (blocksAt_chain (layout_chain LN hpL)).2.2 (by
    rw [(blocksAt_chain (layout_chain LN hpL)).2.1]
    have := hE_le.2
    unfold hE at this
    omega)
  rwa [(blocksAt_chain (layout_chain LN hpL)).1, (blocksAt_chain (layout_chain LN hpL)).2.1] at h

section
variable (H₁ : Grown₁ G C σ₁ d₁) (H₂ : Grown₂ s σ₁ d₁ σ₂ d₂)
include H₂

omit [End] in
/-- A byte of the layout's blocks was the runtime's before the call, and is not after it. -/
theorem lay_own {b : BitVec 64 × Nat} (hb : b ∈ (layoutH hpL LN).map toB) (hq : InRange b.1 b.2 q) : σ₁.own q ∧ ¬ σ₂.own q := by
  obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
  exact ⟨H₂.from' b hb i hi, H₂.apart.1 b ((H₂.live b).2 (.inl hb)) i hi⟩

include H₁ in
/-- **The process after the call**, with the layout written. -/
theorem over₂ (hF : HostFacts G C) : Over G C σ₂ (dE s d₂) hE := by
  have O₁ := over₁ (s := s) H₁ hF
  have O : Over G C σ₂ d₂ hE := {
    inv := H₂.inv
    apart := H₂.apart
    got := H₂.got
    live := fun b hb ↦ ((H₂.live b).1 hb).elim (fun hb ↦ by
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
      have h1 := blk_at hc
      have e : (toB c).1.toNat = c.1 := nat_ofNat (by omega)
      exact .inr (by rw [e]; exact ⟨by omega, h1.2.1⟩)) (O₁.live b)
    old := fun b hb ↦ (H₂.live b).2 (.inr (O₁.old b hb))
    own := fun q h ↦ O₁.own q (H₂.own q h)
    same := fun q hq ↦ (H₂.same q fun h ↦ hq.elim (fun hq ↦ by have := (ownK (O₁.own q h)).1; omega) fun hq ↦ hq.2 (O₁.own q h)).trans (O₁.same q hq)
    some := fun q hq ↦ H₂.kept q (O₁.some q hq)
    threads := ⟨H₂.threads.1.trans O₁.threads.1, H₂.threads.2.trans O₁.threads.2⟩ }
  refine O.write hF (A := fun q ↦ ∃ e ∈ entsE s, InRange e.1 e.2.1 q) (fun q h ↦ outE fun e he hq ↦ h ⟨e, he, hq⟩) (fun q ⟨e, he, hq⟩ ↦ ?_) fun q ⟨e, he, hq⟩ ↦ ?_
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    rw [holdE he i (by rw [(entsE_at e he).1]; exact hi)]
    rfl
  · rcases List.mem_append.1 he with he | he
    · rcases List.mem_append.1 he with he | he
      · exact .inl (entA_at he hq)
      · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
        exact .inr ⟨H₁.from' _ (run_block he) i hi, H₂.apart.1 _ ((H₂.live _).2 (.inr ((H₁.live _).2 (.inl (run_block he))))) i hi⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 he
      have h := lay_own H₂ (List.mem_map_of_mem (f := toB) hb) hq
      exact .inr ⟨O₁.own q h.1, h.2⟩

omit [End] in
/-- **Off the runtime's bytes and the frame's slots the call changes nothing.** -/
theorem same_run (h1 : ¬ σ₁.own q) (h2 : ¬ InRegions (proveLayoutOfLoc.frame (m69 s d₁)) q) : (dE s d₂).get? q = (dF s d₁).get? q := by
  have both : ∀ {e : Ent}, e ∈ entsE s → e ∈ entsF s ++ runE → InRange e.1 e.2.1 q → (dE s d₂).get? q = (dF s d₁).get? q := fun {e} he he' hq ↦ by
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
    have hi : i < e.2.2.length := by rw [(entsE_at e he).1]; exact hi
    rw [holdE he i hi, holdF he' i hi]
  rw [frame_69] at h2
  by_cases h : ∃ e ∈ entsE s, InRange e.1 e.2.1 q
  · obtain ⟨e, he, hq⟩ := h
    rcases List.mem_append.1 he with he' | he'
    · rcases List.mem_append.1 he' with hA | hR
      · have hA' : e ∈ (rsp, 2432, frWs.flatMap w) :: (rsp + 2432#64, 208, (layoutW hpL LN).flatMap w) :: (entsA s).drop 2 := hA
        rcases List.mem_cons.1 hA' with rfl | hA'
        · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
          have hi : i < 2432 := hi
          have e1 : (rsp + BitVec.ofNat 64 i).toNat = 0x100000 + i := nat_add (A := 0x100000) (by omega)
          dsimp only at h1 h2 ⊢
          have h3 : ¬ i < 144 := fun h ↦ h2 ⟨_, List.mem_cons_self, rgN' (by omega) (by decide)⟩
          have h4 : ¬ (152 ≤ i ∧ i < 192) := fun h ↦ h2 ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rgN' (by omega) (by decide)⟩
          have h5 : ¬ 200 ≤ i := fun h ↦ h2 ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rgN' (by omega) (by decide)⟩
          have hl : i < (frWs.flatMap w).length := by rw [length_ws]; exact Nat.lt_of_lt_of_eq hi (by decide)
          have hl' : i < (frL.flatMap w).length := by rw [length_ws]; exact Nat.lt_of_lt_of_eq hi (by decide)
          have hw : ∀ i < 200, 144 ≤ i → (i < 152 ∨ 192 ≤ i) → (frWs.flatMap w)[i]? = (frL.flatMap w)[i]? := by decide +kernel
          have h6 := hw i (by omega) (by omega) (by omega)
          rw [List.getElem?_eq_getElem hl, List.getElem?_eq_getElem hl'] at h6
          rw [e_fr1 i hl, f_fr i hl', h6]
        · rcases List.mem_cons.1 hA' with rfl | hA'
          · have := rgN (A := 0x100980) (n := 208) hq (by decide)
            exact absurd ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), rgN' (by omega) (by decide)⟩ h2
          · exact both he (List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hA'))) hq
      · exact both he (List.mem_append_right _ hR) hq
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 he'
      exact absurd (lay_own H₂ (List.mem_map_of_mem (f := toB) hb) hq).1 h1
  · exact (outE fun e he hq ↦ h ⟨e, he, hq⟩).trans (H₂.same q h1)

/-! ## The layout in memory -/

omit [Host] [End] H₂ in
/-- **The layout's blocks are `layoutH`'s**, in the order of its drop. -/
theorem layoutP : LayoutAt (dE s d₂) (rsp + 2432#64) LN ∧ (layoutBlocks LN (dE s d₂) (rsp + 2432#64)).Perm ((layoutH hpL LN).map toB) := by
  have h := hE_le
  unfold hE at h
  refine layout_perm (a := 0x100980) (h := hpL) e_lay (fun b hb ↦ ?_) ln_small (by decide) (by omega)
  exact holdE (e := (BitVec.ofNat 64 b.1, b.2.1, b.2.2.flatMap w)) (List.mem_append_right _ (List.mem_map_of_mem (f := fun b : Blk ↦ ((BitVec.ofNat 64 b.1, b.2.1, b.2.2.flatMap w) : Ent)) hb))

omit [Host] [End] H₂ in
theorem lay_nodup : ((layoutH hpL LN).map toB).Nodup := by
  refine List.pairwise_map.2 ((layout_chain LN hpL).apart.imp_of_mem fun {a b} ha hb h hab ↦ ?_)
  have h1 := blk_at ha
  have h2 := blk_at hb
  have h3 := (blocksAt_chain (layout_chain LN hpL)).2.2 a.2.1 (List.mem_map_of_mem (f := fun b : Blk ↦ b.2.1) ha)
  have e1 : (toB a).1.toNat = a.1 := nat_ofNat (by omega)
  have e2 : (toB b).1.toNat = b.1 := nat_ofNat (by omega)
  rw [hab, e2] at e1
  omega

/-! ## The premises -/

include H₁ in
/-- **From 69 to 118 the fragment's contract holds** (`LayoutOfFragOk`). -/
theorem frag_ok (hF : HostFacts G C) (hS : S ≤ 0x40000) : LayoutOfFragOk (wrt B) S σ₁ proveLayoutOfLoc (m69 s d₁) (m118 s d₂) := by
  have O₁ := over₁ (s := s) H₁ hF
  have O₂ := over₂ H₁ H₂ hF
  obtain ⟨hL, hp⟩ := layoutP (s := s) (d₂ := d₂)
  refine ⟨σ₂, layoutBlocks LN (dE s d₂) (rsp + 2432#64), ⟨rfl, ⟨⟨_, O₂.inv⟩, O₂.apart, O₂.got⟩, fun b hb ↦ (H₂.live b).2 (.inr hb), fun p h1 h2 ↦ ?_, fun p h ↦ .inl (H₂.own p h), fun p h ↦ ?_⟩,
    fun p h ↦ .inl (H₂.own p h), H₂.threads, fun r hr ↦ ?_, fun x hx ↦ ?_, ?_, ?_, fun b hb ↦ ?_, ?_, ?_⟩
  · by_cases h3 : InRegions (proveLayoutOfLoc.frame (m69 s d₁)) p
    · rw [frame_69] at h3
      obtain ⟨r, hr, hq⟩ := h3
      have h4 := (by decide : ∀ r ∈ [(BitVec.ofNat 64 0x100000, 144), (BitVec.ofNat 64 0x100098, 40), (BitVec.ofNat 64 0x1000C8, 2688)], r.1.toNat + r.2 ≤ 0x200000) r hr
      have := inRange_bound rfl hq (by omega)
      exact O₂.some p (by omega)
    · show ((dE s d₂).get? p).isSome
      rw [same_run H₂ h1 h3]
      exact h2
  · exact same_run H₂ (fun h1 ↦ h (.inl h1)) fun h1 ↦ h (.inr (.inr (.inr h1)))
  · simp only [proveLayoutOfLoc, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl
    · show _ = BitVec.ofNat 64 (wordOf (dF s d₁) (off pg 16) 8).log2
      rw [progLen_69]
      exact (by decide : (3#64 : BitVec 64) = BitVec.ofNat 64 (Nat.log2 8))
    all_goals rfl
  · have hx : x ∈ [(off rsp 112, 8, wordOf (dF s d₁) (off pg 16) 8), (off rsp 472, 8, piA.toNat)] := hx
    rw [progLen_69] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact wordAt_ws (b := off rsp 112) e_fr1 14 8 (by decide +kernel) (by decide) (by decide +kernel) (by decide)
    · exact wordAt_ws (b := off rsp 472) e_fr1 59 piA.toNat (by decide +kernel) (by decide) (by decide +kernel) (by decide)
  · show wordOf (dF s d₁) (off pg 16) 8 = 2 ^ (wordOf (dF s d₁) (off pg 16) 8).log2
    rw [progLen_69]
    decide
  · rw [memLen_69]
    decide
  · have hb := hp.subset hb
    have hl : b ∈ σ₂.live := (H₂.live b).2 (.inl hb)
    obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
    have h1 := blk_at hc
    have e : (toB c).1.toNat = c.1 := nat_ofNat (by omega)
    have h0 : 0 < (toB c).2 := (blocksAt_chain (layout_chain LN hpL)).2.2 c.2.1 (List.mem_map_of_mem (f := fun b : Blk ↦ b.2.1) hc)
    have own := fun i (hi : i < (toB c).2) ↦ lay_own H₂ hb (ProverAsm.Runtime.inRange_add hi)
    refine ⟨⟨(O₂.apart.2.2 _ hl).1, (O₂.apart.2.2 _ hl).2.1, fun i hi ↦ ⟨.inl (own i hi).1, (own i hi).2, fun hs ↦ ?_⟩⟩, hl, fun hx ↦ O₁.apart.1 _ hx 0 h0 (own 0 h0).1⟩
    have := scr_at (m := m69 s d₁) (R := 0x100000) rfl (by decide) hS hs
    have := ownK (O₁.own _ (own i hi).1)
    omega
  · rw [layoutRs_69]
    refine ⟨fun d' h ↦ ?_, (hp.nodup_iff).2 lay_nodup, fun b hb ↦ ((H₂.live b).1 hb).symm.imp_right fun h ↦ hp.symm.subset h, fun p hp h ↦ ?_, rfl⟩
    · have hm : ProverAsm.Contract.Prove.Moved (dE s d₂) d' (rsp + 2432#64) (rsp + 2432#64) 208 := fun i hi ↦ h _ (.inl (ProverAsm.Runtime.inRange_add hi))
      have hb := fun q hq ↦ h q (.inr hq)
      exact ⟨layoutAt_move hL hm hb, (layoutBlocks_move hL hm hb).symm⟩
    · have hp : 2 ^ 62 ≤ p.toNat := hp.1
      show ((dE s d₂).get? p).isNone
      rw [same_run H₂ (fun ho ↦ by have := ownK (O₁.own p ho); omega) fun hr ↦ ?_]
      · exact h
      · rw [frame_69] at hr
        obtain ⟨r, hr, hq⟩ := hr
        have h4 := (by decide : ∀ r ∈ [(BitVec.ofNat 64 0x100000, 144), (BitVec.ofNat 64 0x100098, 40), (BitVec.ofNat 64 0x1000C8, 2688)], r.1.toNat + r.2 ≤ 0x200000) r hr
        have := inRange_bound rfl hq (by omega)
        omega
  · rw [layoutRs_69, ln_mu]
    decide

end

omit [Host] [End] in
/-- Each table has a row, and few. -/
theorem rows_range : ∀ i (h : i < 6), 0 < (#v[2, 1, 1, 1, 1, 1] : Vector Nat 6)[i] ∧ (#v[2, 1, 1, 1, 1, 1] : Vector Nat 6)[i] ≤ 2 ^ 30 := by decide

/-- **`layout_of`'s precondition** (`LayoutOfFormatPre`) at its entry. -/
theorem format_pre (O : Over G C σ₁ (dF s d₁) hpL) (hF : HostFacts G C) (hS : S ≤ 0x40000) : LayoutOfFormatPre (wrt B) S σ₁ 3 5 #v[2, 1, 1, 1, 1, 1] (mE s d₁) := by
  have hR : rspOf (mE s d₁) = BitVec.ofNat 64 0xFFFF8 := rfl
  have ha : ∀ a ∈ [(BitVec.ofNat 64 0x100980, 208), (BitVec.ofNat 64 0x1001E0, 48)], 0x100000 ≤ a.1.toNat ∧ a.1.toNat + a.2 ≤ 0x220018 := by decide
  have rd : ∀ {I : Image}, I.Sub proveImageAll → ImageRead I σ₁ S [(reg (mE s d₁) .rdi, 208), (reg (mE s d₁) .rcx, 48)] (mE s d₁) := fun hI ↦ O.read hF rfl hR (by decide) hS hI ha
  have hw : Words6At (dF s d₁) (BitVec.ofNat 64 0x1001E0) #v[2, 1, 1, 1, 1, 1] := fun i hi ↦ by
    interval_cases i
    · exact usz_ws f_fr 60 2 (by decide) (by decide) (by decide) (by decide)
    · exact usz_ws f_fr 61 1 (by decide) (by decide) (by decide) (by decide)
    · exact usz_ws f_fr 62 1 (by decide) (by decide) (by decide) (by decide)
    · exact usz_ws f_fr 63 1 (by decide) (by decide) (by decide) (by decide)
    · exact usz_ws f_fr 64 1 (by decide) (by decide) (by decide) (by decide)
    · exact usz_ws f_fr 65 1 (by decide) (by decide) (by decide) (by decide)
  have at_ : ∀ {a : BitVec 64 × Nat} {q}, a ∈ [(BitVec.ofNat 64 0x100980, 208), (BitVec.ofNat 64 0x1001E0, 48)] → InRange a.1 a.2 q → 0x100000 ≤ q.toNat ∧ q.toNat < 0x220018 := fun h hq ↦ by
    have h1 := ha _ h
    have := inRange_bound rfl hq (by omega)
    omega
  refine ⟨⟨⟨O.rtPre hF rfl hR (by decide) hS, fun i hi ↦ O.some _ ?_, rfl, rfl, hw, ⟨fun a h ↦ ⟨⟨?_, ?_⟩, fun i hi ho ↦ ?_, got_off hF fun q hq ↦ ?_⟩, ?_⟩, by decide, by decide, fun i hi ↦ ?_, rfl, (by decide : (BitVec.ofNat 64 0xFFFF8).toNat % 16 = 8)⟩,
    rd layout_sub_proveAll⟩, rd format_sub_proveAll⟩
  · have := at_ (a := (BitVec.ofNat 64 0x100980, 208)) List.mem_cons_self (ProverAsm.Runtime.inRange_add hi)
    exact Nat.lt_trans this.2 (by decide)
  · have := ha a h
    unfold NoWrap
    omega
  · have h1 := (by decide : ∀ a ∈ [(BitVec.ofNat 64 0x100980, 208), (BitVec.ofNat 64 0x1001E0, 48)], 0x1001E0 ≤ a.1.toNat) a h
    rw [hR, low_of (a := 0xFFFF8) (by omega) (by decide)]
    unfold Apart
    rw [nat_ofNat (by omega)]
    omega
  · have := at_ h (ProverAsm.Runtime.inRange_add hi)
    have := ownK (O.own _ ho)
    unfold off at this
    omega
  · have := at_ h hq
    omega
  · show [(BitVec.ofNat 64 0x100980, 208), (BitVec.ofNat 64 0x1001E0, 48)].Pairwise _
    unfold Apart
    decide
  · exact (rows_range i hi).2

end

/-! ## On the host -/

open ProverAsm.Witness.ColdLib ProverAsm.Witness.CallHost ProverAsm.Witness.PlaceCells ProverAsm.Contract.Prove.PlacedCode

section

attribute [local instance high] host2
attribute [local instance high] instLabelsOfHost

/-- **All premises of C7.01 hold together**, with a ready pool of two threads and a run with a row in each table: of the contract of `layout_of` (`LayoutCall`, `LayoutOfFormatPre`), and of the witness of an accepted layout, from
directive 69 to directive 118 of one call. -/
theorem layout_premises_run : ∃ (rt : Runtime) (S Sr : Nat) (l : NativeRustc.ElfWitness.Sizes) (secs : List (NativeRustc.ElfWitness.FlatSec Instr ConstExpr)) (p q v : NativeRustc.ElfWitness.FlatSec Instr ConstExpr)
    (σ σ' : RtState) (pool wp cell : BitVec 64) (sc : Scratches) (logBc logMem : Nat) (rows : Vector Nat 6) (e m m' : MachineData) (a : BuildArgs),
    LayoutCall rt S Sr l secs p q v ∧ LayoutOfFormatPre rt S σ logBc logMem rows e ∧ PoolReady σ 2 pool wp cell sc e.dmem ∧ (∀ i (h : i < 6), 0 < rows[i]) ∧
      e.dmem = m.dmem ∧ logBc = (proveLayoutOfLoc.progLen m).log2 ∧ logMem = (proveLayoutOfLoc.memLen m).log2 ∧ rows = proveLayoutOfLoc.rows m ∧
      LayoutOfFragOk rt S σ proveLayoutOfLoc m m' ∧ a.layout = proveLayoutOfLoc.layoutRs m ∧ a.At proveBuildLoc m' m'.dmem ∧ a.blocks.size = a.trace.keccak.size ∧
      (∀ i < a.mem.len, (a.mem.cell i).count < a.run.span) ∧ (∀ i < a.bytecodeCount.size, a.bytecodeCount[i]! < a.run.span) ∧ PoolReady σ' 2 pool wp cell sc m'.dmem := by
  obtain ⟨_⟩ := ProverAsm.Witness.WarmProve.end_exists
  obtain ⟨B, Sw, hB, hc, k, hk⟩ := Cold.build_calls
  obtain ⟨l, secs, p, q, v, E⟩ := layout_secs hostFacts2
  obtain ⟨σ₁, d₁, H₁⟩ := grown₁ hostFacts2
  have O₁ := over₁ (s := (default, default)) H₁ hostFacts2
  obtain ⟨σ₂, d₂, H₂⟩ := grown₂ O₁
  have O₂ := over₂ H₁ H₂ hostFacts2
  have e : (wrt B).budget = B := rfl
  refine ⟨wrt B, 0x40000, B + 176, l, secs, p, q, v, σ₁, σ₂, pE, wE, cellW, scW _, 3, 5, #v[2, 1, 1, 1, 1, 1], mE (default, default) d₁, m69 (default, default) d₁, m118 (default, default) d₂, argsS,
    LayoutCall.of_run (runCode hc.code.list hc.code.more hk) (LayoutLib.of_contracts hc.contracts.1 (Nat.le_add_right _ 176)) E (by omega) (by omega) (by omega) (by omega),
    format_pre O₁ hostFacts2 (Nat.le_refl _), O₁.ready hostFacts2 threads2, fun i hi ↦ (rows_range i hi).1, rfl, ?_, ?_, rows_69.symm, frag_ok H₁ H₂ hostFacts2 (Nat.le_refl _), layoutRs_69.symm, atE, rfl,
    fun i hi ↦ ?_, fun i hi ↦ ?_, O₂.ready hostFacts2 threads2⟩
  · rw [show proveLayoutOfLoc.progLen (m69 (default, default) d₁) = 8 from progLen_69]
    decide
  · rw [memLen_69]
    decide
  · have hi : i < 32 := hi
    rw [show argsS = argsN placesN argsS.inputs from rfl, cell_eq hi]
    exact (by decide : ∀ i < 32, cntN i < 24) i hi
  · exact (by decide : ∀ i < (#[1, 1, 1, 1, 1, 1, 1, 0] : Array Nat).size, (#[1, 1, 1, 1, 1, 1, 1, 0] : Array Nat)[i]! < 24) i hi

end

#guard_axioms layout_premises_run

end ProverX64V3Clmul.Runtime.Witness.BuildRun
