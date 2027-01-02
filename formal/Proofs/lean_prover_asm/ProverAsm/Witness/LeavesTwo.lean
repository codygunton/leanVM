module

public import ProverAsm.Bus.X64.Balance.Leaves.RunProof
public import ProverAsm.Witness.TransformTwo
import ProverAsm.Heavy

/-!
# `build_leaves`' job with two workers

`leaves_two`: the conditions of `LeavesRun` hold together for a job of two tasks on two threads. The state is `TwoState`'s: the image is loaded, the pool has two threads and is ready,
the runtime has its memory and its GOT slots. This holds on each host with the facts of `HostFacts` and `ThreadFacts`. Worker `w` has the claim of task `w`, its own
stack of at most `2 ^ 20` bytes, and its own number in the word of `WORKER_ID`. But for that word the two claims' memories are equal.

The job: two groups of one block each (height `2 ^ 4`, sixteen real rows, no terms, not `onto`), the blocks on the sides `0` and `1`. Its records are in `0x1000` bytes from `0x20010000`, its
level buffers from `0x20020000`. Its constants are the image's.

`leaves_two_run`: where the code is placed too, each of the two claims has its confined walk (`leavesRunAt`). So the theorem applies to this state.
-/

namespace ProverAsm.Witness.LeavesTwo

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime XmssAsm.Witness
open ProverAsm.Runtime.LibcWitness (wrt)
open ProverAsm.Runtime.LibcWitness.Two (End tbE pE wE)
open ProverAsm.Contract.Prove.EntryImage ProverAsm.Witness.ImageWindows ProverAsm.Witness.EntryProve
open ProverAsm.Witness.WarmProve ProverAsm.Witness.TwoState
open ProverAsm.Witness.Commit (Ent w z storeAll LayOk holdsAt_storeAll)
open ProverAsm.Statement (TableDataAt)
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Bus.BalanceCallees ProverAsm.Model.Bus.Leaves ProverX64V3Clmul.Pool.Leaves
open ProverAsm.Bus.X64.Balance.Leaves (leavesRunAt leafCalls)

@[expose] public section

/-- The block of side `s`: at offset `0`, height `2 ^ 4`, sixteen real rows, no terms, not `onto`. -/
def lbs (s : Nat) : LeafBlock := ⟨s, 0, 4, 16, 0, #[], false⟩

/-- Level `l`'s buffer of side `s`. -/
def base (l s : Nat) : BitVec 64 := BitVec.ofNat 64 (0x20020000 + 0x1000 * (3 * l + s))

/-- The job's records: the environment, the captures, the tasks' and groups' `Vec`s and buffers, the two blocks, the columns' slice (empty), the level pointers. -/
def esL : List Ent := [
  (0x20010000, 8, w 0x20010100),
  (0x20010100, 8, w 0x20010200), (0x20010108, 8, w 0x20010300), (0x20010110, 8, w 0x20010400), (0x20010118, 8, w 0x20010500),
  (0x20010208, 8, w 0x20010600), (0x20010210, 8, w 2),
  (0x20010600, 8, w 0), (0x20010608, 8, w 0), (0x20010610, 8, w 16), (0x20010618, 8, w 1), (0x20010620, 8, w 0), (0x20010628, 8, w 16),
  (0x20010308, 8, w 0x20010700), (0x20010310, 8, w 2),
  (0x20010708, 8, w 0x20010800), (0x20010710, 8, w 1), (0x20010720, 8, w 0x20010900), (0x20010728, 8, w 1),
  (0x20010800, 8, w 0), (0x20010808, 8, w 8), (0x20010810, 8, w 0), (0x20010818, 8, w 0), (0x20010820, 8, w 0),
  (0x20010828, 8, w 4), (0x20010830, 8, w 16), (0x20010838, 24, (0 : E).toBytes), (0x20010850, 1, [0]),
  (0x20010900, 8, w 0), (0x20010908, 8, w 8), (0x20010910, 8, w 0), (0x20010918, 8, w 1), (0x20010920, 8, w 0),
  (0x20010928, 8, w 4), (0x20010930, 8, w 16), (0x20010938, 24, (0 : E).toBytes), (0x20010950, 1, [0]),
  (0x20010408, 8, w 0x20010A00), (0x20010410, 8, w 0),
  (0x20010500, 8, w 0x20020000), (0x20010508, 8, w 0x20021000), (0x20010510, 8, w 0x20022000),
  (0x20010518, 8, w 0x20023000), (0x20010520, 8, w 0x20024000), (0x20010528, 8, w 0x20025000),
  (0x20010530, 8, w 0x20026000), (0x20010538, 8, w 0x20027000), (0x20010540, 8, w 0x20028000)]

/-- The claim of worker `i`: task `i`. -/
def cl (i : Nat) : Claim := ⟨i, i + 1, i⟩

/-- The job, without the regions of its inputs. -/
def y0 : LeavesJob where
  tasks := [(0, 0, 16), (1, 0, 16)]
  groups := [[lbs 0], [lbs 1]]
  cols := []
  lens _ := 16
  data := 0x20010000
  c := 0x20010100
  tv := 0x20010200
  gv := 0x20010300
  cv := 0x20010400
  pv := 0x20010500
  tp := 0x20010600
  gp := 0x20010700
  cp := 0x20010A00
  bps g := BitVec.ofNat 64 (0x20010800 + 0x100 * g)
  tps _ _ := 8
  cs := []
  bases := base
  ins := []

section
variable [Host]

/-- The job: its inputs are the records' `0x1000` bytes and the constants. -/
def yL : LeavesJob := { y0 with ins := (0x20010000, 0x1000) :: (tabParts leavesRodata).map partOf }

variable [End]

/-- Worker `i`'s memory: the state's, and its number in the word of `WORKER_ID`. -/
def dL (G C : Label → Nat) (i : Nat) : DataMem := storeAll (dT G C esL) [(cellW, 8, w i)]

/-- **Worker `i` at its claim's entry.** -/
def mL (G C : Label → Nat) (i : Nat) : MachineData where
  regs := { rdi := 0x20010000, rsi := ⟨BitVec.ofNat 64 i⟩, rdx := ⟨BitVec.ofNat 64 (i + 1)⟩, rsp := ⟨BitVec.ofNat 64 (0x24000008 + 0x2000000 * i)⟩ }
  dmem := dL G C i
  fsBase := ProverAsm.Runtime.LibcWitness.modelTp

end

end

public section

theorem data_leaves : Data esL where
  len := by decide +kernel
  lay := by decide +kernel
  area := by decide +kernel

theorem es_in : ∀ e ∈ esL, 0x20010000 ≤ e.1.toNat ∧ e.1.toNat + e.2.1 ≤ 0x20011000 := by decide +kernel

theorem rodata_image : ∀ t ∈ leavesRodata, t ∈ proveImageAll.tables := by decide +kernel

theorem one_rodata : (oneLabel, (1 : E).toBytes) ∈ leavesRodata := by decide +kernel

theorem rodata_len : ∀ t ∈ leavesRodata, t.2.length ≤ 0x4000 := by decide +kernel

theorem leaves_filled [Host] : LeavesFilled yL := by
  intro grp hg b hb
  simp only [yL, y0, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl <;> (simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb; subst hb; rfl)

section
variable [Host]

theorem rec_in {q : BitVec 64} (h1 : 0x20010000 ≤ q.toNat) (h2 : q.toNat < 0x20011000) : yL.inputs q :=
  ⟨(0x20010000, 0x1000), List.mem_cons_self, (NativeRustcX64.Sym.inRange_iff (by decide)).mpr ⟨h1, h2⟩⟩

/-- The jobs' blocks and their sizes. -/
theorem leaves_room : LeavesRoom yL := by
  refine ⟨show ∀ t ∈ y0.tasks, t.1 < y0.groups.length by decide, fun grp hg blk hb ↦ ?_, fun g h ↦ ?_, fun i hi ↦ absurd hi (Nat.not_lt_zero i), fun i h ↦ absurd h (Nat.not_lt_zero i)⟩
  · simp only [yL, y0, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> (simp only [List.mem_singleton] at hb; subst hb; exact ⟨by decide, by decide, fun t ht ↦ absurd ht (by simp [lbs])⟩)
  · have hg : g < 2 := h
    refine ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩
    · have hi : i < 88 := by rcases (by omega : g = 0 ∨ g = 1) with rfl | rfl <;> exact hi
      have e : (off (yL.bps g) i).toNat = 0x20010800 + 0x100 * g + i := by
        show (BitVec.ofNat 64 (0x20010800 + 0x100 * g) + BitVec.ofNat 64 i).toNat = _
        rw [EntryLoaded.nat_add (by omega)]
      exact rec_in (by omega) (by omega)
    · rcases (by omega : g = 0 ∨ g = 1) with rfl | rfl <;>
        (obtain rfl : j = 0 := Nat.lt_one_iff.mp hj
         exact ⟨by show NoWrap 8 (48 * 0); unfold NoWrap; decide, fun i hi ↦ absurd hi (Nat.not_lt_zero i)⟩)

/-- **What the job reads**, from its records' and the constants' bytes alone. -/
theorem reads_0 {d : DataMem} (hI : ∀ e ∈ esL, HoldsAt d e.1 e.2.2) (hT : ∀ t ∈ leavesRodata, BytesAt d (addrOf t.1) t.2) : y0.ReadsAt d := by
  have u : ∀ {a : BitVec 64} {n : Nat}, (a, 8, w n) ∈ esL → n < 2 ^ 64 → UsizeAt d a n := fun hm hn ↦ ⟨hn, hI _ hm⟩
  have b : ∀ {a : BitVec 64} {bs : List UInt8}, (a, bs.length, bs) ∈ esL → BytesAt d a bs := fun hm ↦ hI _ hm
  refine ⟨u (by decide +kernel) (by decide), u (by decide +kernel) (by decide), u (by decide +kernel) (by decide), u (by decide +kernel) (by decide),
    u (by decide +kernel) (by decide), by unfold NoWrap; decide, by unfold NoWrap; decide, by unfold NoWrap; decide, by unfold NoWrap; decide,
    by unfold NoWrap; decide, by unfold NoWrap; decide, u (by decide +kernel) (by decide), u (n := 2) (by decide +kernel) (by decide), by unfold NoWrap; decide, fun i h ↦ ?_,
    u (by decide +kernel) (by decide), u (n := 2) (by decide +kernel) (by decide), by unfold NoWrap; decide, fun g h ↦ ?_,
    u (by decide +kernel) (by decide), u (n := 0) (by decide +kernel) (by decide),
    ⟨by unfold NoWrap; decide, rfl, fun i h ↦ absurd h (Nat.not_lt_zero i)⟩, fun l hl s hs ↦ ?_, hT _ one_rodata, hT⟩
  · have h : i < 2 := h
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact ⟨u (n := 0) (by decide +kernel) (by decide), u (n := 0) (by decide +kernel) (by decide), u (n := 16) (by decide +kernel) (by decide)⟩
    · exact ⟨u (n := 1) (by decide +kernel) (by decide), u (n := 0) (by decide +kernel) (by decide), u (n := 16) (by decide +kernel) (by decide)⟩
  · have h : g < 2 := h
    rcases (by omega : g = 0 ∨ g = 1) with rfl | rfl
    · refine ⟨u (n := 0x20010800) (by decide +kernel) (by decide), u (n := 1) (by decide +kernel) (by decide), by show NoWrap 0x20010800 88; unfold NoWrap; decide, fun j h' ↦ ?_⟩
      obtain rfl : j = 0 := Nat.lt_one_iff.mp h'
      exact ⟨⟨⟨0, u (n := 0) (by decide +kernel) (by decide), u (n := 8) (by decide +kernel) (by decide), u (n := 0) (by decide +kernel) (by decide), Nat.le_refl 0, by decide,
          by decide, by decide⟩, fun i h ↦ absurd h (Nat.not_lt_zero i)⟩,
        u (n := 0) (by decide +kernel) (by decide), u (n := 0) (by decide +kernel) (by decide), u (n := 4) (by decide +kernel) (by decide), u (n := 16) (by decide +kernel) (by decide),
        b (bs := (0 : E).toBytes) (by decide +kernel), b (bs := [0]) (by decide +kernel)⟩
    · refine ⟨u (n := 0x20010900) (by decide +kernel) (by decide), u (n := 1) (by decide +kernel) (by decide), by show NoWrap 0x20010900 88; unfold NoWrap; decide, fun j h' ↦ ?_⟩
      obtain rfl : j = 0 := Nat.lt_one_iff.mp h'
      exact ⟨⟨⟨0, u (n := 0) (by decide +kernel) (by decide), u (n := 8) (by decide +kernel) (by decide), u (n := 0) (by decide +kernel) (by decide), Nat.le_refl 0, by decide,
          by decide, by decide⟩, fun i h ↦ absurd h (Nat.not_lt_zero i)⟩,
        u (n := 1) (by decide +kernel) (by decide), u (n := 0) (by decide +kernel) (by decide), u (n := 4) (by decide +kernel) (by decide), u (n := 16) (by decide +kernel) (by decide),
        b (bs := (0 : E).toBytes) (by decide +kernel), b (bs := [0]) (by decide +kernel)⟩
  · interval_cases l <;> interval_cases s <;> exact u (by decide +kernel) (by decide)

omit [Host] in
/-- Task `i` copies its one chunk, rows `0 .. 16`, into the sixteen leaves of side `i`. -/
theorem tasks_fit : TasksFit y0.tasks y0.groups y0.lens := by
  intro t ht blk hb z0 hz
  have ht' : t < 2 := ht
  rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
  all_goals
    simp only [y0, List.getElem_cons_zero, List.getElem_cons_succ, List.getD_cons_zero, List.getD_cons_succ, List.mem_singleton] at hb hz ⊢
    obtain rfl := hb
    rw [show (16 - 0 + ProverAsm.Model.Bus.Leaves.chunk - 1) / ProverAsm.Model.Bus.Leaves.chunk = 1 by decide] at hz
    obtain rfl : z0 = 0 := by simpa using hz
    decide

theorem out_ok : ∀ l < 3, ∀ s < 3, NoWrap (yL.bases l s) (24 * yL.levelLen l s) ∧ (yL.bases l s).toNat % 8 = 0 ∧
    (0x20020000 ≤ (yL.bases l s).toNat ∧ (yL.bases l s).toNat + 24 * yL.levelLen l s ≤ 0x20030000) ∧
    ∀ l' < 3, ∀ s' < 3, (l, s) ≠ (l', s') → Apart (yL.bases l s) (24 * yL.levelLen l s) (yL.bases l' s') (24 * yL.levelLen l' s') := by
  have h : ∀ l < 3, ∀ s < 3, (base l s).toNat = 0x20020000 + 0x1000 * (3 * l + s) ∧ 24 * (16 / 4 ^ l) ≤ 0x1000 := by decide +kernel
  intro l hl s hs
  obtain ⟨h1, h2⟩ := h l hl s hs
  refine ⟨show (base l s).toNat + 24 * (16 / 4 ^ l) ≤ 2 ^ 64 by omega, show (base l s).toNat % 8 = 0 by omega,
    show 0x20020000 ≤ (base l s).toNat ∧ (base l s).toNat + 24 * (16 / 4 ^ l) ≤ 0x20030000 by omega, fun l' hl' s' hs' hne ↦ ?_⟩
  obtain ⟨h3, h4⟩ := h l' hl' s' hs'
  have hls : ¬ (l = l' ∧ s = s') := fun ⟨h5, h6⟩ ↦ hne (by rw [h5, h6])
  show (base l s).toNat + 24 * (16 / 4 ^ l) ≤ (base l' s').toNat ∨ (base l' s').toNat + 24 * (16 / 4 ^ l') ≤ (base l s).toNat
  omega

/-- An output byte's address. -/
theorem out_at {q : BitVec 64} (h : yL.Out q) : 0x20020000 ≤ q.toNat ∧ q.toNat < 0x20030000 := by
  obtain ⟨l, hl, s, hs, h⟩ := h
  obtain ⟨h1, -, h2, -⟩ := out_ok l hl s hs
  have := (NativeRustcX64.Sym.inRange_iff h1).mp h
  omega

variable {G C : Label → Nat}

/-- A constant's place: in its window. -/
theorem const_at (hF : HostFacts G C) {t : Label × List UInt8} (ht : t ∈ leavesRodata) :
    0x1000000 ≤ (addrOf t.1).toNat ∧ (addrOf t.1).toNat + t.2.length ≤ 0x5000000 := by
  obtain ⟨h1, h2, h3⟩ := part_at hF (table_label (rodata_image t ht)) (o := 0) (n := t.2.length) (by have := rodata_len t ht; omega)
  rw [BitVec.add_zero] at h1
  omega

/-- An input byte's address: in the records, or in a window of the image. -/
theorem in_at (hF : HostFacts G C) {q : BitVec 64} (h : yL.inputs q) :
    (0x20010000 ≤ q.toNat ∧ q.toNat < 0x20011000) ∨ (0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000) := by
  obtain ⟨r, hr, h⟩ := h
  rcases List.mem_cons.mp hr with rfl | hr
  · exact .inl ((NativeRustcX64.Sym.inRange_iff (by decide)).mp h)
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
    have h1 := const_at hF ht
    have h : InRange (addrOf t.1 + BitVec.ofNat 64 0) t.2.length q := h
    rw [BitVec.add_zero] at h
    have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp h
    omega

/-- A byte of a constant is an input. -/
theorem const_in (hF : HostFacts G C) {t : Label × List UInt8} (ht : t ∈ leavesRodata) {i : Nat} (hi : i < t.2.length) : yL.inputs (addrOf t.1 + BitVec.ofNat 64 i) := by
  refine ⟨partOf (t.1, 0, t.2.length), List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨t, ht, rfl⟩, rfl⟩), ?_⟩
  show InRange (addrOf t.1 + BitVec.ofNat 64 0) t.2.length _
  rw [BitVec.add_zero]
  exact inRange_ofNat hi (by have := const_at hF ht; omega)

/-- **The job's invariant**, in a memory with the job's records and the image's constants, all its low bytes data memory. -/
theorem leaves_inv (hF : HostFacts G C) {d : DataMem} (hI : ∀ e ∈ esL, HoldsAt d e.1 e.2.2) (hT : ∀ t ∈ leavesRodata, TableDataAt d t)
    (hm : ∀ q : BitVec 64, q.toNat < 0x40001000 → (d.get? q).isSome) : LeavesInv yL d := by
  have hl : ∀ e ∈ esL, e.2.2.length = e.2.1 := data_leaves.len
  have map : ∀ {a : BitVec 64} {n : Nat}, a.toNat + n ≤ 0x40001000 → Mapped d a n := fun {a n} h i hi ↦
    hm _ (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega)
  refine ⟨reads_0 hI fun t ht ↦ (hT t ht).1, fun d' hd ↦ reads_0 (fun e he j hj ↦ ?_) fun t ht j hj ↦ ?_, fun r hr ↦ ?_, fun q hq hi ↦ ?_,
    fun i hi ↦ const_in hF one_rodata (by rw [eLen]; exact hi), ?_, fun t ht ↦ ⟨?_, (hT t ht).2, fun i hi ↦ const_in hF ht hi⟩, tasks_fit, fun grp hg blk hb ↦ ?_,
    fun l hl s hs ↦ ⟨map ?_, (out_ok l hl s hs).1, (out_ok l hl s hs).2.1, (out_ok l hl s hs).2.2.2⟩⟩
  · have h1 := es_in e he
    have h2 := hl e he
    have e1 : (e.1 + BitVec.ofNat 64 j).toNat = e.1.toNat + j := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hd _ (rec_in (by omega) (by omega))]
    exact hI e he j hj
  · rw [hd _ (const_in hF ht hj)]
    exact (hT t ht).1 j hj
  · rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨map (by decide), by unfold NoWrap; decide⟩
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hr
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
      have h1 := const_at hF ht
      show Mapped d (addrOf t.1 + BitVec.ofNat 64 0) t.2.length ∧ NoWrap (addrOf t.1 + BitVec.ofNat 64 0) t.2.length
      rw [BitVec.add_zero]
      exact ⟨map (by omega), by unfold NoWrap; omega⟩
  · have h1 := out_at hq
    have h2 := in_at hF hi
    omega
  · have := const_at hF one_rodata
    simp only [eLen] at this
    unfold NoWrap
    show (addrOf oneLabel).toNat + 24 ≤ _
    omega
  · have := const_at hF ht
    unfold NoWrap
    omega
  · simp only [yL, y0, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl <;> (simp only [List.mem_singleton] at hb; subst hb; decide)
  · have := (out_ok l hl s hs).2.2.1
    omega

/-- The place of the word of `WORKER_ID`. -/
theorem cell_at (hT : ThreadFacts C) : 0x30000000 ≤ cellW.toNat ∧ cellW.toNat + 8 ≤ 0x30000098 := by
  obtain ⟨e, h⟩ := hT.addr _ worker_mem
  simp only at e h
  have hb : (tbP : BitVec 64).toNat = 0x30000000 := by decide
  show 0x30000000 ≤ (tbP + addrOf workerIdDtpoffLabel).toNat ∧ (tbP + addrOf workerIdDtpoffLabel).toNat + 8 ≤ 0x30000098
  rw [e, BitVec.toNat_add, hb, BitVec.toNat_ofNat]
  omega

variable [End]

/-- Off the word of `WORKER_ID` a worker's memory is the state's. -/
theorem dL_off (hT : ThreadFacts C) {i : Nat} {q : BitVec 64} (h : q.toNat < 0x30000000 ∨ 0x30000098 ≤ q.toNat) : (dL G C i).get? q = (dT G C esL).get? q :=
  storeAll_off fun e he ↦ by
    rw [List.mem_singleton] at he
    subst he
    have := cell_at hT
    exact ⟨rfl, by simp only; omega, by simp only; omega⟩

theorem dL_kept {i : Nat} : Kept (dT G C esL) (dL G C i) :=
  storeAll_kept _ _ fun e he ↦ by rw [List.mem_singleton] at he; subst he; exact (show 8 ≤ 2 ^ 64 by decide)

theorem dL_cell (hT : ThreadFacts C) {i : Nat} (hi : i < 2) : ProverAsm.Runtime.WordAt (dL G C i) cellW 8 i := by
  have h : HoldsAt (dL G C i) cellW (w i) := holdsAt_storeAll [(cellW, 8, w i)] _ (fun e he ↦ by rw [List.mem_singleton] at he; subst he; rfl)
    ⟨fun r hr ↦ by rw [List.map_singleton, List.mem_singleton] at hr; subst hr; have := cell_at hT; simp only; omega, List.pairwise_singleton _ _⟩ _ List.mem_cons_self
  have := ProverAsm.Witness.TranscriptTier.wordAt8 h
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> exact this

/-- Worker `i`'s stack. -/
theorem stack_at {S i : Nat} (hi : i < 2) (hS : S ≤ 0x100000) : StackAt (mL G C i) S (0x23F00008 + 0x2000000 * i) (0x24000008 + 0x2000000 * i) where
  rsp := rfl
  room := by omega
  low := by omega
  top := by omega

/-- **The conditions of `LeavesRun` hold together, with two workers**: the pool is ready with two threads; the job's conditions; and worker `i` is at the entry of the claim of
task `i`, as `ClaimRunAlloc` asks. The two claims tile the job, and their memories differ in the word of `WORKER_ID` only. -/
theorem leaves_two (hF : HostFacts G C) (hT : ThreadFacts C) {S : Nat} (hS : S ≤ 0x100000) (vt : BitVec 64) :
    (RtAt (wrt 64) sT (dT G C esL) ∧ PoolReady sT 2 pE wE cellW (scW C) (dT G C esL)) ∧
    (LeavesFilled yL ∧ LeavesRoom yL ∧ runtimeSyms.Pairwise (fun l l' ↦ Apart (gotAddr l) 8 (gotAddr l') 8) ∧ ∀ q, LeavesJ yL q → GotApart q 1) ∧
    Tiles 2 0 (leavesJob yL vt).tasks [cl 0, cl 1] ∧
    (∀ i < 2, ClaimOf 2 (leavesJob yL vt).tasks (cl i) ∧
      ClaimPre S (leavesJob yL vt) cellW (LeavesInv yL) (LeavesJ yL) (fun _ _ ↦ True) (cl i) (mL G C i) ∧ GotSeen (mL G C i) S ∧ HoleUnmapped (mL G C i).dmem) ∧
    ∀ i < 2, ∀ q, ¬ InRange cellW 8 q → (mL G C i).dmem.get? q = (dT G C esL).get? q := by
  have hD := data_leaves
  have hrt := rtAt hF hD
  have hJ : ∀ q, LeavesJ yL q → (0x20010000 ≤ q.toNat ∧ q.toNat < 0x20030000) ∨ (0x1000000 ≤ q.toNat ∧ q.toNat < 0x5000000) := fun q hq ↦ by
    rcases hq with hq | hq
    · have := in_at hF hq; omega
    · have := out_at hq; omega
  refine ⟨⟨hrt, pool_readyT hF hT hD⟩, ⟨leaves_filled, leaves_room, hrt.2.2.2.2, fun q hq ↦ got_free hF fun p hp ↦ ?_⟩, ?_, fun i hi ↦ ?_, fun i hi q hq ↦ ?_⟩
  · rw [byte_one hp]
    have := hJ q hq
    omega
  · exact ⟨rfl, Nat.one_pos, show 1 ≤ 2 by decide, show 0 < 2 by decide, rfl, show 1 < 2 by decide, show 2 ≤ 2 by decide, show 1 < 2 by decide, show 2 ≤ 2 by decide⟩
  · have hs := stack_at (G := G) (C := C) hi hS
    have some_at : ∀ q : BitVec 64, q.toNat < 0x40001000 → ((dL G C i).get? q).isSome := fun q hq ↦ dL_kept q (dT_some hD hq)
    have hrsp : (rspOf (mL G C i)).toNat = 0x24000008 + 0x2000000 * i := by
      rw [hs.rsp, BitVec.toNat_ofNat]; omega
    refine ⟨⟨Nat.lt_succ_self i, hi, hi⟩, ⟨rfl, ?_, ?_, ⟨by omega, by omega, fun j hj ↦ some_at _ ?_⟩, by omega, fun q hq hj ↦ ?_, dL_cell hT hi,
      leaves_inv hF (fun e he j hj ↦ ?_) (fun t ht ↦ ⟨fun j hj ↦ ?_, ?_⟩) some_at, trivial, rfl⟩, ⟨fun l hl ↦ ?_, fun q hq ↦ got_free hF fun p hp ↦ ?_⟩, fun p hp ↦ ?_⟩
    · show (BitVec.ofNat 64 i).toNat = i
      rw [BitVec.toNat_ofNat]; omega
    · show (BitVec.ofNat 64 (i + 1)).toNat = i + 1
      rw [BitVec.toNat_ofNat]; omega
    · have := hs.inside (q := rspOf (mL G C i) - BitVec.ofNat 64 S + BitVec.ofNat 64 j) (inRange_ofNat hj (by omega))
      omega
    · have h1 := hs.inside hq
      have h2 := hJ q hj
      omega
    · have h1 := es_in e he
      have h2 := hD.len e he
      refine (dL_off hT ?_).trans (dT_holds hD e he j hj)
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · have h1 := const_at hF ht
      refine (dL_off hT ?_).trans (((file_at hF hD).table t (rodata_image t ht)).1 j hj)
      show ((addrOf t.1) + BitVec.ofNat 64 j).toNat < _ ∨ _
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    · exact ((file_at hF hD).table t (rodata_image t ht)).2
    · obtain ⟨h1, h2, -⟩ := hrt.2.2.1 l hl
      refine ⟨h1.of_agree fun j hj ↦ dL_off hT ?_, h2⟩
      obtain ⟨e, h3, h4⟩ := hF.slot l (List.mem_append_right _ hl)
      rw [e, EntryLoaded.nat_add (by omega)]
      omega
    · rw [byte_one hp]
      have := hs.inside hq
      omega
    · have h0 := hole_unmapped (G := G) (C := C) hD p hp
      show ((dL G C i).get? p).isNone
      rw [dL_off hT]
      · exact h0
      · by_contra hc
        rw [Option.isNone_iff_eq_none] at h0
        have := dT_some (G := G) (C := C) hD (q := p) (by omega)
        rw [h0] at this
        cases this
  · refine ProverAsm.Witness.Commit.get?_storeAll_out q _ _ fun e he j hj hc ↦ ?_
    rw [List.mem_singleton] at he
    subst he
    exact hq (hc ▸ inRange_ofNat hj (by decide))

end

/-- **Each of the two claims has its confined walk**, on a host that places the trampoline, `fill`, `products_into` and its kernel. -/
theorem leaves_two_run [Host] [End] {G C : Label → Nat} (hF : HostFacts G C) (hT : ThreadFacts C) {k kf kpi kk : Nat}
    (hp : NativeRustcX64.Placed ProverX64V3Clmul.Bus.BuildLeavesClosure8Closure0.code k) (hpf : NativeRustcX64.Placed ProverX64V3Clmul.Bus.LeafBlockFill.code kf)
    (hpp : NativeRustcX64.Placed ProverX64V3Clmul.Bus.GkrProductsInto.code kpi) (hpk : NativeRustcX64.Placed ProverX64V3Clmul.Bus.ProductsIntoClosure0.code kk)
    (vt : BitVec 64) : ∃ N : Claim → Nat, ∀ i < 2,
      AllocGo (wrt 64) 0x100000 (tbE i) (RdNum False (tbE i) yL.inputs) (leavesW yL (cl i)) (mL G C i) (fun _ _ ↦ True) (ClaimNull (leafCalls kf))
        (fun bs st ↦ bs = [] ∧ ProverAsm.Runtime.ClaimEnd (leavesEff yL) (leavesW yL) (cl i) (mL G C i) st) (N (cl i)) [] ⟨mL G C i, (leavesJob yL vt).entry⟩ := by
  obtain ⟨-, ⟨h1, h2, h3, h4⟩, -, h5, -⟩ := leaves_two hF hT (S := 0x100000) (Nat.le_refl _) vt
  obtain ⟨N, hN⟩ := leavesRunAt (rt := wrt 64) (S := 0x100000) (S' := 4096) (Sr := 64) hp hpf hpp hpk (Nat.le_refl _) (by decide) (by decide) (by decide) cellW 2 tbE yL vt h1 h2 h3 h4
  exact ⟨N, fun i hi ↦ hN (cl i) (h5 i hi).1 _ (h5 i hi).2.1 (h5 i hi).2.2.1 (fun h ↦ h.elim) (h5 i hi).2.2.2⟩

#guard_axioms leaves_two
#guard_axioms leaves_two_run

end

end ProverAsm.Witness.LeavesTwo
