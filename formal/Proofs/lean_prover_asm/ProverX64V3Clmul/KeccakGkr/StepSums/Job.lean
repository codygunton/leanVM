module

public import ProverX64V3Clmul.KeccakGkr.Prove.Contract
public import ProverX64V3Clmul.KeccakGkr.Prove.Mid.Seams
public import Bridge.ProverAsm.Statement.Runtime.Pool
public import ProverAsm.Model.KeccakGkr.Open.StepSumsGroups
public import ProverAsm.Model.KeccakGkr.Open.Prove
public import ProverAsm.Runtime.TaskRegions
public import ProverAsm.Runtime.RegsIn
public import ProverAsm.Heavy

/-!
# `step_sums::<K>`'s sums job: its memory and its effect

`step_sums` publishes, for `K` weight tables (`K = 1` in `open`, `K = 2` in `Witness::prove`), the job whose task `t` adds to the elements of the
chunk `t` of the buffer (`512` steps of `K` `F192`s) the folds of the groups of slots: element `K x + k` gets, for each group of the table `k`, the
row of step `x` of `fold_group` on the group's slots.

- `Layout`, `JobEnv`: the job's memory as a claim reads it; `Reads` its bytes; `Layout.buf` the buffer the claims write.
- `Layout.newE`, `Layout.eff`: an element's value after its task, a claim's effect; the elements are tasks on disjoint regions
  (`Layout.taskRegions`), `Layout.sums_at` what all the tasks leave on a buffer of zeros: the model's `stepSums`.
- `Layout.BufAt`: the buffer in the middle of a claim: at task `t`'s group `g`, block `b`, element `x` has had its first `Layout.doneG` groups;
  `bufAt_start`, `bufAt_block`, `bufAt_nextGroup`, `bufAt_nextTask` and `bufAt_end` follow the trampoline's loops.
-/

namespace ProverX64V3Clmul.KeccakGkr.StepSums

open NativeRustcX64 hiding rcAddr
open ProverAsm.Runtime ProverX64V3Clmul.KeccakGkr.Prove
open ProverAsm.Statement (SliceAt F192At KAt)
open ProverAsm.Statement.Commit (UsizeAt)
open ProverAsm.Statement.TranscriptTier (Region)
open LeanVM.Parameters (E)

/-! ## The job -/

@[expose] public section

/-- **The sums job's layout**: the environment's words, the buffer, the groups, the folds and
`committed`. -/
structure Layout where
  /-- The job's `data`: the word holding `pr`. -/
  e : BitVec 64
  /-- `&fr` at `0`, `&view` at `8`. -/
  pr : BitVec 64
  /-- The word holding `f`. -/
  fr : BitVec 64
  /-- `step_sums`' closure: `&groups`, `&folds`, `committed`'s pointer and length, `&n`. -/
  f : BitVec 64
  /-- The chunks' slice: the buffer, the width, the length. -/
  view : BitVec 64
  /-- The word holding `n`. -/
  np : BitVec 64
  /-- The buffer, `24 K` bytes an entry. -/
  buf : BitVec 64
  /-- The shape: `n = sh.n` entries. -/
  sh : ProverAsm.Model.KeccakGkr.Shape
  /-- `groups`' `Vec` and its buffer, the groups and their slots' pointers. -/
  gv : BitVec 64
  gp : BitVec 64
  gs : List (Nat × List Nat)
  sps : List (BitVec 64)
  /-- `folds`' `Vec` and its buffer, the folds' blocks. -/
  fv : BitVec 64
  fp : BitVec 64
  tns : List (BitVec 64 × BitVec 64)
  /-- The weight tables the groups' rows come from. -/
  wts : List (Array LeanVM.Parameters.E)
  /-- `committed`'s pointer and words. -/
  cp : BitVec 64
  committed : Array LeanVM.Parameters.K
  /-- The job's vtable and trampoline. -/
  vt : Kraken.Label
  tramp : Kraken.Label

namespace Layout

/-- The tables. -/
abbrev K (y : Layout) : Nat := y.wts.length

/-- The steps, `2^n_log`. -/
abbrev n (y : Layout) : Nat := y.sh.n

/-- The buffer's elements, `K` a step. -/
abbrev N (y : Layout) : Nat := y.K * y.n

/-- The chunks' width in steps, `min 512 n`. -/
abbrev w (y : Layout) : Nat := min 512 y.n

/-- The task count, `⌈n / w⌉`. -/
abbrev tasks (y : Layout) : Nat := (y.n + y.w - 1) / y.w

/-- A group's row: the `64` weights of each of its slots in its table. -/
def row (y : Layout) (g : Nat × List Nat) : Array E := ProverAsm.Model.KeccakGkr.groupRow (y.wts.getD g.1 #[]) g.2

/-- The model's sums, flat. -/
def sums (y : Layout) : Array E := ProverAsm.Model.KeccakGkr.stepSums y.sh y.committed y.wts

/-- The folds' blocks. -/
def foldBls (y : Layout) : List Region := (y.gs.zip y.tns).flatMap fun x ↦ foldBl (y.row x.1) x.2

end Layout

variable [Kraken.Labels]

/-- The job: the environment `e`, the vtable, `⌈n / w⌉` tasks, the trampoline. -/
def job (y : Layout) : Job := ⟨y.e, addrOf y.vt, y.tasks, Kraken.label! y.tramp⟩

/-- **The memory that the job reads**, `d`: the environment's words, the groups with the slots' pointers `sps`, the folds (`FoldAt`), `committed`;
the groups are those of the tables `wts` (`stepGroups`), `n` positive. -/
structure JobEnv (y : Layout) (d : DataMem) : Prop where
  e : WordAt d y.e 8 y.pr.toNat
  pr : WordAt d y.pr 8 y.fr.toNat ∧ WordAt d (y.pr + 8#64) 8 y.view.toNat
  fr : WordAt d y.fr 8 y.f.toNat
  f : WordAt d y.f 8 y.gv.toNat ∧ WordAt d (y.f + 8#64) 8 y.fv.toNat ∧
    WordAt d (y.f + 16#64) 8 y.cp.toNat ∧ WordAt d (y.f + 24#64) 8 y.committed.size ∧
    WordAt d (y.f + 32#64) 8 y.np.toNat
  view : WordAt d y.view 8 y.buf.toNat ∧ WordAt d (y.view + 8#64) 8 y.w ∧
    WordAt d (y.view + 16#64) 8 y.n
  np : WordAt d y.np 8 y.n
  n_pos : 0 < y.n
  gv : WordAt d (y.gv + 8#64) 8 y.gp.toNat ∧ WordAt d (y.gv + 16#64) 8 y.gs.length
  gs : y.gs = ProverAsm.Model.KeccakGkr.stepGroups y.wts
  sps : y.sps.length = y.gs.length
  groups : y.gp.toNat + 24 * y.gs.length ≤ 2 ^ 64 ∧
    ∀ i < y.gs.length,
      UsizeAt d (y.gp + BitVec.ofNat 64 (24 * i)) (y.gs.getD i (0, [])).1 ∧
      UsizeAt d (y.gp + BitVec.ofNat 64 (24 * i + 8)) (y.sps.getD i 0).toNat ∧
      UsizeAt d (y.gp + BitVec.ofNat 64 (24 * i + 16)) (y.gs.getD i (0, [])).2.length ∧
      UsizesAt d (y.sps.getD i 0) (y.gs.getD i (0, [])).2
  fv : WordAt d (y.fv + 8#64) 8 y.fp.toNat ∧ WordAt d (y.fv + 16#64) 8 y.gs.length
  tns : y.tns.length = y.gs.length
  folds : y.fp.toNat + 56 * y.gs.length ≤ 2 ^ 64 ∧
    ∀ i < y.gs.length, FoldAt d (y.fp + BitVec.ofNat 64 (56 * i)) (y.row (y.gs.getD i (0, [])))
      (y.tns.getD i (0, 0)).1 (y.tns.getD i (0, 0)).2
  committed : SliceAt 8 8 (KAt fun _ ↦ True) d y.cp.toNat y.committed.toList
  /-- The folds' blocks do not wrap around (`fold_group`'s `FoldBitFoldAt`). -/
  foldNw : ∀ b ∈ y.foldBls, NoWrap b.1 b.2
  /-- Each group's slot `s` has its `n` words in `committed`, so `fold_group`'s `s · n + start`
  (`start < n`) is below `2 ^ 64`. -/
  slots : ∀ g ∈ y.gs, ∀ s ∈ g.2, (s + 1) * y.n ≤ y.committed.size
  /-- The shape's steps, `2 ^ n_log`, are whole chunks of `512` (`Shape.Valid`). -/
  nLog9 : 9 ≤ y.sh.nLog
  /-- The permutation table and `fold_group`'s masks. -/
  perm : ConstAt (fun _ ↦ True) d permLabel 512 permValue
  masks : ∀ N ∈ FoldGroup.chunkCounts, ConstAt (fun _ ↦ True) d (FoldGroup.maskLabel N) 1 15
  /-- The environment's objects do not wrap around. -/
  nw : NoWrap y.e 8 ∧ NoWrap y.pr 16 ∧ NoWrap y.view 24 ∧ NoWrap y.fr 8 ∧ NoWrap y.f 40 ∧ NoWrap y.gv 24 ∧ NoWrap y.fv 24 ∧ NoWrap y.np 8
  /-- The groups' slots are apart from what a fold reads besides. -/
  slAp : ∀ i < y.gs.length, ∀ q, InRange (y.sps.getD i 0) (8 * (y.gs.getD i (0, [])).2.length) q →
    ¬ (InRange y.fp (56 * y.gs.length) q ∨ (∃ b ∈ y.foldBls, InRange b.1 b.2 q) ∨ InRange y.cp (8 * y.committed.size) q ∨
      (∃ N ∈ FoldGroup.chunkCounts, q = addrOf (FoldGroup.maskLabel N)) ∨ InRange (gotAddr "memset") 8 q)

/-- **The bytes the job reads**: the environment's words, the groups' `Vec`, buffer and slots, the
folds' `Vec`, buffer and blocks, `n`'s word, `committed`, the permutation table and the masks. -/
def Reads (y : Layout) (q : BitVec 64) : Prop :=
  InRange y.e 8 q ∨ InRange y.pr 16 q ∨ InRange y.fr 8 q ∨ InRange y.f 40 q ∨
    InRange y.view 24 q ∨ InRange y.np 8 q ∨ InRange y.gv 24 q ∨
    InRange y.gp (24 * y.gs.length) q ∨
    (∃ i < y.gs.length, InRange (y.sps.getD i 0) (8 * (y.gs.getD i (0, [])).2.length) q) ∨
    InRange y.fv 24 q ∨ InRange y.fp (56 * y.gs.length) q ∨
    (∃ b ∈ y.foldBls, InRange b.1 b.2 q) ∨ InRange y.cp (8 * y.committed.size) q ∨
    InRange (addrOf permLabel) 512 q ∨
    ∃ N ∈ FoldGroup.chunkCounts, q = addrOf (FoldGroup.maskLabel N)

/-- **The job's bytes**: what it reads and the buffer. -/
def Bytes (y : Layout) (q : BitVec 64) : Prop := Reads y q ∨ InRange y.buf (24 * y.N) q


end

@[expose] public section

/-- The `E` at `a`: its three limbs, `8` bytes each, little-endian. -/
def eOf (d : DataMem) (a : BitVec 64) : E :=
  ⟨⟨UInt64.ofNat (wordOf d a 8)⟩, ⟨UInt64.ofNat (wordOf d (a + 8#64) 8)⟩,
    ⟨UInt64.ofNat (wordOf d (a + 16#64) 8)⟩⟩

namespace Layout

/-- Element `x`'s address. -/
abbrev elA (y : Layout) (x : Nat) : BitVec 64 := y.buf + BitVec.ofNat 64 (24 * x)

/-- Group `g`'s fold at step `s`: row `stepInv (s % 64)` of `fold_group` on the block from `s / 64 · 64`. -/
def groupAt (y : Layout) (g : Nat × List Nat) (s : Nat) : E :=
  (ProverAsm.Model.KeccakGkr.foldGroup (ProverAsm.Model.KeccakGkr.groupChunks g.2.length)
    (ProverAsm.Model.KeccakGkr.BitFold.new (y.row g)) y.committed y.n g.2 (s / 64 * 64)).getD
    (ProverAsm.Model.KeccakGkr.stepInv (s % 64)) 0

/-- **Element `x` after the first `G` groups**, from `d`: the folds at its step of the groups of its table among them added, in order. -/
def partE (y : Layout) (d : DataMem) (x G : Nat) : E :=
  ((y.gs.take G).filter fun g ↦ g.1 = x % y.K).foldl (fun a g ↦ a + y.groupAt g (x / y.K)) (eOf d (y.elA x))

/-- **Element `x` after its task**, from `d`. -/
def newE (y : Layout) (d : DataMem) (x : Nat) : E := y.partE d x y.gs.length

/-- Element `x`'s bytes. -/
def elReg (y : Layout) (x : Nat) (p : BitVec 64) : Prop := InRange (y.elA x) 24 p

/-- Element `x`'s effect. -/
def elEff (y : Layout) (x : Nat) (d : DataMem) : DataMem := writeBytes d (y.elA x) (fun o ↦ (y.newE d x).toBytes.getD o 0) 24

/-- Task `t`'s first element. -/
def lo (y : Layout) (t : Nat) : Nat := 512 * y.K * t

/-- Task `t`'s end. -/
def hi (y : Layout) (t : Nat) : Nat := y.lo t + 512 * y.K

/-- **Task `t`**: its chunk's elements. -/
def task (y : Layout) : Nat → DataMem → DataMem := rangeTask y.elEff y.N y.lo y.hi

/-- Task `t`'s bytes. -/
def reg (y : Layout) : Nat → BitVec 64 → Prop := rangeReg y.elReg y.N y.lo y.hi

/-- **The job's effect**: a claim's tasks in order. -/
def eff (y : Layout) : Claim → DataMem → DataMem := regionsEff y.task y.tasks

/-- **The groups element `x` has had**, in a claim from task `s`, at task `t`'s group `g`, block `b` (`64` steps). -/
def doneG (y : Layout) (s t g b x : Nat) : Nat :=
  if y.lo s ≤ x ∧ x < y.lo t then y.gs.length
  else if y.lo t ≤ x ∧ x < y.lo t + 64 * y.K * b then g + 1
  else if y.lo t ≤ x ∧ x < y.hi t then g
  else 0

/-- **The buffer at a cut** of the claim from task `s` on `d0`, at task `t`'s group `g`, block `b`. -/
def BufAt (y : Layout) (d0 : DataMem) (s t g b : Nat) (d : DataMem) : Prop :=
  ∀ x < y.N, BytesAt d (y.elA x) (y.partE d0 x (y.doneG s t g b x)).toBytes

end Layout

end

/-! ## Elements and their bytes -/

public section

/-- A word's 8 little-endian bytes, as `leBytes` and as `wordBytes`. -/
theorem leBytes_wordBytes (w : UInt64) :
    ProverAsm.Statement.leBytes 8 w.toNat = LeanVM.Protocol.KeccakHash.wordBytes w := by
  apply List.ext_getElem
    (by simp [ProverAsm.Statement.leBytes, LeanVM.Protocol.KeccakHash.wordBytes])
  intro i h1 h2
  simp only [ProverAsm.Statement.leBytes, LeanVM.Protocol.KeccakHash.wordBytes, List.getElem_map,
    List.getElem_range]
  simp only [ProverAsm.Statement.leBytes, List.length_map, List.length_range] at h1
  apply UInt8.toNat.inj
  rw [UInt8.toNat_ofNat', UInt64.toNat_toUInt8, UInt64.toNat_shiftRight]
  have : (8 * i).toUInt64.toNat % 64 = 8 * i := by
    rw [Nat.toUInt64_eq, UInt64.toNat_ofNat']; omega
  rw [this, Nat.shiftRight_eq_div_pow, show (256 : Nat) ^ i = 2 ^ (8 * i) by rw [Nat.pow_mul]]
  omega

theorem bytesAt_take {d : DataMem} {a : BitVec 64} {l : List UInt8} (h : BytesAt d a l) (n : Nat) :
    BytesAt d a (l.take n) := fun i hi ↦ by
  rw [List.getElem_take]
  exact h i (by simp at hi; omega)

theorem bytesAt_drop {d : DataMem} {a : BitVec 64} {l : List UInt8} (h : BytesAt d a l) (o : Nat) :
    BytesAt d (a + BitVec.ofNat 64 o) (l.drop o) := fun i hi ↦ by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, List.getElem_drop]
  exact h (o + i) (by simp at hi; omega)

/-- A `K` word from its 8 bytes. -/
theorem kAt_of_bytes {d : DataMem} {a : BitVec 64} {y : LeanVM.Parameters.K}
    (h : BytesAt d a y.toBytes) : ProverAsm.Statement.KAt (fun _ ↦ True) d a y :=
  ⟨UInt64.toNat_lt _, by rw [leBytes_wordBytes]; exact h, fun _ _ ↦ trivial⟩

/-- **An `F192` from its 24 bytes** (`E.toBytes`). -/
theorem f192At_of_bytes {d : DataMem} {a : BitVec 64} {x : LeanVM.Parameters.E}
    (h : BytesAt d a x.toBytes) : ProverAsm.Statement.F192At (fun _ ↦ True) d a x := by
  have hl : ∀ y : LeanVM.Parameters.K, y.toBytes.length = 8 := fun y ↦ by
    simp [LeanVM.Parameters.K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
  have e2 : x.toBytes = (x.c0.toBytes ++ x.c1.toBytes) ++ x.c2.toBytes := rfl
  have e : x.toBytes = x.c0.toBytes ++ (x.c1.toBytes ++ x.c2.toBytes) := by
    rw [e2, List.append_assoc]
  have h0 := bytesAt_take h 8
  have h1 := bytesAt_take (bytesAt_drop h 8) 8
  have h2 := bytesAt_drop h 16
  rw [e, List.take_left' (hl _)] at h0
  rw [e, List.drop_left' (hl _), List.take_left' (hl _)] at h1
  rw [e2, List.drop_left' (by rw [List.length_append, hl, hl])] at h2
  exact ⟨kAt_of_bytes h0, kAt_of_bytes h1, kAt_of_bytes h2⟩

/-- An `E` of zero bytes is `0`. -/
theorem eOf_zero {d : DataMem} {a : BitVec 64}
    (h : ∀ i < 24, d.get? (a + BitVec.ofNat 64 i) = some 0) : eOf d a = 0 := by
  have hw : ∀ o, o + 8 ≤ 24 → wordOf d (a + BitVec.ofNat 64 o) 8 = 0 := fun o ho ↦
    List.sum_eq_zero fun v hv ↦ by
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, h (o + i) (by simp at hi; omega)]
      simp
  have h0 := hw 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
  unfold eOf
  rw [h0, hw 8 (by decide), hw 16 (by decide)]
  rfl

theorem foldl_add_eq {α : Type} (f : α → LeanVM.Parameters.E) :
    ∀ (l : List α) (a : LeanVM.Parameters.E), l.foldl (fun a g ↦ a + f g) a = a + (l.map f).sum
  | [], a => by simp
  | g :: l, a => by rw [List.foldl_cons, foldl_add_eq f l, List.map_cons, List.sum_cons, add_assoc]

theorem toBytes_length (e : LeanVM.Parameters.E) : e.toBytes.length = 24 := by
  simp [LeanVM.Parameters.E.toBytes, LeanVM.Parameters.K.toBytes,
    LeanVM.Protocol.KeccakHash.wordBytes]

/-- An `F192` from its 24 bytes, byte by byte. -/
theorem f192At_of_getD {d : DataMem} {a : BitVec 64} {e : LeanVM.Parameters.E}
    (h : ∀ j < 24, d.get? (a + BitVec.ofNat 64 j) = some (e.toBytes.getD j 0)) :
    ProverAsm.Statement.F192At (fun _ ↦ True) d a e :=
  f192At_of_bytes fun j hj ↦ by
    rw [h j (by rw [toBytes_length] at hj; exact hj), List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hj, Option.getD_some]

theorem wordOf_lt (d : DataMem) (a : BitVec 64) : ∀ n, wordOf d a n < 256 ^ n
  | 0 => by simp [wordOf]
  | n + 1 => by
    have ih := wordOf_lt d a n
    have hb := UInt8.toNat_lt ((d.get? (a + BitVec.ofNat 64 n)).getD 0)
    unfold wordOf at ih ⊢
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
      pow_succ]
    have : ((d.get? (a + BitVec.ofNat 64 n)).getD 0).toNat * 256 ^ n ≤ 255 * 256 ^ n :=
      Nat.mul_le_mul_right _ (by omega)
    omega

/-- Bytes in memory, two pieces. -/
theorem bytesAt_append {d : DataMem} {a : BitVec 64} {xs ys : List UInt8} (hx : BytesAt d a xs)
    (hy : BytesAt d (a + BitVec.ofNat 64 xs.length) ys) : BytesAt d a (xs ++ ys) := by
  intro i hi
  by_cases h : i < xs.length
  · rw [List.getElem_append_left h]
    exact hx i h
  · rw [List.getElem_append_right (by omega)]
    have := hy (i - xs.length) (by simp at hi; omega)
    rwa [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' (by omega)] at this

/-- The eight bytes of a word of data memory are its `K`'s. -/
theorem bytesAt_word {d : DataMem} {a : BitVec 64} (h : Mapped d a 8) :
    BytesAt d a (LeanVM.Parameters.K.toBytes ⟨UInt64.ofNat (wordOf d a 8)⟩) := by
  have hlt : wordOf d a 8 < 2 ^ 64 := wordOf_lt d a 8
  have e : LeanVM.Parameters.K.toBytes ⟨UInt64.ofNat (wordOf d a 8)⟩ =
      ProverAsm.Statement.leBytes 8 (wordOf d a 8) := by
    rw [LeanVM.Parameters.K.toBytes, ← leBytes_wordBytes, UInt64.toNat_ofNat_of_lt' hlt]
  rw [e]
  intro i hi
  have hi' : i < 8 := by simpa [ProverAsm.Statement.leBytes] using hi
  rw [WordAt.byte (show WordAt d a 8 (wordOf d a 8) from ⟨h, rfl⟩) hi']
  simp only [ProverAsm.Statement.leBytes, List.getElem_map, List.getElem_range]
  apply congrArg some
  apply UInt8.toNat_inj.mp
  simp only [UInt8.toNat_ofNat', Nat.mod_mod]

/-- **The 24 bytes of data memory at `a` are the bytes of the `E` there** (`eOf`). -/
theorem bytesAt_eOf {d : DataMem} {a : BitVec 64} (h : Mapped d a 24) :
    BytesAt d a (eOf d a).toBytes := by
  have hm : ∀ o, o + 8 ≤ 24 → Mapped d (a + BitVec.ofNat 64 o) 8 := fun o ho i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h _ (by omega)
  have h0 := bytesAt_word (hm 0 (by decide))
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
  have h1 := bytesAt_word (hm 8 (by decide))
  have h2 := bytesAt_word (hm 16 (by decide))
  have hl : ∀ y : LeanVM.Parameters.K, y.toBytes.length = 8 := fun y ↦ by
    simp [LeanVM.Parameters.K.toBytes, LeanVM.Protocol.KeccakHash.wordBytes]
  refine bytesAt_append (bytesAt_append h0 ?_) ?_
  · rw [hl]; exact h1
  · rw [List.length_append, hl, hl]; exact h2

theorem eOf_congr {d d' : DataMem} {a : BitVec 64}
    (h : ∀ i < 24, d.get? (a + BitVec.ofNat 64 i) = d'.get? (a + BitVec.ofNat 64 i)) :
    eOf d a = eOf d' a := by
  have hw : ∀ o, o + 8 ≤ 24 → wordOf d (a + BitVec.ofNat 64 o) 8 = wordOf d' (a + BitVec.ofNat 64 o) 8 :=
    fun o ho ↦ wordOf_congr fun i hi ↦ by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact h (o + i) (by omega)
  have h0 := hw 0 (by decide)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h0
  unfold eOf
  rw [h0, hw 8 (by decide), hw 16 (by decide)]

end

/-! ## The tasks -/

public section

namespace Layout

variable (y : Layout)

theorem lo_succ (t : Nat) : y.lo (t + 1) = y.hi t := by simp only [lo, hi]; ring

theorem lo_mono {s t : Nat} (h : s ≤ t) : y.lo s ≤ y.lo t := Nat.mul_le_mul_left _ h

theorem hi_le {s t : Nat} (h : s < t) : y.hi s ≤ y.lo t := by rw [← lo_succ]; exact y.lo_mono h

/-- `512` divides the `2 ^ n_log ≥ 2 ^ 9` steps. -/
theorem dvd512 (h9 : 9 ≤ y.sh.nLog) : 512 ∣ y.n := (Nat.pow_dvd_pow 2 h9 : 2 ^ 9 ∣ 2 ^ y.sh.nLog)

/-- The chunks are `512` steps. -/
theorem w_eq (h9 : 9 ≤ y.sh.nLog) (hn : 0 < y.n) : y.w = 512 := Nat.min_eq_left (Nat.le_of_dvd hn (y.dvd512 h9))

/-- The task count, `n / 512`. -/
theorem tasks_eq (h9 : 9 ≤ y.sh.nLog) (hn : 0 < y.n) : y.tasks = y.n / 512 := by
  obtain ⟨q, hq⟩ := y.dvd512 h9
  simp only [tasks, w]
  rw [hq] at hn ⊢
  rw [Nat.min_eq_left (by omega)]
  omega

/-- The tasks' elements are all of them. -/
theorem lo_tasks (h9 : 9 ≤ y.sh.nLog) (hn : 0 < y.n) : y.lo y.tasks = y.N := by
  obtain ⟨q, hq⟩ := y.dvd512 h9
  rw [y.tasks_eq h9 hn, lo, N, hq, Nat.mul_div_cancel_left _ (by decide)]
  ring

/-- **Each element is in a task's range.** -/
theorem covered (h9 : 9 ≤ y.sh.nLog) (hn : 0 < y.n) {x : Nat} (hx : x < y.N) :
    ∃ t < y.tasks, y.lo t ≤ x ∧ x < y.hi t := by
  have hK : 0 < y.K := Nat.pos_of_ne_zero fun h ↦ by rw [N, h, Nat.zero_mul] at hx; omega
  refine ⟨x / (512 * y.K), ?_, Nat.mul_div_le _ _, ?_⟩
  · rw [← y.lo_tasks h9 hn, lo] at hx
    exact Nat.div_lt_of_lt_mul hx
  · have := Nat.lt_mul_div_succ x (show 0 < 512 * y.K by omega)
    rw [← lo_succ]
    exact this

/-- A byte `o < 24` of element `x`. -/
theorem elReg_of_lt {x o : Nat} (ho : o < 24) : y.elReg x (y.elA x + BitVec.ofNat 64 o) := inRange_of_lt _ ho

/-- An element's byte is a byte of the buffer. -/
theorem elReg_buf {x : Nat} (hx : x < y.N) {p : BitVec 64} (hp : y.elReg x p) : InRange y.buf (24 * y.N) p := by
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
  rw [elA, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact inRange_of_lt _ (by omega)

/-- A byte of the buffer is an element's. -/
theorem buf_el {p : BitVec 64} (hp : InRange y.buf (24 * y.N) p) :
    ∃ x < y.N, ∃ o < 24, p = y.elA x + BitVec.ofNat 64 o := by
  obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
  refine ⟨j / 24, by omega, j % 24, by omega, ?_⟩
  rw [elA, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod]

/-- A byte a claim writes is a byte of the buffer. -/
theorem regionsW_buf {c : Claim} {p : BitVec 64} (h : regionsW y.reg y.tasks c p) : InRange y.buf (24 * y.N) p := by
  obtain ⟨_, -, -, -, e, -, -, hen, hr⟩ := h
  exact y.elReg_buf hen hr

/-- An element after some groups reads only its bytes. -/
theorem partE_congr {d d' : DataMem} {x G : Nat} (h : ∀ p, y.elReg x p → d.get? p = d'.get? p) :
    y.partE d x G = y.partE d' x G := by
  unfold partE
  rw [eOf_congr fun i hi ↦ h _ (y.elReg_of_lt hi)]

/-- An address of the buffer, `buf + o`, `o` below its size. -/
theorem buf_inj {M a b : Nat} (hnw : NoWrap y.buf M) (ha : a < M) (hb : b < M)
    (h : y.buf + BitVec.ofNat 64 a = y.buf + BitVec.ofNat 64 b) : a = b := by
  rw [BitVec.add_comm y.buf, BitVec.add_comm y.buf] at h
  have h' := congrArg (· - y.buf) h
  simp only [BitVec.add_sub_cancel] at h'
  have := congrArg BitVec.toNat h'
  unfold NoWrap at hnw
  rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  exact this

/-- **The elements are tasks on disjoint regions**, for a buffer that does not wrap around and holds no byte of the word at `cell`. -/
theorem el_taskRegions {cell : BitVec 64} (hnw : NoWrap y.buf (24 * y.N))
    (hcell : ∀ i < 8, ¬ InRange y.buf (24 * y.N) (cell + BitVec.ofNat 64 i)) : TaskRegions y.elEff y.elReg y.N cell where
  writes x _ d p hp := by
    rw [elEff, get?_writeBytes _ _ _ _ _ (by decide), ite_eq_right (show ¬ (p - y.elA x).toNat < 24 from hp)]
  reads x _ d d' hdd p hp := by
    have hp' : (p - y.elA x).toNat < 24 := hp
    rw [elEff, elEff, get?_writeBytes _ _ _ _ _ (by decide), get?_writeBytes _ _ _ _ _ (by decide), ite_eq_left hp',
      ite_eq_left hp', newE, newE, y.partE_congr hdd]
  disjoint x x' hx hx' hne p hp hp' := by
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hp
    obtain ⟨j', hj', he⟩ := eq_add_of_inRange hp'
    rw [elA, elA, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add] at he
    have := y.buf_inj hnw (a := 24 * x + j) (b := 24 * x' + j') (by omega) (by omega) he
    omega
  cell x hx i hi hp := hcell i hi (y.elReg_buf hx hp)

/-- The tasks' ranges are disjoint. -/
theorem ranges : RangesDisjoint y.lo y.hi := by
  intro t t' htt j h1 h2 ⟨h1', h2'⟩
  rcases Nat.lt_or_gt_of_ne htt with h | h
  · have := y.hi_le h; omega
  · have := y.hi_le h; omega

/-- **The chunks are tasks on disjoint regions.** -/
theorem taskRegions {cell : BitVec 64} (hnw : NoWrap y.buf (24 * y.N))
    (hcell : ∀ i < 8, ¬ InRange y.buf (24 * y.N) (cell + BitVec.ofNat 64 i)) (T : Nat) : TaskRegions y.task y.reg T cell :=
  (y.el_taskRegions hnw hcell).ranges y.ranges T

/-- **Element `x` after all the tasks**: as its own task leaves it. -/
theorem tasksRun_el {cell : BitVec 64} (hT : TaskRegions y.elEff y.elReg y.N cell) (h9 : 9 ≤ y.sh.nLog) (hn : 0 < y.n)
    (d : DataMem) {x o : Nat} (hx : x < y.N) (ho : o < 24) :
    (tasksRun y.task y.tasks d).get? (y.elA x + BitVec.ofNat 64 o) = some ((y.newE d x).toBytes.getD o 0) := by
  obtain ⟨t, ht, hlo, hhi⟩ := y.covered h9 hn hx
  have hsub : (y.elA x + BitVec.ofNat 64 o - y.elA x).toNat = o := by
    rw [BitVec.add_comm (y.elA x), BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  rw [task, (hT.rangeTasks_get? y.ranges y.tasks d _).1 t ht x hlo hhi hx (y.elReg_of_lt ho), elEff,
    get?_writeBytes _ _ _ _ _ (by decide), hsub, ite_eq_left ho]

/-! ## The model's sums -/

/-- An element with no group. -/
theorem partE_zero (d : DataMem) (x : Nat) : y.partE d x 0 = eOf d (y.elA x) := by simp [partE]

/-- One more group: its fold added if its table is the element's. -/
theorem partE_succ (d : DataMem) (x : Nat) {G : Nat} (hG : G < y.gs.length) :
    y.partE d x (G + 1) = y.partE d x G + if y.gs[G].1 = x % y.K then y.groupAt y.gs[G] (x / y.K) else 0 := by
  rw [partE, partE, List.take_add_one, List.getElem?_eq_getElem hG, Option.toList_some, List.filter_append, List.foldl_append]
  by_cases h : y.gs[G].1 = x % y.K <;> simp [h]

theorem foldl_add_eq {α : Type} (f : α → E) : ∀ (l : List α) (a : E), l.foldl (fun a g ↦ a + f g) a = a + (l.map f).sum
  | [], a => by simp
  | g :: l, a => by rw [List.foldl_cons, foldl_add_eq f l, List.map_cons, List.sum_cons, add_assoc]

/-- **An element of zeros after its task** is the model's sum. -/
theorem newE_zero (hg : y.gs = ProverAsm.Model.KeccakGkr.stepGroups y.wts) (h9 : 9 ≤ y.sh.nLog) {d : DataMem} {x : Nat}
    (hz : ∀ i < 24, d.get? (y.elA x + BitVec.ofNat 64 i) = some 0) (hx : x < y.N) : y.newE d x = y.sums.getD x 0 := by
  have hK : 0 < y.K := Nat.pos_of_ne_zero fun h ↦ by rw [N, h, Nat.zero_mul] at hx; omega
  have hs := ProverAsm.Model.KeccakGkr.stepSums_getD_groups y.sh h9 y.committed y.wts (x := x / y.K) (k := x % y.K)
    (Nat.div_lt_of_lt_mul hx) (Nat.mod_lt _ hK)
  rw [Nat.div_add_mod] at hs
  rw [newE, partE, List.take_of_length_le (le_refl _), eOf_zero hz, foldl_add_eq, zero_add,
    ProverAsm.Model.KeccakGkr.sum_map_filter, sums, hs, ← hg]
  refine congrArg List.sum (List.map_congr_left fun a _ ↦ ?_)
  simp only [decide_eq_true_eq]
  rfl

/-- **All the tasks on a buffer of zeros leave the model's sums**, in any memory `d'` with the buffer's bytes as they leave them. -/
theorem sums_at {cell : BitVec 64} (hT : TaskRegions y.elEff y.elReg y.N cell)
    (hg : y.gs = ProverAsm.Model.KeccakGkr.stepGroups y.wts) (h9 : 9 ≤ y.sh.nLog) (hn : 0 < y.n) {d d' : DataMem}
    (hz : ∀ p, InRange y.buf (24 * y.N) p → d.get? p = some 0)
    (h : ∀ p, InRange y.buf (24 * y.N) p → d'.get? p = (tasksRun y.task y.tasks d).get? p) :
    y.sums.size = y.N ∧ ∀ x < y.N, F192At (fun _ ↦ True) d' (y.elA x) (y.sums.getD x 0) := by
  refine ⟨by rw [sums, ProverAsm.Model.KeccakGkr.size_stepSums, N, Nat.mul_comm], fun x hx ↦ f192At_of_getD fun j hj ↦ ?_⟩
  rw [h _ (y.elReg_buf hx (y.elReg_of_lt hj)), y.tasksRun_el hT h9 hn d hx hj,
    y.newE_zero hg h9 (fun i hi ↦ hz _ (y.elReg_buf hx (y.elReg_of_lt hi))) hx]

/-! ## The buffer as the loops leave it -/

/-- **At the claim's first task**, the buffer is as at the start. -/
theorem bufAt_start {d0 : DataMem} (hm : Mapped d0 y.buf (24 * y.N)) (s : Nat) : y.BufAt d0 s s 0 0 d0 := by
  intro x hx
  have hd : y.doneG s s 0 0 x = 0 := by unfold doneG; simp only [Nat.mul_zero]; (repeat' split) <;> omega
  rw [hd, partE_zero]
  refine bytesAt_eOf fun i hi ↦ ?_
  rw [elA, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact hm _ (by omega)

/-- **Block `b`'s XORs**: from block `b` of task `t`'s group `g`, memory whose elements of the block and of the group's table have had the
group's fold at their step added, and whose other elements are as they were, is at block `b + 1`. -/
theorem bufAt_block {d0 d d' : DataMem} {s t g b : Nat} (hst : s ≤ t) (hg : g < y.gs.length) (hb : b < 8) (h : y.BufAt d0 s t g b d)
    (hblk : ∀ x < y.N, y.lo t + 64 * y.K * b ≤ x → x < y.lo t + 64 * y.K * (b + 1) → x % y.K = y.gs[g].1 →
      ∀ e : E, BytesAt d (y.elA x) e.toBytes → BytesAt d' (y.elA x) (e + y.groupAt y.gs[g] (x / y.K)).toBytes)
    (hout : ∀ x < y.N, ¬ (y.lo t + 64 * y.K * b ≤ x ∧ x < y.lo t + 64 * y.K * (b + 1) ∧ x % y.K = y.gs[g].1) → ∀ i < 24,
      d'.get? (y.elA x + BitVec.ofNat 64 i) = d.get? (y.elA x + BitVec.ofNat 64 i)) : y.BufAt d0 s t g (b + 1) d' := by
  intro x hx
  have hold := h x hx
  have hm := y.lo_mono hst
  have h8 : 64 * y.K * (b + 1) ≤ 512 * y.K := by
    calc 64 * y.K * (b + 1) ≤ 64 * y.K * 8 := Nat.mul_le_mul_left _ hb
      _ = 512 * y.K := by ring
  have hs : 64 * y.K * (b + 1) = 64 * y.K * b + 64 * y.K := Nat.mul_succ _ _
  by_cases hin : y.lo t + 64 * y.K * b ≤ x ∧ x < y.lo t + 64 * y.K * (b + 1)
  · have hd : y.doneG s t g b x = g := by unfold doneG hi; (repeat' split) <;> omega
    have hd' : y.doneG s t g (b + 1) x = g + 1 := by unfold doneG hi; (repeat' split) <;> omega
    rw [hd] at hold
    rw [hd', y.partE_succ _ _ hg]
    by_cases hk : x % y.K = y.gs[g].1
    · rw [ite_eq_left hk.symm]
      exact hblk x hx hin.1 hin.2 hk _ hold
    · rw [ite_eq_right (Ne.symm hk), add_zero]
      intro i hi
      rw [hout x hx (fun h' ↦ hk h'.2.2) i (by rwa [toBytes_length] at hi)]
      exact hold i hi
  · have hd : y.doneG s t g (b + 1) x = y.doneG s t g b x := by unfold doneG hi; (repeat' split) <;> omega
    rw [hd]
    intro i hi
    rw [hout x hx (fun h' ↦ hin ⟨h'.1, h'.2.1⟩) i (by rwa [toBytes_length] at hi)]
    exact hold i hi

/-- **Past the chunk's last block**, the next group. -/
theorem bufAt_nextGroup {d0 d : DataMem} {s t g : Nat} (h : y.BufAt d0 s t g 8 d) : y.BufAt d0 s t (g + 1) 0 d := by
  intro x hx
  have hd : y.doneG s t (g + 1) 0 x = y.doneG s t g 8 x := by
    unfold doneG hi; simp only [Nat.mul_zero]
    have : 64 * y.K * 8 = 512 * y.K := by ring
    (repeat' split) <;> omega
  rw [hd]
  exact h x hx

/-- **Past the last group**, the next task. -/
theorem bufAt_nextTask {d0 d : DataMem} {s t : Nat} (hst : s ≤ t) (h : y.BufAt d0 s t y.gs.length 0 d) : y.BufAt d0 s (t + 1) 0 0 d := by
  intro x hx
  have hm := y.lo_mono hst
  have hd : y.doneG s (t + 1) 0 0 x = y.doneG s t y.gs.length 0 x := by
    unfold doneG; rw [lo_succ]; unfold hi; simp only [Nat.mul_zero]; (repeat' split) <;> omega
  rw [hd]
  exact h x hx

/-- **Past the claim's last task**, the buffer is the claim's effect on it. -/
theorem bufAt_end {cell : BitVec 64} (hT : TaskRegions y.elEff y.elReg y.N cell) (h9 : 9 ≤ y.sh.nLog) (hn : 0 < y.n) {d0 d : DataMem}
    (hm : Mapped d0 y.buf (24 * y.N)) {c : Claim} (h : y.BufAt d0 c.start c.stop 0 0 d) {p : BitVec 64}
    (hp : InRange y.buf (24 * y.N) p) : d.get? p = (y.eff c d0).get? p := by
  have hTT : TaskRegions y.task y.reg y.tasks cell := hT.ranges y.ranges y.tasks
  obtain ⟨x, hx, i, hi, rfl⟩ := y.buf_el hp
  have hpx := y.elReg_of_lt (x := x) hi
  have hb := h x hx i (by rw [toBytes_length]; exact hi)
  obtain ⟨t, ht, hlo, hhi⟩ := y.covered h9 hn hx
  rw [hb]
  by_cases hin : c.start ≤ t ∧ t < c.stop
  · have hd : y.doneG c.start c.stop 0 0 x = y.gs.length := by
      have h1 := y.lo_mono hin.1; have h2 := y.hi_le hin.2
      unfold doneG; rw [ite_eq_left (by omega)]
    have hr : regionAt y.reg y.tasks t (y.elA x + BitVec.ofNat 64 i) := ⟨ht, x, hlo, hhi, hx, hpx⟩
    rw [hd, eff, regionsEff, loopEff, hTT.foldl_get?_of_mem c.start (c.stop - c.start) d0 hr, ite_eq_left ⟨hin.1, by omega⟩, taskAt,
      ite_eq_left ht, task, rangeTask, hT.foldl_get?_of_mem (y.lo t) _ d0 (t := x) ⟨hx, hpx⟩, ite_eq_left ⟨hlo, by omega⟩, taskAt,
      ite_eq_left hx, elEff, get?_writeBytes _ _ _ _ _ (by decide), BitVec.add_comm (y.elA x), BitVec.add_sub_cancel,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ite_eq_left hi, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [toBytes_length]; exact hi), Option.getD_some, newE]
  · have hd : y.doneG c.start c.stop 0 0 x = 0 := by
      have h1 : t < c.start → x < y.lo c.start := fun h ↦ lt_of_lt_of_le hhi (y.hi_le h)
      have h2 : c.stop ≤ t → y.lo c.stop ≤ x := fun h ↦ le_trans (y.lo_mono h) hlo
      have h3 : t = c.stop → True := fun _ ↦ trivial
      unfold doneG; simp only [Nat.mul_zero]
      (repeat' split) <;> omega
    have he := bytesAt_eOf (d := d0) (a := y.elA x) fun i' hi' ↦ by
      rw [elA, BitVec.add_assoc, ← BitVec.ofNat_add]; exact hm _ (by omega)
    rw [hd, partE_zero, ← he i (by rw [toBytes_length]; exact hi), eff, regionsEff, loopEff]
    refine (hTT.foldl_writes c.start (c.stop - c.start) d0 _ fun ⟨t', h1, h2, ht', e, he1, he2, hen, hre⟩ ↦ hin ?_).symm
    have hex : e = x := Classical.byContradiction fun hne ↦ hT.disjoint e x hen hx hne _ hre hpx
    subst hex
    have htt : t = t' := Classical.byContradiction fun hne ↦ y.ranges t t' hne e hlo hhi ⟨he1, he2⟩
    omega

end Layout

end

#guard_axioms Layout.sums_at
#guard_axioms Layout.bufAt_end

end ProverX64V3Clmul.KeccakGkr.StepSums
