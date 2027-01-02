module

public import ProverX64V3Clmul.KeccakGkr.Layer.TablePass.Contract
public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Sat
import ProverAsm.Runtime.Word
import ProverAsm.Heavy

/-!
# The premises of `Layer::table`'s dispatch hold together (x86-64)

`table_sat`: for every runtime, one host with the code of the closure and of `Round::add`, and a memory, in which `TableIn` holds: two workers; two segments of one task each, of two rows,
the two groups of block 0 of the rounds 0 and 1 of a witness of one extent. The data words are zero: the witness, `RowMaps`' matrices, the padding rows, the weights, the field and its
tables, the constants; those of the image are as the pinned assembly has them. The host and the memory are made up. They show that the premises do not contradict each other, and give no
premise to any caller.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.TablePass.Sat

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.FieldE ProverAsm.Statement.Commit
open ProverAsm.Model.KeccakGkr.Power
open ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceHost ProverAsm.Witness.ImageWindows
open ProverX64V3Clmul.KeccakGkr.SlotSlices.Sat (put put_get wbs)
open ProverX64V3Clmul.KeccakGkr.SlotSlices (add_off)
open ProverX64V3Clmul.KeccakGkr.Layer.Pass
open ProverX64V3Clmul.KeccakGkr.ProverSumsClosure1 (code)
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd (srcLabels srcWords addFrame)
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Sat (fnR fieldR)

set_option maxRecDepth 100000

@[expose] public section

/-! ## The host -/

def symOf (c : List Directive) : Label := match c.head? with
  | some (.label l) => l
  | _ => ""

theorem okF : fnOk (symOf code) ".LProverSumsClosure1" 1000003 32768 code = true := by decide +kernel

def fnF : Fn := ⟨symOf code, ".LProverSumsClosure1", 1000003, 32768, _, okF⟩

def fns : List Fn := [fnF, fnR]

/-- The data labels: `WORKER_ID`'s `tls_index`, the constants of `Round::add`, the runtime's GOT slots. -/
def labels : List Label := workerIdTlsIndexLabel :: srcLabels ++ nibbleMask :: runtimeSyms.map gotLabel

theorem bytes_ok : bytes (joined fns) ≤ ProverAsm.Witness.PlaceHost.dataAt := Nat.le_trans (joined_bytes fns) (by decide +kernel)
theorem count_ok : labels.length ≤ 2 ^ 20 := by decide +kernel
theorem own_ok : (fns.flatMap (·.own)).Nodup := by decide +kernel
theorem apart_ok : ∀ l ∈ labels, ownOf l ∉ fns.flatMap (·.own) := by decide +kernel

@[instance_reducible] def host : Host := placeHost fns labels bytes_ok count_ok

/-! ## The job and its memory -/

def E1 : PassEnv where
  env := 0x2000000#64
  view := 0x2000100#64
  run := 0x2000200#64
  initS := 0x2000300#64
  scratch := 0x2001200#64
  groupI := 0x2000400#64
  fold := 0x2000500#64
  tasksP := 0x2000600#64
  liveP := 0x2000700#64
  groupF := 0x2000800#64
  write := 0x2000d00#64
  pads := 0x2400000#64
  nPads := 9600
  round := 0x2002000#64
  eqV := 0x2000b00#64
  eqs := 0x2000c00#64
  nEq := 2
  groupsP := 0x2000900#64
  dstP := 0x2000a00#64

def T1 : TableEnv := ⟨0x2000e00#64, 0x2500000#64, 0x2000f00#64, 0x2001000#64, 0x2001100#64, 0x2001300#64⟩
def R1 : RoundPtrs := ⟨0x2002000#64, 0x2100000#64, 0x2200000#64, 0x2010000#64, 0x2300000#64⟩
/-- The witness's extent: block 0 of two rounds. -/
def X1 : WitLayer.Ext := ⟨0x2600000#64, 25600, 0, 1, fun _ ↦ 0⟩
def W1 : TableModel := ⟨fun _ _ ↦ 0, ⟨[X1], 0x2001400#64, none, 1⟩, [0, 1]⟩
def P1 : PassModel := ⟨2, 2, 1, 2, 2, 1, fun _ ↦ 0, fun _ ↦ ⟨0, 0, 0⟩, fieldR, fun _ _ _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ _ _ _ ↦ 0⟩

/-- The objects that the job reads: address, length, the words at the start; the other bytes are zero. -/
def readsW : List (Nat × Nat × List Nat) :=
  [(0x2000000, 16, [0x2000100, 0x2000200]), (0x2000100, 24, [0x3000000, 1, 2]), (0x2000200, 24, [0x2000300, 0, 0x2000500]), (0x2000300, 16, [0x2001200, 0x2000400]),
    (0x2000400, 8, [2]), (0x2000500, 80, [0x2000600, 0x2000700, 0x2000800, 0x2000d00, 0x2400000, 9600, 0x2002000, 0x2000b00, 0x2000900, 0x2000a00]),
    (0x2000600, 8, [1]), (0x2000700, 8, [2]), (0x2000800, 8, [2]), (0x2000900, 8, [1]), (0x2000a00, 8, [0x3100000]), (0x2000b00, 24, [2, 0x2000c00, 2]), (0x2000c00, 48, []),
    (0x2000d00, 16, [0x2000e00, 0x2000f00]), (0x2000e00, 8, [0x2500000]), (0x2000f00, 32, [0, 0x2001000, 2, 0x2001100]), (0x2001000, 16, [0, 1]),
    (0x2001100, 88, [1, 0x2001400, 1, 2 ^ 64 - 1, 0, 0, 0, 0, 0, 0, 1]), (0x2001200, 8, [0x2001300]), (0x2001300, 1, [1]), (0x2001400, 40, [25600, 0x2600000, 25600, 0, 1]),
    (0x2002000, 80, [0, 0, 0, 0, 0x2100000, 14400, 0, 0x2200000, 4800, 0x2010000]), (0x2010000, 96, [0, 0x2300000, 24]),
    (0x2100000, 115200, []), (0x2200000, 38400, []), (0x2300000, 147456, []), (0x2400000, 76800, []), (0x2500000, 24576, []), (0x2600000, 204800, []), (0x1034000, 1, [15]), (0x1000000, 16, [])] ++
  (List.range 12).map fun i ↦ (0x1004000 + 0x4000 * i, 32, srcWords.getD i [])

/-- With the slots, both empty, and the table. -/
def objsW : List (Nat × Nat × List Nat) := (0x3000000, 1280, (2 ^ 64 - 1) :: List.replicate 79 0 ++ [2 ^ 64 - 1]) :: (0x3100000, 153600, []) :: readsW

def objs1 : List (Nat × Nat × (Nat → UInt8)) := objsW.map fun p ↦ (p.1, p.2.1, wbs p.2.2)

def mem1 : DataMem := put objs1

end

public section

theorem objs_apart : SlotSlices.Sat.Apart (objs1.map fun e ↦ (e.1, e.2.1)) := by
  rw [show objs1.map (fun e ↦ (e.1, e.2.1)) = objsW.map fun p ↦ (p.1, p.2.1) by unfold objs1; rw [List.map_map]; rfl]
  unfold SlotSlices.Sat.Apart
  decide +kernel

theorem get_1 {p : Nat × Nat × List Nat} (hp : p ∈ objsW) {i : Nat} (hi : i < p.2.1) : mem1.get? (BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) = some (wbs p.2.2 i) :=
  put_get _ objs_apart (p.1, p.2.1, wbs p.2.2) (List.mem_map_of_mem (f := fun p : Nat × Nat × List Nat ↦ (p.1, p.2.1, wbs p.2.2)) hp) i hi

theorem map_1 {a n : Nat} (h : (a, n) ∈ objsW.map fun p ↦ (p.1, p.2.1)) : Mapped mem1 (BitVec.ofNat 64 a) n := by
  obtain ⟨p, hp, e⟩ := List.mem_map.1 h
  cases e
  exact fun i hi ↦ by rw [get_1 hp hi]; rfl

/-- The object at `a` has `v` as its word `j`. -/
@[expose] def wordC (a j v : Nat) : Bool := decide (v < 2 ^ 64) && objsW.any fun p ↦ decide (p.1 = a) && decide (8 * j + 8 ≤ p.2.1) && decide (p.2.2.getD j 0 = v)

theorem word_1 {a : Nat} (j : Nat) {v : Nat} (h : wordC a j v = true) : WordAt mem1 (BitVec.ofNat 64 a + BitVec.ofNat 64 (8 * j)) 8 v := by
  simp only [wordC, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true] at h
  obtain ⟨hv, p, hp, ⟨rfl, hj⟩, rfl⟩ := h
  exact wordAt_of_digits (by norm_num; exact hv) fun i hi ↦ by
    rw [add_off, get_1 hp (i := 8 * j + i) (by omega)]
    unfold wbs
    rw [show (8 * j + i) / 8 = j by omega, show (8 * j + i) % 8 = i by omega]

theorem word_at0 {a v : Nat} (h : wordC a 0 v = true) : WordAt mem1 (BitVec.ofNat 64 a) 8 v := by
  have := word_1 0 h
  rwa [show BitVec.ofNat 64 a + BitVec.ofNat 64 (8 * 0) = BitVec.ofNat 64 a from BitVec.add_zero _] at this

/-- `n` zero words. -/
theorem zeros_1 {a n : Nat} (hp : (a, 8 * n, ([] : List Nat)) ∈ objsW) (ha : a + 8 * n < 2 ^ 64) : RoundAdd.WordsAt mem1 (BitVec.ofNat 64 a) n fun _ ↦ 0 :=
  ⟨by unfold NoWrap; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega, fun j hj ↦ word_1 j (by
    simp only [wordC, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true]
    exact ⟨by decide, _, hp, ⟨rfl, by show 8 * j + 8 ≤ 8 * n; omega⟩, by simp⟩)⟩

theorem usize_1 {a : Nat} (j : Nat) {v : Nat} (h : wordC a j v = true) : UsizeAt mem1 (BitVec.ofNat 64 a + BitVec.ofNat 64 (8 * j)) v :=
  ProverAsm.Bus.X64.usizeAt_of_wordAt (word_1 j h) (by simp only [wordC, Bool.and_eq_true, decide_eq_true_eq] at h; exact h.1)

/-- A zero element. -/
theorem elt_1 {a n j : Nat} (hp : (a, n, ([] : List Nat)) ∈ objsW) (hj : 24 * j + 24 ≤ n) : Field.Powers.F192At mem1 (BitVec.ofNat 64 a + BitVec.ofNat 64 (24 * j)) ⟨0, 0, 0⟩ := by
  have z : ∀ o, o + 8 ≤ 24 → KeccakF.WordAt mem1 (BitVec.ofNat 64 a + BitVec.ofNat 64 (24 * j) + BitVec.ofNat 64 o) 0 := fun o ho i hi ↦ by
    have hi' : i < 8 := hi
    rw [add_off, add_off]
    refine (get_1 hp (i := 24 * j + (o + i)) (by show _ < n; omega)).trans ?_
    rw [show wbs [] (24 * j + (o + i)) = 0 by simp [wbs]]
    interval_cases i <;> rfl
  have z0 := z 0 (by decide)
  rw [show ∀ y : BitVec 64, y + BitVec.ofNat 64 0 = y from BitVec.add_zero] at z0
  exact ⟨z0, z 8 (by decide), z 16 (by decide)⟩

section
attribute [local instance] host

theorem label_at {i : Nat} {l : Label} (h : l ∈ labels ∧ idxAddr labels l = i) : addrOf l = BitVec.ofNat 64 i := h.2 ▸ place_data bytes_ok count_ok own_ok apart_ok h.1

theorem idx_at : addrOf workerIdTlsIndexLabel = 0x1000000#64 := label_at (by decide +kernel)

theorem mask_at : addrOf nibbleMask = 0x1034000#64 := label_at (by decide +kernel)

theorem src_at : ∀ i < 12, addrOf (srcLabels.getD i "") = BitVec.ofNat 64 (0x1004000 + 0x4000 * i) := fun i hi ↦ by
  have h : ∀ i < 12, srcLabels.getD i "" ∈ labels ∧ idxAddr labels (srcLabels.getD i "") = 0x1004000 + 0x4000 * i := by decide +kernel
  exact label_at (h i hi)

theorem num {a : Nat} (h : a < 2 ^ 64) : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

/-- The GOT slots are below the job's data. -/
theorem got_low {q : BitVec 64} (h : HeapGot q) : q.toNat < 0x2000000 := by
  obtain ⟨l, hl, -, hq⟩ := h
  have hc : ∀ l ∈ runtimeSyms, gotLabel l ∈ labels ∧ idxAddr labels (gotLabel l) + 8 ≤ 0x2000000 := by decide +kernel
  obtain ⟨h1, h2⟩ := hc l hl
  have e : gotAddr l = BitVec.ofNat 64 (idxAddr labels (gotLabel l)) := label_at ⟨h1, rfl⟩
  rw [e, Sym.inRange_iff (by rw [num (by omega)]; omega), num (by omega)] at hq
  omega

/-- What `Round::add` reads of the `Round`. -/
theorem reads_1 {r : BitVec 64 × Nat} (h : r ∈ R1.reads) : ∃ p ∈ readsW, r = (BitVec.ofNat 64 p.1, p.2.1) := by
  rcases List.mem_append.1 h with h | h
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 h
    exact ⟨_, List.mem_append_right _ (List.mem_map.2 ⟨i, hi, rfl⟩), by rw [src_at i (List.mem_range.1 hi)]⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact ⟨(0x2002000, 80, _), List.mem_append_left _ (by simp; rfl), rfl⟩
    · exact ⟨(0x2100000, 115200, _), List.mem_append_left _ (by simp; rfl), rfl⟩
    · exact ⟨(0x2200000, 38400, _), List.mem_append_left _ (by simp; rfl), rfl⟩
    · exact ⟨(0x2010000, 96, _), List.mem_append_left _ (by simp; rfl), rfl⟩
    · exact ⟨(0x2300000, 147456, _), List.mem_append_left _ (by simp; rfl), rfl⟩

/-- A region that the job reads is one of the objects. -/
theorem rd_1 {q : BitVec 64} (h : PassRd E1 R1 (TableRd E1 T1 W1) q) : ∃ p ∈ readsW, InRange (BitVec.ofNat 64 p.1) p.2.1 q := by
  have l : ∀ {a n : Nat} {ws : List Nat}, InRange (BitVec.ofNat 64 a) n q → (a, n, ws) ∈ readsW → ∃ p ∈ readsW, InRange (BitVec.ofNat 64 p.1) p.2.1 q := fun h h' ↦ ⟨_, h', h⟩
  unfold PassRd TableRd at h
  rw [idx_at, mask_at] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | ⟨r, hr, h⟩ | h | h | h | h | h | h | h | h | h | h
  · exact l (a := 0x2000000) h (List.mem_append_left _ (by simp; rfl))
  · exact l (a := 0x2000100) h (List.mem_append_left _ (by simp; rfl))
  · exact l (a := 0x2000200) h (List.mem_append_left _ (by simp; rfl))
  · exact l (a := 0x2000300) h (List.mem_append_left _ (by simp; rfl))
  · exact l (a := 0x2000400) h (List.mem_append_left _ (by simp; rfl))
  · exact l (a := 0x2000500) h (List.mem_append_left _ (by simp; rfl))
  · exact l (a := 0x2000600) h (List.mem_append_left _ (by simp; rfl))
  · exact l (a := 0x2000700) h (List.mem_append_left _ (by simp; rfl))
  · exact l (a := 0x2000800) h (List.mem_append_left _ (by simp; rfl))
  · exact l (a := 0x2000b00) h (List.mem_append_left _ (by simp; rfl))
  · exact l (a := 0x2000900) h (List.mem_append_left _ (by simp; rfl))
  · exact l (a := 0x2000a00) h (List.mem_append_left _ (by simp; rfl))
  · exact l (a := 0x2400000) (n := 76800) h (List.mem_append_left _ (by simp; rfl))
  · exact l (a := 0x2000c00) (n := 48) h (List.mem_append_left _ (by simp; rfl))
  · obtain ⟨p, hp, rfl⟩ := reads_1 hr
    exact ⟨p, hp, h⟩
  · exact l (a := 0x1000000) h (List.mem_append_left _ (by simp; rfl))
  · exact l (a := 0x2000d00) h (List.mem_append_left _ (by simp; rfl))
  · exact l (a := 0x2001200) h (List.mem_append_left _ (by simp; rfl))
  · exact l (a := 0x2000e00) h (List.mem_append_left _ (by simp; rfl))
  · exact l (a := 0x2000f00) h (List.mem_append_left _ (by simp; rfl))
  · exact l (a := 0x2001300) h (List.mem_append_left _ (by simp; rfl))
  · exact l (a := 0x2500000) (n := 24576) h (List.mem_append_left _ (by simp; rfl))
  · exact l (a := 0x2001000) (n := 16) h (List.mem_append_left _ (by simp; rfl))
  · rcases h with h | h | ⟨e, he, h⟩
    · exact l (a := 0x2001100) h (List.mem_append_left _ (by simp; rfl))
    · exact l (a := 0x2001400) (n := 40) h (List.mem_append_left _ (by simp; rfl))
    · obtain rfl : e = X1 := List.mem_singleton.1 he
      exact l (a := 0x2600000) (n := 204800) h (List.mem_append_left _ (by simp; rfl))
  · exact l (a := 0x1034000) h (List.mem_append_left _ (by simp; rfl))

theorem readsB : ∀ p ∈ readsW, p.1 + p.2.1 ≤ 0x3000000 := by decide +kernel

theorem rd_low {q : BitVec 64} (h : PassRd E1 R1 (TableRd E1 T1 W1) q) : q.toNat < 0x3000000 := by
  obtain ⟨p, hp, h⟩ := rd_1 h
  have := readsB p hp
  rw [Sym.inRange_iff (by rw [num (by omega)]; omega), num (by omega)] at h
  omega

theorem round_1 : RoundAt mem1 R1 (W1.pass P1) := by
  refine ⟨usize_1 (a := 0x2002000) 4 (by decide +kernel), usize_1 (a := 0x2002000) 5 (by decide +kernel), usize_1 (a := 0x2002000) 7 (by decide +kernel),
    usize_1 (a := 0x2002000) 8 (by decide +kernel), usize_1 (a := 0x2002000) 9 (by decide +kernel), zeros_1 (a := 0x2100000) (n := 14400) (by simp [objsW, readsW]) (by decide),
    zeros_1 (a := 0x2200000) (n := 4800) (by simp [objsW, readsW]) (by decide), ⟨usize_1 (a := 0x2010000) 1 (by decide +kernel), usize_1 (a := 0x2010000) 2 (by decide +kernel),
      ⟨by unfold NoWrap; decide, fun j hj ↦ ?_⟩, word_1 (a := 0x2010000) 11 (by decide +kernel), zeros_1 (a := 0x2300000) (n := 18432) (by simp [objsW, readsW]) (by decide),
      fun _ _ ↦ Nat.two_pow_pos 64, Nat.two_pow_pos 64⟩, fun i hi ↦ ⟨by rw [src_at i hi, num (by omega)]; omega, ?_⟩⟩
  · have h : ∀ j < 3, wordC 0x2010000 (6 + j) 0 = true := by decide +kernel
    have := word_1 _ (h j hj)
    rwa [show 8 * (6 + j) = 48 + 8 * j by omega, ← add_off] at this
  · rw [src_at i hi]
    have h : ∀ i < 12, ∀ j < 4, wordC (0x1004000 + 0x4000 * i) j ((srcWords.getD i []).getD j 0) = true := by decide +kernel
    exact ⟨by unfold NoWrap; rw [num (by omega)]; omega, fun j hj ↦ word_1 j (h i hi j hj)⟩

theorem kword_1 {a : Nat} (j : Nat) {v : Nat} (h : wordC a j v = true) : KeccakF.WordAt mem1 (BitVec.ofNat 64 a + BitVec.ofNat 64 (8 * j)) (BitVec.ofNat 64 v) :=
  fun i hi ↦ by
  have hi' : i < 8 := by simpa using hi
  rw [WordAt.byte (word_1 j h) hi']
  have hv : v < 2 ^ 64 := by
    simp only [wordC, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1
  simp only [Sym.byteOf, List.getElem_map, List.getElem_range, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, Nat.pow_mul]

theorem wit_1 : WitLayer.WitAt T1.wit W1.V mem1 := by
  refine ⟨map_1 (a := 0x2001100) (by decide +kernel), by unfold NoWrap; decide, kword_1 (a := 0x2001100) 1 (by decide +kernel), kword_1 (a := 0x2001100) 2 (by decide +kernel),
    kword_1 (a := 0x2001100) 10 (by decide +kernel), by decide, by decide, by unfold NoWrap; decide, map_1 (a := 0x2001400) (n := 40) (by decide +kernel), fun i hi ↦ ?_,
    kword_1 (a := 0x2001100) 3 (by decide +kernel)⟩
  obtain rfl : i = 0 := by have : i < 1 := hi; omega
  show WitLayer.ExtHdr mem1 (0x2001400#64 + BitVec.ofNat 64 (40 * 0)) X1 ∧ WitLayer.ExtOk mem1 X1
  rw [show 0x2001400#64 + BitVec.ofNat 64 (40 * 0) = 0x2001400#64 from rfl]
  exact ⟨⟨kword_1 (a := 0x2001400) 1 (by decide +kernel), kword_1 (a := 0x2001400) 2 (by decide +kernel), kword_1 (a := 0x2001400) 3 (by decide +kernel),
    kword_1 (a := 0x2001400) 4 (by decide +kernel)⟩, by decide, by decide, by unfold NoWrap; decide, (zeros_1 (a := 0x2600000) (n := 25600) (by simp [objsW, readsW]) (by decide)).2⟩

/-- A byte of `RowMaps`. -/
theorem maps_1 {i : Nat} (hi : i < 24576) : WordAt mem1 (T1.rowMaps + BitVec.ofNat 64 i) 1 0 :=
  wordAt_of_digits (by decide) fun j hj ↦ by
    obtain rfl : j = 0 := by omega
    rw [add_off]
    refine (get_1 (p := (0x2500000, 24576, [])) (by simp [objsW, readsW]) (i := i + 0) hi).trans ?_
    simp [wbs]

theorem write_1 : TableInv E1 T1 W1 mem1 := by
  have n0 : ∀ i < 32, nibbleTable 0 i = 0 := by decide +kernel
  have r : ∀ s < 2, wordC 0x2001000 s ([0, 1].getD s 0) = true := by decide +kernel
  have byte : ∀ {a v : Nat} {ws : List Nat}, (a, 1, ws) ∈ objsW → wbs ws 0 = UInt8.ofNat v → BytesAt mem1 (BitVec.ofNat 64 a) [UInt8.ofNat v] := fun h e i hi ↦ by
    obtain rfl : i = 0 := by have : i < 1 := hi; omega
    rw [get_1 h (i := 0) Nat.one_pos, e]; rfl
  refine ⟨word_at0 (a := 0x2000d00) (by decide +kernel), word_1 (a := 0x2000d00) 1 (by decide +kernel), word_at0 (a := 0x2001200) (by decide +kernel),
    byte (a := 0x2001300) (v := 1) (ws := [1]) (by simp [objsW, readsW]) (by decide), word_at0 (a := 0x2000e00) (by decide +kernel), word_1 (a := 0x2000f00) 1 (by decide +kernel),
    word_1 (a := 0x2000f00) 2 (by decide +kernel), word_1 (a := 0x2000f00) 3 (by decide +kernel), fun s hs ↦ word_1 s (r s hs), fun t ht o ho i hi ↦ ?_, wit_1,
    by rw [mask_at]; exact byte (a := 0x1034000) (v := 15) (ws := [15]) (by simp [objsW, readsW]) (by decide), by unfold NoWrap; decide, by unfold NoWrap; decide,
    by unfold NoWrap; decide, by unfold NoWrap; decide, by unfold NoWrap; decide, by unfold NoWrap; decide, by unfold NoWrap; decide, by rw [mask_at]; unfold NoWrap; decide, fun q hq ↦ ?_⟩
  · rw [show nibbleTable (W1.mats t o) i = 0 from n0 i hi]
    exact maps_1 (by omega)
  · obtain ⟨p, hp, h⟩ := rd_1 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hq))))))))))))))))
    obtain ⟨i, hi, rfl⟩ := Cfg.addr_of_range ((Sym.inRange_iff (by rw [num (by have := readsB p hp; omega)]; have := readsB p hp; omega)).1 h).1
      ((Sym.inRange_iff (by rw [num (by have := readsB p hp; omega)]; have := readsB p hp; omega)).1 h).2
    rw [get_1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)) hi]; rfl

theorem pass_1 : PassIn E1 (tableLay 0x3000000#64 0x3100000#64) (W1.pass P1) R1 (TableInv E1 T1 W1) (TableRd E1 T1 W1) mem1 where
  env := ⟨word_at0 (a := 0x2000000) (by decide +kernel), word_1 (a := 0x2000000) 1 (by decide +kernel)⟩
  view := ⟨word_at0 (a := 0x2000100) (by decide +kernel), word_1 (a := 0x2000100) 1 (by decide +kernel), word_1 (a := 0x2000100) 2 (by decide +kernel)⟩
  run := ⟨word_at0 (a := 0x2000200) (by decide +kernel), word_1 (a := 0x2000200) 2 (by decide +kernel)⟩
  initS := ⟨word_at0 (a := 0x2000300) (by decide +kernel), word_1 (a := 0x2000300) 1 (by decide +kernel)⟩
  fold j hj := by
    have w : ∀ j < 10, wordC 0x2000500 j ([0x2000600, 0x2000700, 0x2000800, 0x2000d00, 0x2400000, 9600, 0x2002000, 0x2000b00, 0x2000900, 0x2000a00].getD j 0) = true := by decide +kernel
    exact word_1 j (w j hj)
  counts := ⟨word_at0 (a := 0x2000600) (by decide +kernel), word_at0 (a := 0x2000700) (by decide +kernel), word_at0 (a := 0x2000400) (by decide +kernel),
    word_at0 (a := 0x2000800) (by decide +kernel), word_at0 (a := 0x2000900) (by decide +kernel), word_at0 (a := 0x2000a00) (by decide +kernel)⟩
  eqV := ⟨word_1 (a := 0x2000b00) 1 (by decide +kernel), word_1 (a := 0x2000b00) 2 (by decide +kernel)⟩
  pads := (zeros_1 (a := 0x2400000) (n := 9600) (by simp [objsW, readsW]) (by decide)).2
  eqs j hj := elt_1 (a := 0x2000c00) (n := 48) (by simp [objsW, readsW]) (by have : j < 2 := hj; omega)
  round := round_1
  write := write_1
  tls := by rw [idx_at]; exact ⟨map_1 (a := 0x1000000) (by decide +kernel), word_1 (a := 0x1000000) 1 (by decide +kernel)⟩
  group := by decide
  tasks := by decide
  lens := by decide
  fit := by decide
  noWrap := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun r hr ↦ ?_, by rw [idx_at]; unfold NoWrap; decide, ?_, ?_⟩
    case refine_15 =>
      obtain ⟨p, hp, rfl⟩ := reads_1 hr
      have := readsB p hp
      unfold NoWrap
      rw [num (by omega)]
      omega
    all_goals unfold NoWrap; decide
  mapped q hq := by
    obtain ⟨p, hp, h⟩ := rd_1 hq
    have b := readsB p hp
    rw [Sym.inRange_iff (by rw [num (by omega)]; omega)] at h
    obtain ⟨i, hi, rfl⟩ := Cfg.addr_of_range h.1 h.2
    rw [get_1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)) hi]; rfl
  slotsMapped := map_1 (a := 0x3000000) (by decide +kernel)
  dstMapped := map_1 (a := 0x3100000) (n := 153600) (by decide +kernel)
  dstAl := by decide
  slotsApart q hq := by
    have h : 0x3000000 ≤ q.toNat ∧ q.toNat < 0x3000000 + 1280 := (Sym.inRange_iff (x := 0x3000000#64) (n := 1280) (by decide)).1 hq
    refine ⟨fun h' ↦ by have := rd_low h'; omega, fun h' ↦ ?_⟩
    have h' : 0x3100000 ≤ q.toNat ∧ _ := (Sym.inRange_iff (x := 0x3100000#64) (n := 153600) (by decide)).1 h'
    omega
  dstApart q hq h' := by
    have h : 0x3100000 ≤ q.toNat ∧ _ := (Sym.inRange_iff (x := 0x3100000#64) (n := 153600) (by decide)).1 hq
    have := rd_low h'
    omega
  gotApart q hq h' := by
    have := got_low h'
    rcases hq with hq | hq
    · have h : 0x3000000 ≤ q.toNat ∧ _ := (Sym.inRange_iff (x := 0x3000000#64) (n := 1280) (by decide)).1 hq
      omega
    · have h : 0x3100000 ≤ q.toNat ∧ _ := (Sym.inRange_iff (x := 0x3100000#64) (n := 153600) (by decide)).1 hq
      omega
  empty w hw := by
    have h : ∀ w < 2, wordC 0x3000000 (80 * w) emptyWord = true := by decide +kernel
    have := word_1 _ (h w hw)
    rw [show 8 * (80 * w) = 640 * w by omega] at this
    exact this.2

theorem in_1 {rt : Runtime} {S S' : Nat} (hS : tableFrame + addFrame + S' ≤ S) (hb : rt.budget ≤ S') :
    TableIn rt S S' E1 T1 0x3000000#64 0x3100000#64 W1 P1 R1 mem1 := by
  refine ⟨pass_1, hS, hb, by decide, by decide, fun s hs g hg ↦ ?_⟩
  obtain rfl : g = 0 := by have : 2 * g < 2 := hg; omega
  have hs : s < 2 := hs
  refine ⟨X1, WitLayer.offOf X1 s 0, by rw [show W1.rounds.getD s 0 = s by interval_cases s <;> rfl]; exact ⟨rfl, rfl⟩, ?_⟩
  interval_cases s <;> decide

end

/-- **The premises hold together**, for every runtime: one host with the code of the closure and of `Round::add`, and a memory with the job of two workers and two tasks. -/
theorem table_sat (rt : Runtime) {S S' : Nat} (hS : tableFrame + addFrame + S' ≤ S) (hb : rt.budget ≤ S') :
    ∃ (h : Host) (k kA : Nat) (E : PassEnv) (T : TableEnv) (slots dst : BitVec 64) (W : TableModel) (P : PassModel) (R : RoundPtrs) (e : DataMem),
      @Placed h code k ∧ @Placed h KeccakGkr.RoundAdd.code kA ∧ @TableIn (@instLabelsOfHost h) rt S S' E T slots dst W P R e ∧ P.T = 2 ∧ P.nTasks = 2 := by
  obtain ⟨k, hk⟩ := place_placed bytes_ok count_ok own_ok apart_ok (f := fnF) (by simp [fns])
  obtain ⟨kA, hkA⟩ := place_placed bytes_ok count_ok own_ok apart_ok (f := fnR) (by simp [fns])
  exact ⟨host, k, kA, E1, T1, _, _, W1, P1, R1, mem1, hk, hkA, in_1 hS hb, rfl, rfl⟩

#guard_axioms table_sat

end

end ProverX64V3Clmul.KeccakGkr.Layer.TablePass.Sat
