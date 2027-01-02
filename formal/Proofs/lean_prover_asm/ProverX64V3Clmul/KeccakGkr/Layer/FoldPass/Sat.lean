module

public import ProverX64V3Clmul.KeccakGkr.Layer.FoldPass.Contract
public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Sat
import ProverAsm.Heavy

/-!
# The premises of `Round::fold`'s dispatch hold together (x86-64)

`fold_sat`: for every runtime, one host with the code of the closure and of `Round::add`, and a memory, in which `FoldIn` holds: two workers; two segments of two rows each, folded from
two segments of four rows, the last of each a padding row. The data words are zero: the rows, the weights, the field and its tables, the constants; those of the image are as
the pinned assembly has them. The host and the memory are made up. They show that the premises do not contradict each other, and give no premise to any caller.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.FoldPass.Sat

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.FieldE ProverAsm.Statement.Commit
open ProverAsm.Model.KeccakGkr.Power
open ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceHost ProverAsm.Witness.ImageWindows
open ProverX64V3Clmul.KeccakGkr.SlotSlices.Sat (put put_get wbs)
open ProverX64V3Clmul.KeccakGkr.SlotSlices (add_off)
open ProverX64V3Clmul.KeccakGkr.Layer.Pass
open ProverX64V3Clmul.KeccakGkr.ProverSumsClosure12 (code)
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd (srcLabels srcWords addFrame)
open ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Sat (fnR fieldR)

set_option maxRecDepth 100000

@[expose] public section

/-! ## The host -/

def symOf (c : List Directive) : Label := match c.head? with
  | some (.label l) => l
  | _ => ""

theorem okF : fnOk (symOf code) ".LProverSumsClosure12" 1000003 32768 code = true := by decide +kernel

def fnF : Fn := ⟨symOf code, ".LProverSumsClosure12", 1000003, 32768, _, okF⟩

def fns : List Fn := [fnF, fnR]

/-- The data labels: `WORKER_ID`'s `tls_index`, the constants of `Round::add`, the runtime's GOT slots. -/
def labels : List Label := workerIdTlsIndexLabel :: srcLabels ++ runtimeSyms.map gotLabel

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
  scratch := 1#64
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

def T1 : FoldEnv := ⟨0x2000e00#64, 0x2000f00#64, 0x2001000#64, 0x2001100#64, 0x2500000#64⟩
def R1 : RoundPtrs := ⟨0x2002000#64, 0x2100000#64, 0x2200000#64, 0x2010000#64, 0x2300000#64⟩
def W1 : FoldModel := ⟨fun _ ↦ 0, 28800, 2, 4, 3, 2, fun _ _ ↦ 0⟩
def P1 : PassModel := ⟨2, 2, 1, 2, 2, 1, fun _ ↦ 0, fun _ ↦ ⟨0, 0, 0⟩, fieldR, fun _ _ _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0, fun _ _ _ _ ↦ 0⟩

/-- The objects that the job reads: address, length, the words at the start; the other bytes are zero. -/
def readsW : List (Nat × Nat × List Nat) :=
  [(0x2000000, 16, [0x2000100, 0x2000200]), (0x2000100, 24, [0x3000000, 1, 2]), (0x2000200, 24, [0x2000300, 0, 0x2000500]), (0x2000300, 16, [1, 0x2000400]),
    (0x2000400, 8, [2]), (0x2000500, 80, [0x2000600, 0x2000700, 0x2000800, 0x2000d00, 0x2400000, 9600, 0x2002000, 0x2000b00, 0x2000900, 0x2000a00]),
    (0x2000600, 8, [1]), (0x2000700, 8, [2]), (0x2000800, 8, [2]), (0x2000900, 8, [1]), (0x2000a00, 8, [0x3100000]), (0x2000b00, 24, [2, 0x2000c00, 2]), (0x2000c00, 48, []),
    (0x2000d00, 64, [0x2000e00, 0x2000f00, 0x2001100, 0x2500000, 28800, 0x2400000, 9600, 0x2010000]), (0x2000e00, 8, [2]), (0x2000f00, 24, [2, 0x2001000, 2]),
    (0x2001000, 48, []), (0x2001100, 16, [4, 3]), (0x2002000, 80, [0, 0, 0, 0, 0x2100000, 14400, 0, 0x2200000, 4800, 0x2010000]), (0x2010000, 96, [0, 0x2300000, 24]),
    (0x2100000, 115200, []), (0x2200000, 38400, []), (0x2300000, 147456, []), (0x2400000, 76800, []), (0x2500000, 230400, []), (0x1000000, 16, [])] ++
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
theorem rd_1 {q : BitVec 64} (h : PassRd E1 R1 (FoldRd E1 T1 W1) q) : ∃ p ∈ readsW, InRange (BitVec.ofNat 64 p.1) p.2.1 q := by
  have l : ∀ {a n : Nat} {ws : List Nat}, InRange (BitVec.ofNat 64 a) n q → (a, n, ws) ∈ readsW → ∃ p ∈ readsW, InRange (BitVec.ofNat 64 p.1) p.2.1 q := fun h h' ↦ ⟨_, h', h⟩
  unfold PassRd FoldRd at h
  rw [idx_at] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | ⟨r, hr, h⟩ | h | h | h | h | h | h | h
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
  · exact l (a := 0x2000e00) h (List.mem_append_left _ (by simp; rfl))
  · exact l (a := 0x2000f00) h (List.mem_append_left _ (by simp; rfl))
  · exact l (a := 0x2001100) h (List.mem_append_left _ (by simp; rfl))
  · exact l (a := 0x2001000) (n := 48) h (List.mem_append_left _ (by simp; rfl))
  · exact l (a := 0x2500000) (n := 230400) h (List.mem_append_left _ (by simp; rfl))

theorem readsB : ∀ p ∈ readsW, p.1 + p.2.1 ≤ 0x3000000 := by decide +kernel

theorem rd_low {q : BitVec 64} (h : PassRd E1 R1 (FoldRd E1 T1 W1) q) : q.toNat < 0x3000000 := by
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

theorem write_1 : FoldInv E1 T1 W1 R1 mem1 := by
  have w : ∀ j < 8, wordC 0x2000d00 j ([0x2000e00, 0x2000f00, 0x2001100, 0x2500000, 28800, 0x2400000, 9600, 0x2010000].getD j 0) = true := by decide +kernel
  have e : ∀ b < 2, ∀ k < 3, wordC 0x2001000 (3 * b + k) 0 = true := by decide +kernel
  refine ⟨fun j hj ↦ word_1 j (w j hj), word_at0 (a := 0x2000e00) (by decide +kernel), word_at0 (a := 0x2001100) (by decide +kernel), word_1 (a := 0x2001100) 1 (by decide +kernel),
    word_1 (a := 0x2000f00) 1 (by decide +kernel), word_1 (a := 0x2000f00) 2 (by decide +kernel), .inl rfl, by decide, fun b hb k hk ↦ ?_,
    (zeros_1 (a := 0x2500000) (n := 28800) (by simp [objsW, readsW]) (by decide)).2, by unfold NoWrap; decide, by unfold NoWrap; decide, by unfold NoWrap; decide,
    by unfold NoWrap; decide, by unfold NoWrap; decide, by unfold NoWrap; decide, fun q hq ↦ ?_⟩
  · have := word_1 _ (e b hb k hk)
    rwa [show 8 * (3 * b + k) = 24 * b + 8 * k by omega] at this
  · obtain ⟨p, hp, h⟩ := rd_1 (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr hq))))))))))))))))
    obtain ⟨i, hi, rfl⟩ := Cfg.addr_of_range ((Sym.inRange_iff (by rw [num (by have := readsB p hp; omega)]; have := readsB p hp; omega)).1 h).1
      ((Sym.inRange_iff (by rw [num (by have := readsB p hp; omega)]; have := readsB p hp; omega)).1 h).2
    rw [get_1 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hp)) hi]; rfl

theorem pass_1 : PassIn E1 (foldLay 0x3000000#64 0x3100000#64) (W1.pass P1) R1 (FoldInv E1 T1 W1 R1) (FoldRd E1 T1 W1) mem1 where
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

theorem rows_1 : ∀ t < 2, ∀ j < P1.n t, ∀ b < 2, 2 * (2 * P1.seg t + P1.r0 t + j) + b < 2 ^ 64 ∧
    if (2 * (2 * P1.seg t + P1.r0 t + j) + b) % 4 < 3 then (3 * ((2 * (2 * P1.seg t + P1.r0 t + j) + b) / 4) + (2 * (2 * P1.seg t + P1.r0 t + j) + b) % 4 + 1) * 4800 ≤ 28800
      else ((2 * (2 * P1.seg t + P1.r0 t + j) + b) / 4 + 1) * 4800 ≤ 9600 := by decide +kernel

theorem in_1 {rt : Runtime} {S S' : Nat} (hS : foldFrame + addFrame + S' ≤ S) (hb : rt.budget ≤ S') :
    FoldIn rt S S' E1 T1 0x3000000#64 0x3100000#64 W1 P1 R1 mem1 := ⟨pass_1, hS, hb, rows_1⟩

end

/-- **The premises hold together**, for every runtime: one host with the code of the closure and of `Round::add`, and a memory with the job of two workers and two tasks, some of whose rows
are folded from a padding row. -/
theorem fold_sat (rt : Runtime) {S S' : Nat} (hS : foldFrame + addFrame + S' ≤ S) (hb : rt.budget ≤ S') :
    ∃ (h : Host) (k kA : Nat) (E : PassEnv) (T : FoldEnv) (slots dst : BitVec 64) (W : FoldModel) (P : PassModel) (R : RoundPtrs) (e : DataMem),
      @Placed h code k ∧ @Placed h KeccakGkr.RoundAdd.code kA ∧ @FoldIn (@instLabelsOfHost h) rt S S' E T slots dst W P R e ∧ P.T = 2 ∧ P.nTasks = 2 ∧ W.fromLive < W.fromM := by
  obtain ⟨k, hk⟩ := place_placed bytes_ok count_ok own_ok apart_ok (f := fnF) (by simp [fns])
  obtain ⟨kA, hkA⟩ := place_placed bytes_ok count_ok own_ok apart_ok (f := fnR) (by simp [fns])
  exact ⟨host, k, kA, E1, T1, _, _, W1, P1, R1, mem1, hk, hkA, in_1 hS hb, rfl, rfl, by decide⟩

#guard_axioms fold_sat

end

end ProverX64V3Clmul.KeccakGkr.Layer.FoldPass.Sat
