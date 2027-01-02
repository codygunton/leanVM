module

public import ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Spec
public import ProverX64V3Clmul.KeccakGkr.SlotSlices.Sat
public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Runtime.Bytes
public import ProverAsm.Runtime.X64.ClaimConf
import ProverAsm.Heavy

/-!
# `Round::add`'s premises hold together (x86-64)

`add_premises_sat`: for every runtime there are a host that has `Round::add`'s code, a memory, and a pool claim's steps, in which the premises of `add_specIn` hold: the
claim reads every byte and writes the sums and its stack. All the numbers are zero: the field, its tables, the weights, the constants, the rows, `eq` and the sums; the twelve
constants of the image are as the pinned assembly has them. The host and the memory are made up. They show that the premises do not contradict each other, and give no
premise to any caller.
-/

namespace ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Sat

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.FieldE ProverAsm.Statement.Commit
open ProverAsm.Model.KeccakGkr.Power ProverAsm.Model.KeccakGkr.Clmul
open ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceHost ProverAsm.Witness.ImageWindows
open ProverX64V3Clmul.KeccakGkr.SlotSlices.Sat (put put_get wbs)
open ProverX64V3Clmul.KeccakGkr.SlotSlices (add_off)
open ProverX64V3Clmul.KeccakGkr.RoundAdd (code)
open ProverX64V3Clmul.KeccakGkr.FoldGroup (Lift MemsetR)
open ProverX64V3Clmul.Field.Powers (F192At)

@[expose] public section

/-! ## The host -/

theorem okR : fnOk roundAddLabel ".LRoundAdd" 1000003 32768 code = true := by decide +kernel

/-- The function's code, as a function of the host. -/
def fnR : Fn := ⟨roundAddLabel, ".LRoundAdd", 1000003, 32768, _, okR⟩

/-- The data labels: `memset`'s GOT slot, the sources' constants. -/
def labelsR : List Label := gotLabel "memset" :: srcLabels

theorem bytesR : bytes (joined [fnR]) ≤ ProverAsm.Witness.PlaceHost.dataAt := Nat.le_trans (joined_bytes [fnR]) (by decide +kernel)
theorem countR : labelsR.length ≤ 2 ^ 20 := by decide +kernel
theorem ownR : ([fnR].flatMap (·.own)).Nodup := by decide +kernel
theorem apartR : ∀ l ∈ labelsR, ownOf l ∉ [fnR].flatMap (·.own) := by decide +kernel

@[instance_reducible] def hostR : Host := placeHost [fnR] labelsR bytesR countR

/-! ## The memory -/

/-- The objects: address, length, the words at the start; the other bytes are zero. `ms` is `memset`'s address. -/
def objsW (ms : Nat) : List (Nat × Nat × List Nat) :=
  [(0x2000000, 80, [0, 0, 0, 0, 0x2100000, 14400, 0, 0x2200000, 4800, 0x2010000]), (0x2010000, 96, [0, 0x2300000, 24]),
    (0x2020000, 64, [0x2400000, 4800, 0x2400000, 4800, 0x2400000, 4800, 0x2400000, 4800]), (0x2030000, 24, []),
    (0x2100000, 115200, []), (0x2200000, 38400, []), (0x2300000, 147456, []), (0x2400000, 38400, []), (0x3000000, 576, []),
    (0x8000000, 0x2000000, []), (0x1000000, 8, [ms])] ++
  (List.range 12).map fun i ↦ (0x1004000 + 0x4000 * i, 32, srcWords.getD i [])

def objsR (ms : Nat) : List (Nat × Nat × (Nat → UInt8)) := (objsW ms).map fun p ↦ (p.1, p.2.1, wbs p.2.2)

def memR (ms : Nat) : DataMem := put (objsR ms)

/-- The arguments. -/
def argsR : Args where
  rd := 0x2000000#64
  wp := 0x2100000#64
  cp := 0x2200000#64
  fp := 0x2010000#64
  tbp := 0x2300000#64
  sp := 0x3000000#64
  rows := 0x2020000#64
  tp _ := 0x2400000#64
  ep := 0x2030000#64

/-- The machine at the call: RSP in the stack's object, `8` modulo `16`. -/
def machR (ms : Nat) : MachineData :=
  { regs := { rsp := 0x9000008, rdi := 0x2000000, rsi := 0x3000000, rdx := 0x2020000, rcx := 0x2030000 }, dmem := memR ms }

def fieldR : PowerField := ⟨fun _ ↦ 0, fun _ ↦ 0⟩

end

public section

theorem objs_apart (ms : Nat) : SlotSlices.Sat.Apart ((objsR ms).map fun e ↦ (e.1, e.2.1)) := by
  rw [show (objsR ms).map (fun e ↦ (e.1, e.2.1)) = (objsW 0).map fun p ↦ (p.1, p.2.1) by unfold objsR; rw [List.map_map]; rfl]
  unfold SlotSlices.Sat.Apart
  decide +kernel

section
variable {ms : Nat}

theorem get_R {p : Nat × Nat × List Nat} (hp : p ∈ objsW ms) {i : Nat} (hi : i < p.2.1) :
    (memR ms).get? (BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) = some (wbs p.2.2 i) :=
  put_get _ (objs_apart ms) (p.1, p.2.1, wbs p.2.2) (List.mem_map_of_mem (f := fun p : Nat × Nat × List Nat ↦ (p.1, p.2.1, wbs p.2.2)) hp) i hi

/-- An object that is listed with any address of `memset`. -/
theorem map_R {a n : Nat} (h : (a, n) ∈ (objsW 0).map fun p ↦ (p.1, p.2.1)) : Mapped (memR ms) (BitVec.ofNat 64 a) n := by
  rw [show (objsW 0).map (fun p ↦ (p.1, p.2.1)) = (objsW ms).map fun p ↦ (p.1, p.2.1) from rfl] at h
  obtain ⟨p, hp, e⟩ := List.mem_map.1 h
  cases e
  exact fun i hi ↦ by rw [get_R hp hi]; rfl

/-- Word `j` of an object. -/
theorem word_R {a n : Nat} {ws : List Nat} (hp : (a, n, ws) ∈ objsW ms) {j : Nat} (hj : 8 * j + 8 ≤ n) (hv : ws.getD j 0 < 2 ^ 64) :
    WordAt (memR ms) (BitVec.ofNat 64 a + BitVec.ofNat 64 (8 * j)) 8 (ws.getD j 0) :=
  wordAt_of_digits (by norm_num; exact hv) fun i hi ↦ by
    rw [add_off, get_R hp (i := 8 * j + i) (show 8 * j + i < n by omega)]
    unfold wbs
    rw [show (8 * j + i) / 8 = j by omega, show (8 * j + i) % 8 = i by omega]

theorem word_0 {a n : Nat} {ws : List Nat} (hp : (a, n, ws) ∈ objsW ms) {j : Nat} (hj : 8 * j + 8 ≤ n) {v : Nat} (e : ws.getD j 0 = v) (hv : v < 2 ^ 64) :
    WordAt (memR ms) (BitVec.ofNat 64 a + BitVec.ofNat 64 (8 * j)) 8 v := e ▸ word_R hp hj (e ▸ hv)

/-- `n` zero words. -/
theorem zeros_R {a n : Nat} (hp : (a, 8 * n, ([] : List Nat)) ∈ objsW ms) (ha : a + 8 * n < 2 ^ 64) : WordsAt (memR ms) (BitVec.ofNat 64 a) n fun _ ↦ 0 :=
  ⟨by unfold NoWrap; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega, fun j hj ↦ word_0 hp (by omega) rfl (Nat.two_pow_pos 64)⟩

theorem usize_R {a n : Nat} {ws : List Nat} (hp : (a, n, ws) ∈ objsW ms) (j : Nat) (hj : 8 * j + 8 ≤ n) {v : Nat} (e : ws.getD j 0 = v) (hv : v < 2 ^ 64) :
    UsizeAt (memR ms) (BitVec.ofNat 64 a + BitVec.ofNat 64 (8 * j)) v := ProverAsm.Bus.X64.usizeAt_of_wordAt (word_0 hp hj e hv) hv

end

section
attribute [local instance] hostR

theorem src_at : ∀ i < 12, addrOf (srcLabels.getD i "") = BitVec.ofNat 64 (0x1004000 + 0x4000 * i) := fun i hi ↦ by
  have h : ∀ i < 12, srcLabels.getD i "" ∈ labelsR ∧ idxAddr labelsR (srcLabels.getD i "") = 0x1004000 + 0x4000 * i := by decide +kernel
  rw [← (h i hi).2]
  exact place_data bytesR countR ownR apartR (h i hi).1

theorem got_at : gotAddr "memset" = 0x1000000#64 := by
  have h : gotLabel "memset" ∈ labelsR ∧ idxAddr labelsR (gotLabel "memset") = 0x1000000 := by decide +kernel
  exact (place_data bytesR countR ownR apartR h.1).trans (by rw [h.2])

/-- `memset`'s address. -/
@[expose] def msR : Nat := (Kraken.label! "memset").toBitVec.toNat

/-- The regions that the function reads, as numbers. -/
@[expose] def readsN : List (Nat × Nat) :=
  (List.range 12).map (fun i ↦ (0x1004000 + 0x4000 * i, 32)) ++ [(0x2000000, 80), (0x2100000, 115200), (0x2200000, 38400), (0x2010000, 96), (0x2300000, 147456),
    (0x2020000, 64), (0x2400000, 38400), (0x2400000, 38400), (0x2400000, 38400), (0x2400000, 38400), (0x2030000, 24)]

theorem reads_eq : argsR.reads = readsN.map fun p ↦ (BitVec.ofNat 64 p.1, p.2) := by
  unfold Args.reads readsN
  rw [List.map_append, List.map_map]
  refine congr (congrArg _ (List.map_congr_left fun i hi ↦ ?_)) rfl
  rw [src_at i (List.mem_range.1 hi)]
  rfl

variable {S : Nat}

theorem pre_R (hS : S ≤ 0x800000) :
    AddPre S argsR fieldR (fun _ _ _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ _ ↦ 0) (fun _ _ ↦ 0) ⟨0, 0, 0⟩ (machR msR) := by
  have rsp : rspOf (machR msR) = 0x9000008#64 := rfl
  have hF : addFrame = 4816 := rfl
  have low : (rspOf (machR msR) - BitVec.ofNat 64 (S + addFrame)).toNat = 0x9000008 - (S + 4816) := by
    rw [rsp, hF, BitVec.toNat_sub, BitVec.toNat_ofNat, show (0x9000008#64).toNat = 0x9000008 from rfl]; omega
  have num : ∀ {a : Nat}, a < 2 ^ 64 → (BitVec.ofNat 64 a).toNat = a := fun h ↦ by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h
  have rN : ∀ p ∈ readsN, p.1 + p.2 ≤ 0x3000000 ∧ (p.1, p.2) ∈ (objsW 0).map fun p ↦ (p.1, p.2.1) := by decide +kernel
  have rd : ∀ r ∈ argsR.reads, ∃ p ∈ readsN, r = (BitVec.ofNat 64 p.1, p.2) := fun r hr ↦ by
    rw [reads_eq] at hr
    obtain ⟨p, hp, e⟩ := List.mem_map.1 hr
    exact ⟨p, hp, e.symm⟩
  have w2 : ∀ (j v : Nat), ([0, 0, 0, 0, 0x2100000, 14400, 0, 0x2200000, 4800, 0x2010000] : List Nat).getD j 0 = v → 8 * j + 8 ≤ 80 → v < 2 ^ 64 →
      UsizeAt (memR msR) (0x2000000#64 + BitVec.ofNat 64 (8 * j)) v := fun j v e hj hv ↦ usize_R (by simp [objsW]) j hj e hv
  have w0 : ∀ (j v : Nat), ([0, 0x2300000, 24] : List Nat).getD j 0 = v → 8 * j + 8 ≤ 96 → v < 2 ^ 64 →
      WordAt (memR msR) (0x2010000#64 + BitVec.ofNat 64 (8 * j)) 8 v := fun j v e hj hv ↦ word_0 (by simp [objsW]) hj e hv
  refine ⟨⟨?_, ?_, fun i hi ↦ ?_⟩, rfl, by rw [rsp]; rfl, ⟨fun l hl ↦ ?_, List.pairwise_singleton _ _⟩, rfl, rfl, rfl, rfl, w2 4 _ rfl (by decide) (by decide),
    w2 5 _ rfl (by decide) (by decide), w2 7 _ rfl (by decide) (by decide), w2 8 _ rfl (by decide) (by decide), w2 9 _ rfl (by decide) (by decide),
    zeros_R (n := 14400) (by simp [objsW]) (by decide), zeros_R (n := 4800) (by simp [objsW]) (by decide), ⟨?_, ?_, ⟨by unfold NoWrap; decide, fun j hj ↦ ?_⟩, w0 11 0 rfl (by decide) (by decide),
      zeros_R (n := 18432) (by simp [objsW]) (by decide), fun _ _ ↦ Nat.two_pow_pos 64, Nat.two_pow_pos 64⟩, fun i ↦ ?_, ?_, fun i hi ↦ ⟨?_, ?_⟩,
    zeros_R (n := 72) (by simp [objsW]) (by decide), fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · rw [rsp, hF]; show S + 4816 ≤ 0x9000008; omega
  · rw [rsp]; decide
  · have e : rspOf (machR msR) - BitVec.ofNat 64 (S + addFrame) + BitVec.ofNat 64 i = BitVec.ofNat 64 0x8000000 + BitVec.ofNat 64 (0x1000008 - (S + 4816) + i) := by
      refine BitVec.eq_of_toNat_eq ?_
      rw [Sym.toNat_add_ofNat _ _ (by rw [low]; omega), low, Sym.toNat_add_ofNat _ _ (by rw [num (by decide)]; omega), num (by decide)]
      omega
    rw [e]
    exact map_R (ms := msR) (a := 0x8000000) (n := 0x2000000) (by decide +kernel) _ (by rw [hF] at hi; omega)
  · obtain rfl := List.mem_singleton.1 hl
    rw [got_at]
    refine ⟨?_, by unfold NoWrap; decide, .inl (by rw [low]; show 0x1000000 + 8 ≤ _; omega), fun _ h ↦ absurd h List.not_mem_nil⟩
    have h := word_0 (ms := msR) (a := 0x1000000) (n := 8) (ws := [msR]) (by simp [objsW]) (j := 0) (by decide) rfl (BitVec.isLt _)
    exact ProverAsm.Runtime.bytesAt_of_word (by rwa [show BitVec.ofNat 64 (8 * 0) = 0#64 from rfl, BitVec.add_zero] at h)
  · exact usize_R (a := 0x2010000) (n := 96) (ws := [0, 0x2300000, 24]) (by simp [objsW]) 1 (by decide) rfl (by decide)
  · exact usize_R (a := 0x2010000) (n := 96) (ws := [0, 0x2300000, 24]) (by simp [objsW]) 2 (by decide) rfl (by decide)
  · have := w0 (6 + j) 0 (by interval_cases j <;> rfl) (by omega) (by decide)
    rwa [show 8 * (6 + j) = 48 + 8 * j by omega, ← add_off] at this
  · have h : ∀ i : Fin 4, UsizeAt (memR msR) (0x2020000#64 + BitVec.ofNat 64 (8 * (2 * i.val))) 0x2400000 ∧
        UsizeAt (memR msR) (0x2020000#64 + BitVec.ofNat 64 (8 * (2 * i.val + 1))) 4800 := fun i ↦
      ⟨usize_R (n := 64) (ws := [0x2400000, 4800, 0x2400000, 4800, 0x2400000, 4800, 0x2400000, 4800]) (by simp [objsW]) _ (by omega) (by fin_cases i <;> rfl) (by decide),
        usize_R (n := 64) (ws := [0x2400000, 4800, 0x2400000, 4800, 0x2400000, 4800, 0x2400000, 4800]) (by simp [objsW]) _ (by omega) (by fin_cases i <;> rfl) (by decide)⟩
    have h1 := (h i).1
    have h2 := (h i).2
    rw [show 8 * (2 * i.val) = 16 * i.val by omega] at h1
    rw [show 8 * (2 * i.val + 1) = 16 * i.val + 8 by omega] at h2
    exact ⟨h1, h2, zeros_R (n := 4800) (by simp [objsW]) (by decide)⟩
  · have z : ∀ o, o + 8 ≤ 24 → KeccakF.WordAt (memR msR) (0x2030000#64 + BitVec.ofNat 64 o) 0 := fun o ho i hi ↦ by
      have hi' : i < 8 := hi
      rw [add_off]
      refine (get_R (ms := msR) (p := (0x2030000, 24, [])) (by simp [objsW]) (i := o + i) (by show o + i < 24; omega)).trans ?_
      rw [show wbs [] (o + i) = 0 by simp [wbs]]
      interval_cases i <;> rfl
    exact ⟨z 0 (by decide), z 8 (by decide), z 16 (by decide)⟩
  · rw [src_at i hi, num (by omega)]; omega
  · rw [src_at i hi]
    refine ⟨by unfold NoWrap; rw [num (by omega)]; omega, fun j hj ↦ word_0 (n := 32) (ws := srcWords.getD i []) ?_ (by omega) rfl ?_⟩
    · exact List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩)
    · have : ∀ i < 12, ∀ j < 4, (srcWords.getD i []).getD j 0 < 2 ^ 64 := by decide
      exact this i hi j hj
  · obtain ⟨p, hp, rfl⟩ := rd r hr
    obtain ⟨b1, b2⟩ := rN p hp
    refine ⟨.inr ?_, ?_, map_R b2⟩
    · show (BitVec.ofNat 64 p.1).toNat + p.2 ≤ 0x3000000
      rw [num (by omega)]; exact b1
    · unfold NoWrap; rw [num (by omega)]; show p.1 + p.2 ≤ _; omega
  · rcases List.mem_cons.1 hr with rfl | hr
    · exact .inl (by rw [low]; show 0x3000000 + 576 ≤ _; omega)
    · obtain ⟨p, hp, rfl⟩ := rd r hr
      obtain ⟨b1, -⟩ := rN p hp
      refine .inl ?_
      rw [low]
      show (BitVec.ofNat 64 p.1).toNat + p.2 ≤ _
      rw [num (by omega)]; omega

end

/-- **The premises of `add_specIn` hold together**, for every runtime and every budget `S` of at most `2 ^ 23` bytes that covers the runtime's: a host with the code, a claim's
steps (`Conf.claim`) within all bytes for reading and the sums and the stack for writing, and a memory. -/
theorem add_premises_sat (rt : Runtime) {S : Nat} (hb : rt.budget ≤ S) (hS : S ≤ 0x800000) :
    ∃ (h : Host) (k : Nat) (A : Args) (F : PowerField) (tb : ℕ → ℕ → Limbs) (a c : ℕ → ℕ) (t : Fin 4 → ℕ → ℕ) (sums : Fin 8 → ℕ → ℕ) (eq : F192) (m : MachineData)
      (Rd Wr : BitVec 64 → Prop), @NativeRustcX64.Placed h code k ∧ @Lift h (@X64.Conf.claim h rt Rd Wr).tr Rd Wr ∧ @MemsetR h (@X64.Conf.claim h rt Rd Wr).tr Rd Wr S ∧
      @AddPre (@instLabelsOfHost h) S A F tb a c t sums eq m ∧ (∀ r ∈ (A.sp, 576) :: @Args.reads (@instLabelsOfHost h) A, ∀ q, InRange r.1 r.2 q → Rd q) ∧
      (∀ q, InRange A.sp 576 q → Wr q) ∧ (∀ q, scratchRet m (S + addFrame) q → Rd q ∧ Wr q) ∧ ∀ q, InRange (@gotAddr (@instLabelsOfHost h) "memset") 8 q → Rd q := by
  obtain ⟨k, hk⟩ := place_placed bytesR countR ownR apartR (f := fnR) List.mem_cons_self
  let := hostR
  refine ⟨hostR, k, argsR, fieldR, _, _, _, _, _, _, machR msR, fun _ ↦ True, fun q ↦ InRange argsR.sp 576 q ∨ scratchRet (machR msR) (S + addFrame) q, hk,
    fun s P h ↦ (X64.Conf.claim rt _ _).lift s P h, fun m hm ↦ ?_, pre_R hS, fun _ _ _ _ ↦ trivial, fun _ h ↦ .inl h, fun _ h ↦ ⟨trivial, .inr h⟩, fun _ _ ↦ trivial⟩
  exact X64.memsetR_claim hb m ⟨hm.1.1, hm.1.2.1, hm.1.2.2, fun _ _ ↦ trivial, fun q hq ↦ hq.elim (hm.2.2 q) fun h ↦ (hm.2.1 q h).2⟩

#guard_axioms add_premises_sat

end

end ProverX64V3Clmul.KeccakGkr.Layer.RoundAdd.Sat
