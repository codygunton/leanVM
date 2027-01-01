module

public import ProverX64V3Clmul.Whir.RoundMsg.Contract
public import ProverAsm.Witness.PlaceHost
public import ProverAsm.Witness.Commit
import ProverAsm.Heavy

/-!
# The premises of `round_msg_lsb`'s job and of `adjacent_dots` hold together

`msg_sat`: one host with the code of both functions, one memory and one machine, in which the job's premises (`MsgIn`, `MsgPlaces`) and the function's (`DotsPre`) hold: two
elements in each array, all zero, and one worker. The host and the memory are made up. They show that the premises do not contradict each other, and give no premise of a
dispatch or of a call to any caller.
-/

namespace ProverX64V3Clmul.Whir.RoundMsg.Sat

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.FieldE
open ProverX64V3Clmul.Whir.AdjacentDots
open ProverX64V3Clmul.KeccakGkr.RowsSums (F192sAt)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceHost ProverAsm.Witness.ImageWindows
open ProverAsm.Witness.Commit (Ent storeAll LayOk holdsAt_storeAll)

set_option maxRecDepth 100000

@[expose] public section

/-! ## The host -/

def symOf (c : List Directive) : Label := match c.head? with
  | some (.label l) => l
  | _ => ""

theorem okA : fnOk (symOf RoundMsgLsbClosure2Closure1.code) ".LRoundMsgLsbClosure2Closure1" 1000003 8192 RoundMsgLsbClosure2Closure1.code = true := by decide +kernel
theorem okB : fnOk (symOf WhirAdjacentDots.code) ".LWhirAdjacentDots" 1000003 8192 WhirAdjacentDots.code = true := by decide +kernel

def fnA : Fn := ⟨symOf RoundMsgLsbClosure2Closure1.code, ".LRoundMsgLsbClosure2Closure1", 1000003, 8192, _, okA⟩
def fnB : Fn := ⟨symOf WhirAdjacentDots.code, ".LWhirAdjacentDots", 1000003, 8192, _, okB⟩

def fns : List Fn := [fnA, fnB]

/-- The data labels: the constant, `WORKER_ID`'s `tls_index`, the runtime's GOT slots. -/
def labels : List Label := [dotsOne, workerIdTlsIndexLabel] ++ runtimeSyms.map gotLabel

theorem bytes_ok : bytes (joined fns) ≤ ProverAsm.Witness.PlaceHost.dataAt := Nat.le_trans (joined_bytes fns) (by decide +kernel)
theorem count_ok : labels.length ≤ 2 ^ 20 := by decide +kernel
theorem own_ok : (fns.flatMap (·.own)).Nodup := by decide +kernel
theorem apart_ok : ∀ l ∈ labels, ownOf l ∉ fns.flatMap (·.own) := by decide +kernel

@[instance_reducible] def host : Host := placeHost fns labels bytes_ok count_ok

/-! ## The job, the memory and the machine -/

def E1 : MsgEnv where
  data := 0x2000000#64
  view := 0x2000100#64
  run := 0x2000200#64
  clo := 0x2000300#64
  nAt := 0x2000400#64
  fp := 0x2000500#64
  bp := 0x2000600#64
  slots := 0x2000700#64
  n := 2
  T := 1

def F0 (_ : ℕ) : F192 := ⟨0, 0, 0⟩

/-- A word's bytes. -/
def w8 (v : Nat) : List UInt8 := (List.range 8).map fun i ↦ UInt8.ofNat (v / 256 ^ i)

def z (n : Nat) : List UInt8 := List.replicate n 0

/-- The address of the label `i` of the list. -/
def la (i : Nat) : BitVec 64 := BitVec.ofNat 64 (0x1000000 + 0x4000 * i)

def ents : List Ent :=
  [(la 0, 8, w8 1), (la 1, 16, z 16), (0x2000000, 16, w8 0x2000100 ++ w8 0x2000200), (0x2000100, 24, w8 0x2000700 ++ w8 1 ++ w8 1), (0x2000200, 8, w8 0x2000300),
    (0x2000300, 40, w8 0x2000400 ++ w8 0x2000500 ++ w8 2 ++ w8 0x2000600 ++ w8 2), (0x2000400, 8, w8 2), (0x2000500, 48, z 48), (0x2000600, 48, z 48), (0x2000700, 128, z 128),
    (0x2000800, 96, z 96), (0x2010000, 928, z 928)]

theorem lay_ok : LayOk (ents.map fun e ↦ (e.1, e.2.1)) := by decide +kernel

theorem len_ok : ∀ e ∈ ents, e.2.2.length = e.2.1 := by decide +kernel

/-- The memory. -/
@[irreducible] def mem : DataMem := storeAll {} ents

/-- A machine at `adjacent_dots`' entry. -/
def mach : MachineData := { regs := { rsp := 0x2010398, rdi := 0x2000800, rsi := 0x2000500, rdx := 2, rcx := 0x2000600, r8 := 2 }, dmem := mem }

def args : DotsAt := ⟨0x2000500, 0x2000600, 2, 0x2000800⟩

end

theorem holds {e : Ent} (h : e ∈ ents) : ∀ i < e.2.1, mem.get? (e.1 + BitVec.ofNat 64 i) = some (e.2.2.getD i 0) := fun i hi ↦ by
  unfold mem
  have hl := len_ok e h
  refine (holdsAt_storeAll ents {} len_ok lay_ok e h i (by omega)).trans ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  rfl

/-- An object at `a` has the word `v` at the offset `o`. -/
def wordC (a : BitVec 64) (o v : Nat) : Bool := decide (v < 256 ^ 8) &&
  ents.any fun e ↦ decide (e.1 = a) && decide (o + 8 ≤ e.2.1) && (List.range 8).all fun i ↦ decide (e.2.2.getD (o + i) 0 = UInt8.ofNat (v / 256 ^ i))

theorem word_at {a : BitVec 64} (o : Nat) {v : Nat} (h : wordC a o v = true) : WordAt mem (a + BitVec.ofNat 64 o) 8 v := by
  simp only [wordC, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨hv, e, he, ⟨rfl, ho⟩, hw⟩ := h
  refine wordAt_of_digits hv fun i hi ↦ ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, holds he (o + i) (by omega)]
  exact congrArg some (hw i hi)

theorem word0 {a : BitVec 64} {v : Nat} (h : wordC a 0 v = true) : WordAt mem a 8 v := by
  have := word_at 0 h
  rwa [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a] at this

/-- Zero bytes are zero elements. -/
theorem zeros {a : BitVec 64} (h : (a, 48, z 48) ∈ ents) : F192sAt mem a 2 F0 := fun j hj i hi ↦ by
  rw [holds h _ (by show 24 * j + i < 48; omega)]
  have : ∀ j < 2, ∀ i < 24, (z 48).getD (24 * j + i) 0 = ProverX64V3Clmul.KeccakGkr.RowsSums.f192Byte (F0 j) i := by decide +kernel
  exact congrArg some (this j hj i hi)

/-! ## Where the bytes are -/

/-- Two lists of regions, all below `2 ^ 64`, each of the one apart from each of the other. -/
def apartB (A B : List (BitVec 64 × Nat)) : Bool :=
  (A ++ B).all (fun r ↦ r.1.toNat + r.2 ≤ 2 ^ 64) && A.all fun r ↦ B.all fun r' ↦ r.1.toNat + r.2 ≤ r'.1.toNat || r'.1.toNat + r'.2 ≤ r.1.toNat

theorem apart_of {A B : List (BitVec 64 × Nat)} (h : apartB A B = true) {q : BitVec 64} (ha : InRegions A q) : ¬ InRegions B q := fun ⟨r', hr', hq'⟩ ↦ by
  obtain ⟨r, hr, hq⟩ := ha
  simp only [apartB, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
  have h1 := (Sym.inRange_iff (h.1 r (List.mem_append_left _ hr))).1 hq
  have h2 := (Sym.inRange_iff (h.1 r' (List.mem_append_right _ hr'))).1 hq'
  have := h.2 r hr r' hr'
  omega

section
attribute [local instance] host

theorem addr_label {i : Nat} {l : Label} (h : labels[i]? = some l) (hi : labels.idxOf l = i) : addrOf l = la i := by
  have hl := List.mem_of_getElem? h
  rw [show addrOf l = BitVec.ofNat 64 (idxAddr labels l) from place_data bytes_ok count_ok own_ok apart_ok hl, idxAddr, hi]
  rfl

theorem addr_one : addrOf dotsOne = la 0 := addr_label (by decide +kernel) (by decide +kernel)
theorem addr_idx : addrOf workerIdTlsIndexLabel = la 1 := addr_label (by decide +kernel) (by decide +kernel)

/-- The GOT slots are below the job's data. -/
theorem got_low {q : BitVec 64} (h : HeapGot q) : q.toNat < 0x2000000 := by
  obtain ⟨l, hl, -, hq⟩ := h
  have hc : ∀ l ∈ runtimeSyms, gotLabel l ∈ labels ∧ idxAddr labels (gotLabel l) + 8 ≤ 0x2000000 := by decide +kernel
  obtain ⟨h1, h2⟩ := hc l hl
  have e : gotAddr l = BitVec.ofNat 64 (idxAddr labels (gotLabel l)) := place_data bytes_ok count_ok own_ok apart_ok h1
  have e' : (gotAddr l).toNat = idxAddr labels (gotLabel l) := by rw [e, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have := (Sym.inRange_iff (by rw [e']; omega)).1 hq
  omega

def objs1 : List (BitVec 64 × Nat) :=
  [(0x2000000, 16), (0x2000100, 24), (0x2000200, 8), (0x2000300, 40), (0x2000400, 8), (0x2000500, 48), (0x2000600, 48), (la 1, 16), (la 0, 8)]

theorem objs_eq : E1.objs = objs1 := by
  unfold MsgEnv.objs
  rw [addr_idx, addr_one]
  rfl

theorem in1 : MsgIn E1 F0 F0 mem where
  data := ⟨word0 (a := 0x2000000) (by decide +kernel), word_at (a := 0x2000000) 8 (by decide +kernel)⟩
  view := ⟨word0 (a := 0x2000100) (by decide +kernel), word_at (a := 0x2000100) 8 (by decide +kernel),
    word_at (a := 0x2000100) 16 (by decide +kernel)⟩
  run := word0 (a := 0x2000200) (by decide +kernel)
  clo := ⟨word0 (a := 0x2000300) (by decide +kernel), word_at (a := 0x2000300) 8 (by decide +kernel),
    word_at (a := 0x2000300) 16 (by decide +kernel), word_at (a := 0x2000300) 24 (by decide +kernel),
    word_at (a := 0x2000300) 32 (by decide +kernel)⟩
  nAt := word0 (a := 0x2000400) (by decide +kernel)
  f := zeros (by decide +kernel)
  b := zeros (by decide +kernel)
  one := by rw [addr_one]; exact word0 (by decide +kernel)
  idx := by rw [addr_idx]; exact word_at (a := la 1) 8 (by decide +kernel)
  noWrap := by
    rw [objs_eq]
    unfold NoWrap
    decide +kernel
  slotsEnd := by unfold NoWrap; decide
  empty w hw := by
    obtain rfl : w = 0 := Nat.lt_one_iff.1 hw
    have h : WordAt mem (E1.slot 0) 8 0 := word0 (a := 0x2000700) (by decide +kernel)
    unfold full
    rw [h.2]
    decide

theorem places1 : MsgPlaces E1 (InRegions (objs1 ++ [(0x2000700, 128)])) where
  read q hq := by
    rw [objs_eq] at hq
    obtain ⟨r, h, h'⟩ := hq
    exact ⟨r, List.mem_append_left _ h, h'⟩
  slot w hw q hq := by
    obtain rfl : w = 0 := Nat.lt_one_iff.1 hw
    have hq : InRange (0x2000700#64 + BitVec.ofNat 64 0) 104 q := hq
    have h1 := (Sym.inRange_iff (by decide)).1 hq
    have h2 : InRegions [((0x2000700 : BitVec 64), 128)] q := ⟨_, List.mem_cons_self, (Sym.inRange_iff (by decide)).2 (by
      have e : (0x2000700#64 + BitVec.ofNat 64 0).toNat = 0x2000700 := by decide
      have e' : (0x2000700 : BitVec 64).toNat = 0x2000700 := by decide
      dsimp only
      omega)⟩
    obtain ⟨r, h, h'⟩ := id h2
    refine ⟨⟨r, List.mem_append_right _ h, h'⟩, fun hg ↦ ?_, by rw [objs_eq]; exact apart_of (by decide +kernel) h2⟩
    have := got_low hg
    have e : (0x2000700#64 + BitVec.ofNat 64 0).toNat = 0x2000700 := by decide
    omega

theorem dots1 : DotsPre args F0 F0 mach := by
  have hR : ∀ q, args.R q → InRegions [((0x2000500 : BitVec 64), 48), (0x2000600, 48), (la 0, 8)] q := fun q hq ↦ by
    unfold DotsAt.R at hq
    rw [addr_one] at hq
    exact hq.elim (fun h ↦ ⟨_, List.mem_cons_self, h⟩) fun hq ↦ hq.elim (fun h ↦ ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h⟩) fun h ↦
      ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), h⟩
  have hS : ∀ q, scratchRet mach dotsStack q → InRegions [((0x2010000 : BitVec 64), 928)] q := fun q hq ↦ ⟨_, List.mem_cons_self, hq⟩
  have hO : ∀ q, InRange args.out 96 q → InRegions [((0x2000800 : BitVec 64), 96)] q := fun q hq ↦ ⟨_, List.mem_cons_self, hq⟩
  exact {
    rdi := rfl, rsi := rfl, rdx := rfl, rcx := rfl, r8 := rfl
    stack := ⟨by decide, by decide, fun i hi ↦ by
      show (mem.get? (0x2010000#64 + _)).isSome
      exact Option.isSome_iff_exists.mpr ⟨_, holds (e := (0x2010000, 928, z 928)) (by decide +kernel) i hi⟩⟩
    rule := .of (by decide) rfl
    f := zeros (by decide +kernel), b := zeros (by decide +kernel)
    fEnd := by unfold NoWrap; decide
    bEnd := by unfold NoWrap; decide
    one := by
      rw [addr_one]
      exact ⟨word0 (by decide +kernel), by unfold NoWrap; decide⟩
    out := ⟨fun i hi ↦ by
      show (mem.get? (0x2000800#64 + _)).isSome
      exact Option.isSome_iff_exists.mpr ⟨_, holds (e := (0x2000800, 96, z 96)) (by decide +kernel) i hi⟩, by unfold NoWrap; decide⟩
    outApart := fun q hq ↦ ⟨fun h ↦ apart_of (by decide +kernel) (hO q hq) (hR q h), fun h ↦ apart_of (by decide +kernel) (hO q hq) (hS q h)⟩
    readApart := fun q hq h ↦ apart_of (by decide +kernel) (hR q hq) (hS q h) }

end

public section

/-- **The premises hold together**: one host with the code of the job and of `adjacent_dots`, one memory with the job's objects, and a machine at the function's entry. -/
theorem msg_sat : ∃ (h : Host) (k ka : Nat) (E : MsgEnv) (F G : ℕ → F192) (B : BitVec 64 → Prop) (A : DotsAt) (m : MachineData),
    @Placed h RoundMsgLsbClosure2Closure1.code k ∧ @Placed h WhirAdjacentDots.code ka ∧ @MsgIn (@instLabelsOfHost h) E F G m.dmem ∧ @MsgPlaces (@instLabelsOfHost h) E B ∧
      0 < tasksN E.n ∧ 0 < E.T ∧ @DotsPre (@instLabelsOfHost h) A F G m := by
  obtain ⟨k, hk⟩ := place_placed bytes_ok count_ok own_ok apart_ok (f := fnA) (by simp [fns])
  obtain ⟨ka, hka⟩ := place_placed bytes_ok count_ok own_ok apart_ok (f := fnB) (by simp [fns])
  exact ⟨host, k, ka, E1, F0, F0, _, args, mach, hk, hka, in1, places1, by decide, by decide, dots1⟩

#guard_axioms msg_sat

end

end ProverX64V3Clmul.Whir.RoundMsg.Sat
