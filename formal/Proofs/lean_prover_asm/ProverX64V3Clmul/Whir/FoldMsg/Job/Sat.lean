module

public import ProverX64V3Clmul.Whir.FoldMsg.Job.Contract
public import ProverAsm.Witness.PlaceHost
public import ProverAsm.Witness.Commit
import ProverAsm.Heavy
public meta import ProverAsm.Witness.SeqHost

/-!
# The premises of `fold_and_msg_lsb`'s job and of its two closures hold together

`fold_sat`: one host with the code of the job, of the chunks' closure, of its inner closure and of `adjacent_dots`, one memory, and a machine at the entry of each closure, in which the premises of
the job (`FoldIn`, `FoldPlaces`), of the chunks' closure (`TaskPre`, which streams) and of the inner one (`StagePre`) hold: four elements in each table, all zero, and two workers. The host and the
memory are made up. They show that the premises do not contradict each other, and give no premise of a dispatch or of a call to any caller.
-/

namespace ProverX64V3Clmul.Whir.FoldMsg.Job.Sat

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.FieldE LeanVM.Parameters
open ProverX64V3Clmul.Whir.AdjacentDots
open ProverX64V3Clmul.Whir.RoundMsg (tasksN full)
open ProverX64V3Clmul.KeccakGkr.RowsSums (F192sAt limb)
open ProverAsm.Statement.Commit.X64 (InRegions)
open ProverAsm.Field.Lanes (tab0 tab1)
open ProverAsm.Witness.SeqHost ProverAsm.Witness.PlaceHost ProverAsm.Witness.ImageWindows
open ProverAsm.Witness.Commit (Ent storeAll LayOk holdsAt_storeAll)

set_option maxRecDepth 100000

@[expose] public section

/-! ## The host -/

def symOf (c : List Directive) : Label := match c.head? with
  | some (.label l) => l
  | _ => ""

theorem okJ : fnOk (symOf WhirAccumulateMsgChunksClosure1.code) ".LWhirAccumulateMsgChunksClosure1" 1000003 8192 WhirAccumulateMsgChunksClosure1.code = true := by decide +kernel
theorem okT : fnOk (symOf FoldAndMsgLsbClosure0.code) ".LFoldAndMsgLsbClosure0" 1000003 8192 FoldAndMsgLsbClosure0.code = true := by decide +kernel
theorem okB : fnOk (symOf Closure0Closure02.code) ".LWhirClosure0Closure02" 1000003 8192 Closure0Closure02.code = true := by decide +kernel
theorem okA : fnOk (symOf WhirAdjacentDots.code) ".LWhirAdjacentDots" 1000003 8192 WhirAdjacentDots.code = true := by decide +kernel

def fnJ : Fn := ⟨symOf WhirAccumulateMsgChunksClosure1.code, ".LWhirAccumulateMsgChunksClosure1", 1000003, 8192, _, okJ⟩
def fnT : Fn := ⟨symOf FoldAndMsgLsbClosure0.code, ".LFoldAndMsgLsbClosure0", 1000003, 8192, _, okT⟩
def fnB : Fn := ⟨symOf Closure0Closure02.code, ".LWhirClosure0Closure02", 1000003, 8192, _, okB⟩
def fnA : Fn := ⟨symOf WhirAdjacentDots.code, ".LWhirAdjacentDots", 1000003, 8192, _, okA⟩

def fns : List Fn := [fnJ, fnT, fnB, fnA]

/-- The data labels: the constants, `WORKER_ID`'s `tls_index`, the runtime's GOT slots. -/
def labels : List Label := [dotsOne, workerIdTlsIndexLabel, tab4L, tab2L] ++ runtimeSyms.map gotLabel

theorem bytes_ok : bytes (joined fns) ≤ ProverAsm.Witness.PlaceHost.dataAt := Nat.le_trans (joined_bytes fns) (by decide +kernel)
theorem count_ok : labels.length ≤ 2 ^ 20 := by heavy_decide
theorem own_ok : (fns.flatMap (·.own)).Nodup := by decide +kernel
theorem apart_ok : ∀ l ∈ labels, ownOf l ∉ fns.flatMap (·.own) := by decide +kernel

@[instance_reducible] def host : Host := placeHost fns labels bytes_ok count_ok

/-! ## The job, the memory and the machines -/

def E1 : FoldEnv where
  data := 0x2000000#64
  view := 0x2000100#64
  clo := 0x2000200#64
  pair := 0x2000300#64
  ec := 0x2000400#64
  env := 0x2000500#64
  cks := 0x2000600#64
  fp := 0x2000700#64
  bp := 0x2000800#64
  rp := 0x2000900#64
  fl := 0x2000a00#64
  stream := true
  fo := 0x2000b00#64
  bo := 0x2000c00#64
  slots := 0x2000d00#64
  half := 2
  T := 2

def F0 (_ : ℕ) : F192 := ⟨0, 0, 0⟩

/-- A word's bytes. -/
def w8 (v : Nat) : List UInt8 := (List.range 8).map fun i ↦ UInt8.ofNat (v / 256 ^ i)

def z (n : Nat) : List UInt8 := List.replicate n 0

/-- The address of the label `i` of the list. -/
def la (i : Nat) : BitVec 64 := BitVec.ofNat 64 (0x1000000 + 0x4000 * i)

/-- The objects, and the two stacks with the arguments above them. -/
def ents : List Ent :=
  [(la 0, 8, w8 1), (la 1, 16, z 16), (la 2, 32, w8 tab0 ++ w8 tab1 ++ w8 tab0 ++ w8 tab1), (la 3, 16, w8 tab0 ++ w8 tab1), (0x2000000, 16, w8 0x2000100 ++ w8 0x2000200),
    (0x2000100, 24, w8 0x2000d00 ++ w8 1 ++ w8 2), (0x2000200, 24, z 16 ++ w8 0x2000300), (0x2000300, 16, w8 0x2000400 ++ w8 0x2000600), (0x2000400, 8, w8 0x2000500),
    (0x2000500, 48, w8 0x2000700 ++ w8 4 ++ w8 0x2000900 ++ w8 0x2000800 ++ w8 4 ++ w8 0x2000a00), (0x2000600, 48, w8 0x2000b00 ++ w8 2048 ++ w8 2 ++ w8 0x2000c00 ++ w8 2048 ++ w8 2),
    (0x2000700, 96, z 96), (0x2000800, 96, z 96), (0x2000900, 24, z 24), (0x2000a00, 1, [1]), (0x2000b00, 48, z 48), (0x2000c00, 48, z 48), (0x2000d00, 256, z 256), (0x2000e00, 96, z 96),
    (0x2010000, 13680, z 13680), (0x2013570, 8, w8 2), (0x2020000, 928, z 928), (0x20203a0, 16, w8 0 ++ w8 4)]

/-- With `memcpy`'s GOT slot, which holds `v`. -/
def entsM (v : Nat) : List Ent := (la 9, 8, w8 v) :: ents

theorem lay_ok {v : Nat} : LayOk ((entsM v).map fun e ↦ (e.1, e.2.1)) := by
  have h : LayOk ((la 9, 8) :: ents.map fun e ↦ (e.1, e.2.1)) := by decide +kernel
  exact h

theorem len_ok {v : Nat} : ∀ e ∈ entsM v, e.2.2.length = e.2.1 := by
  have h : ∀ e ∈ ents, e.2.2.length = e.2.1 := by decide +kernel
  intro e he
  rcases List.mem_cons.mp he with rfl | he
  · simp [w8]
  · exact h e he

/-- The memory. -/
@[irreducible] def mem (v : Nat) : DataMem := storeAll {} (entsM v)

/-- A machine at the chunks' closure's entry, and its arguments. -/
def machT (v : Nat) : MachineData := { regs := { rsp := 0x2013568, rdi := 0x2000e00, rsi := 0x2000500, rdx := 0, rcx := 0x2000b00, r8 := 2, r9 := 0x2000c00 }, dmem := mem v }
def argsT : TaskAt := ⟨0x2000e00, 0x2000500, 0x2000700, 0x2000800, 4, 0x2000900, 0x2000a00, true, 0x2000b00, 0x2000c00, 2, 0⟩

/-- A machine at the inner closure's entry, and its arguments. -/
def machS (v : Nat) : MachineData := { regs := { rsp := 0x2020398, rdi := 0x2000e00, rsi := 0x2000500, rdx := 0x2000b00, rcx := 2, r8 := 0x2000c00, r9 := 2 }, dmem := mem v }
def argsS : StageAt := ⟨0x2000e00, 0x2000500, 0x2000700, 0x2000800, 4, 0x2000900, 0x2000b00, 0x2000c00, 2, 0⟩

end

variable {u : Nat}

theorem holdsM {e : Ent} (h : e ∈ entsM u) : ∀ i < e.2.1, (mem u).get? (e.1 + BitVec.ofNat 64 i) = some (e.2.2.getD i 0) := fun i hi ↦ by
  unfold mem
  have hl := len_ok e h
  refine (holdsAt_storeAll (entsM u) {} len_ok lay_ok e h i (by omega)).trans ?_
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  rfl

theorem holds {e : Ent} (h : e ∈ ents) : ∀ i < e.2.1, (mem u).get? (e.1 + BitVec.ofNat 64 i) = some (e.2.2.getD i 0) := holdsM (List.mem_cons_of_mem _ h)

/-- The bytes at `a` are an object's. -/
def sizeC (a : BitVec 64) (n : Nat) : Bool := ents.any fun e ↦ decide (e.1 = a) && decide (n ≤ e.2.1)

theorem mapped_at {a : BitVec 64} {n : Nat} (h : sizeC a n = true) : ∀ q, InRange a n q → ((mem u).get? q).isSome := fun q hq ↦ by
  simp only [sizeC, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨e, he, rfl, hn⟩ := h
  have := holds (u := u) he (q - e.1).toNat (Nat.lt_of_lt_of_le hq hn)
  rw [BarFix.at_off] at this
  rw [this]
  rfl

/-- An object at `a` has the word `v` at the offset `o`. -/
def wordC (a : BitVec 64) (o v : Nat) : Bool := decide (v < 256 ^ 8) &&
  ents.any fun e ↦ decide (e.1 = a) && decide (o + 8 ≤ e.2.1) && (List.range 8).all fun i ↦ decide (e.2.2.getD (o + i) 0 = UInt8.ofNat (v / 256 ^ i))

theorem word_at {a : BitVec 64} (o : Nat) {v : Nat} (h : wordC a o v = true) : WordAt (mem u) (a + BitVec.ofNat 64 o) 8 v := by
  simp only [wordC, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.all_eq_true, List.mem_range] at h
  obtain ⟨hv, e, he, ⟨rfl, ho⟩, hw⟩ := h
  refine wordAt_of_digits hv fun i hi ↦ ?_
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, holds he (o + i) (by omega)]
  exact congrArg some (hw i hi)

theorem word0 {a : BitVec 64} {v : Nat} (h : wordC a 0 v = true) : WordAt (mem u) a 8 v := by
  have := word_at (u := u) 0 h
  rwa [show a + BitVec.ofNat 64 0 = a from BitVec.add_zero a] at this

/-- Zero bytes are zero elements. -/
theorem zeros {a : BitVec 64} (h : (a, 96, z 96) ∈ ents) : F192sAt (mem u) a 4 F0 := fun j hj i hi ↦ by
  rw [holds h _ (by show 24 * j + i < 96; omega)]
  have : ∀ j < 4, ∀ i < 24, (z 96).getD (24 * j + i) 0 = ProverX64V3Clmul.KeccakGkr.RowsSums.f192Byte (F0 j) i := by decide +kernel
  exact congrArg some (this j hj i hi)

theorem flag1 : (mem u).get? (0x2000a00#64) = some 1 := by
  have := holds (u := u) (e := (0x2000a00, 1, [1])) (by simp [ents]) 0 (by decide)
  rwa [show (0x2000a00 : BitVec 64) + BitVec.ofNat 64 0 = 0x2000a00#64 from by decide] at this

theorem scalar0 : ∀ l < 3, WordAt (mem u) (0x2000900#64 + BitVec.ofNat 64 (8 * l)) 8 (limb (F0 0) l).toNat := fun l hl ↦ by
  have h : ∀ l < 3, wordC (0x2000900#64) (8 * l) (limb (F0 0) l).toNat = true := by decide +kernel
  exact word_at _ (h l hl)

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
theorem addr_t4 : addrOf tab4L = la 2 := addr_label (by decide +kernel) (by decide +kernel)
theorem addr_t2 : addrOf tab2L = la 3 := addr_label (by decide +kernel) (by decide +kernel)
theorem addr_got : gotAddr "memcpy" = la 9 := addr_label (l := gotLabel "memcpy") (by decide +kernel) (by decide +kernel)

/-- The GOT slots are below the job's data. -/
theorem got_low {q : BitVec 64} (h : HeapGot q) : q.toNat < 0x2000000 := by
  obtain ⟨l, hl, -, hq⟩ := h
  have hc : ∀ l ∈ runtimeSyms, gotLabel l ∈ labels ∧ idxAddr labels (gotLabel l) + 8 ≤ 0x2000000 := by decide +kernel
  obtain ⟨h1, h2⟩ := hc l hl
  have e : gotAddr l = BitVec.ofNat 64 (idxAddr labels (gotLabel l)) := place_data bytes_ok count_ok own_ok apart_ok h1
  have e' : (gotAddr l).toNat = idxAddr labels (gotLabel l) := by rw [e, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have := (Sym.inRange_iff (by rw [e']; omega)).1 hq
  omega

theorem consts1 : ConstsAt (mem u) where
  tab4 := by
    rw [addr_t4]
    have h : ∀ i < 4, wordC (la 2) (8 * i) (if i % 2 = 0 then tab0 else tab1) = true := by decide +kernel
    exact fun i hi ↦ word_at _ (h i hi)
  tab2 := by
    rw [addr_t2]
    have h : ∀ i < 2, wordC (la 3) (8 * i) (if i % 2 = 0 then tab0 else tab1) = true := by decide +kernel
    exact fun i hi ↦ word_at _ (h i hi)
  one := by rw [addr_one]; exact word0 (by decide +kernel)
  align := by rw [addr_t4, addr_t2]; decide
  noWrap := by rw [addr_t4, addr_t2, addr_one]; unfold NoWrap; decide

/-- `memcpy`'s address. -/
noncomputable def vM : Nat := (Kraken.label! "memcpy").toBitVec.toNat

theorem got1 : WordAt (mem vM) (gotAddr "memcpy") 8 (Kraken.label! "memcpy").toBitVec.toNat := by
  rw [addr_got, show (Kraken.label! "memcpy").toBitVec.toNat = vM from rfl]
  have hv : vM < 256 ^ 8 := by
    have : vM < 2 ^ 64 := by unfold vM; exact BitVec.isLt _
    exact this
  refine wordAt_of_digits hv fun i hi ↦ ?_
  rw [holdsM (e := (la 9, 8, w8 vM)) List.mem_cons_self i hi]
  simp [w8, hi]

def objs1 : List (BitVec 64 × Nat) :=
  [(0x2000000, 16), (0x2000100, 24), (0x2000200, 24), (0x2000300, 16), (0x2000400, 8), (0x2000500, 48), (0x2000600, 48), (0x2000900, 24), (0x2000a00, 1), (0x2000700, 96), (0x2000800, 96),
    (la 1, 16), (la 2, 32), (la 3, 16), (la 0, 8)]

theorem objs_eq : E1.objs = objs1 := by
  unfold FoldEnv.objs
  rw [addr_idx, addr_one, addr_t4, addr_t2]
  rfl

theorem in1 : FoldIn E1 F0 F0 (F0 0) (mem u) where
  data := ⟨word0 (a := 0x2000000) (by decide +kernel), word_at (a := 0x2000000) 8 (by decide +kernel)⟩
  view := ⟨word0 (a := 0x2000100) (by decide +kernel), word_at (a := 0x2000100) 8 (by decide +kernel), word_at (a := 0x2000100) 16 (by decide +kernel)⟩
  clo := word_at (a := 0x2000200) 16 (by decide +kernel)
  pair := ⟨word0 (a := 0x2000300) (by decide +kernel), word_at (a := 0x2000300) 8 (by decide +kernel)⟩
  ec := word0 (a := 0x2000400) (by decide +kernel)
  cks := ⟨word0 (a := 0x2000600) (by decide +kernel), word_at (a := 0x2000600) 8 (by decide +kernel), word_at (a := 0x2000600) 16 (by decide +kernel),
    word_at (a := 0x2000600) 24 (by decide +kernel), word_at (a := 0x2000600) 32 (by decide +kernel), word_at (a := 0x2000600) 40 (by decide +kernel)⟩
  env := ⟨word0 (a := 0x2000500) (by decide +kernel), word_at (a := 0x2000500) 8 (by decide +kernel), word_at (a := 0x2000500) 16 (by decide +kernel),
    word_at (a := 0x2000500) 24 (by decide +kernel), word_at (a := 0x2000500) 32 (by decide +kernel), word_at (a := 0x2000500) 40 (by decide +kernel)⟩
  scalar := scalar0
  flag := flag1
  f := zeros (a := 0x2000700) (by simp [ents])
  b := zeros (a := 0x2000800) (by simp [ents])
  consts := consts1
  idx := by rw [addr_idx]; exact word_at (a := la 1) 8 (by decide +kernel)
  noWrap := by
    rw [objs_eq]
    unfold NoWrap
    decide +kernel
  noWrapO := by unfold NoWrap; decide
  align := by decide
  slotsEnd := by unfold NoWrap; decide
  empty w hw := by
    have h : WordAt (mem u) (E1.slot w) 8 0 := by
      have hc : ∀ w < 2, wordC (0x2000d00#64) (128 * w) 0 = true := by decide +kernel
      exact word_at _ (hc w hw)
    unfold full
    rw [h.2]
    decide

/-- What the job writes. -/
def outs1 : List (BitVec 64 × Nat) := [(0x2000b00, 48), (0x2000c00, 48), (0x2000d00, 256)]

/-- It is off the GOT slots and off what the job reads. -/
theorem out_off {q : BitVec 64} (h : InRegions outs1 q) : InRegions (objs1 ++ outs1) q ∧ ¬ HeapGot q ∧ ¬ InRegions E1.objs q := by
  obtain ⟨p, hp, hq⟩ := id h
  refine ⟨⟨p, List.mem_append_right _ hp, hq⟩, fun hg ↦ ?_, by rw [objs_eq]; exact apart_of (by decide +kernel) h⟩
  have h1 := got_low hg
  have hc : ∀ p ∈ outs1, p.1.toNat + p.2 ≤ 2 ^ 64 ∧ 0x2000000 ≤ p.1.toNat := by decide
  have := (Sym.inRange_iff (hc p hp).1).1 hq
  have := (hc p hp).2
  omega

theorem slot_in {w : Nat} (hw : w < E1.T) {q : BitVec 64} (hq : E1.slotV w q) : InRegions [((0x2000d00 : BitVec 64), 256)] q := by
  have hw : w < 2 := hw
  have e : (E1.slot w).toNat = 0x2000d00 + 128 * w := KeccakGkr.toNat_add_of_lt (a := 0x2000d00#64) (by show 0x2000d00 + 128 * w < 2 ^ 64; omega)
  have h1 := (Sym.inRange_iff (x := E1.slot w) (n := 104) (by rw [e]; omega)).1 hq
  refine ⟨_, List.mem_cons_self, (Sym.inRange_iff (by decide)).2 ?_⟩
  have e' : (0x2000d00 : BitVec 64).toNat = 0x2000d00 := by decide
  dsimp only
  omega

theorem places1 : FoldPlaces E1 (InRegions (objs1 ++ outs1)) where
  read q hq := by
    rw [objs_eq] at hq
    obtain ⟨p, h, h'⟩ := hq
    exact ⟨p, List.mem_append_left _ h, h'⟩
  slot w hw q hq := by
    obtain ⟨p, hp, hq⟩ := slot_in hw hq
    exact out_off ⟨p, by rw [List.mem_singleton.mp hp]; decide, hq⟩
  buf h q hq := by
    have h1 : InRegions [((0x2000b00 : BitVec 64), 48), (0x2000c00, 48)] q := by
      cases h
      · exact ⟨_, List.mem_cons_self, hq⟩
      · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hq⟩
    obtain ⟨p, hp, hq'⟩ := id h1
    have h2 := out_off (q := q) ⟨p, by revert p; simp [outs1], hq'⟩
    exact ⟨h2.1, h2.2.1, h2.2.2, fun w hw hv ↦ apart_of (by decide +kernel) h1 (slot_in hw hv)⟩
  apart q h1 h2 := apart_of (A := [((0x2000b00 : BitVec 64), 48)]) (B := [((0x2000c00 : BitVec 64), 48)]) (by decide +kernel) ⟨_, List.mem_cons_self, h1⟩ ⟨_, List.mem_cons_self, h2⟩

/-- The closures' outputs. -/
def outsC : List (BitVec 64 × Nat) := [(0x2000b00, 48), (0x2000c00, 48), (0x2000e00, 96)]

/-- What they read, besides their arguments on the stack. -/
def readsC : List (BitVec 64 × Nat) := [(0x2000500, 48), (0x2000900, 24), (0x2000a00, 1), (0x2000700, 96), (0x2000800, 96), (la 2, 32), (la 3, 16), (la 0, 8), (la 9, 8)]

theorem apart1 : ∀ q, (InRange (0x2000b00#64) 48 q → ¬ InRange (0x2000c00#64) 48 q ∧ ¬ InRange (0x2000e00#64) 96 q) ∧ (InRange (0x2000c00#64) 48 q → ¬ InRange (0x2000e00#64) 96 q) := by
  have a : ∀ {x y : BitVec 64} {n n' : Nat} {q : BitVec 64}, apartB [(x, n)] [(y, n')] = true → InRange x n q → ¬ InRange y n' q := fun h h1 h2 ↦
    apart_of h ⟨_, List.mem_cons_self, h1⟩ ⟨_, List.mem_cons_self, h2⟩
  exact fun q ↦ ⟨fun h ↦ ⟨a (by decide +kernel) h, a (by decide +kernel) h⟩, a (by decide +kernel)⟩

theorem mem_in {l : List (BitVec 64 × Nat)} {a : BitVec 64} {n : Nat} {q : BitVec 64} (hq : InRange a n q) (h : (a, n) ∈ l) : InRegions l q := ⟨_, h, hq⟩

theorem task1 : TaskPre argsT F0 F0 (F0 0) taskStack (machT vM) := by
  have hO : ∀ q, argsT.O q → InRegions outsC q := fun q hq ↦ by
    rcases hq with hq | hq | hq
    · exact mem_in (a := 0x2000b00) (n := 48) hq (by decide)
    · exact mem_in (a := 0x2000c00) (n := 48) hq (by decide)
    · exact mem_in (a := 0x2000e00) (n := 96) hq (by decide)
  have hR : ∀ q, argsT.R (machT vM) q → InRegions (readsC ++ [((0x2013570 : BitVec 64), 8)]) q := fun q hq ↦ by
    unfold TaskAt.R StageAt.Consts at hq
    rw [addr_t4, addr_t2, addr_one, addr_got] at hq
    rcases hq with hq | hq | hq | hq | hq | (hq | hq | hq) | hq | hq
    · exact mem_in (a := 0x2000500) (n := 48) hq (by decide)
    · exact mem_in (a := 0x2000900) (n := 24) hq (by decide)
    · exact mem_in (a := 0x2000a00) (n := 1) hq (by decide)
    · exact mem_in (a := 0x2000700) (n := 96) hq (by decide)
    · exact mem_in (a := 0x2000800) (n := 96) hq (by decide)
    · exact mem_in hq (by decide)
    · exact mem_in hq (by decide)
    · exact mem_in hq (by decide)
    · exact mem_in hq (by decide)
    · exact mem_in (a := 0x2013570) (n := 8) hq (by decide)
  have hS : ∀ q, scratchRet (machT vM) taskStack q → InRegions [((0x2010000 : BitVec 64), 13680)] q := fun q hq ↦ ⟨_, List.mem_cons_self, hq⟩
  exact {
    rdi := rfl, rsi := rfl, rdx := rfl, rcx := rfl, r8 := rfl, r9 := rfl
    len := word0 (a := 0x2013570) (by decide +kernel)
    le := by decide, pos := by decide
    env := in1.env, scalar := scalar0, flag := flag1, f := zeros (a := 0x2000700) (by simp [ents]), b := zeros (a := 0x2000800) (by simp [ents]), consts := consts1, got := got1
    noWrap := by rw [addr_got]; unfold NoWrap; decide
    noWrapO := by unfold NoWrap; decide
    align := by decide
    mapped := fun q hq ↦ by
      rcases hq with hq | hq | hq
      · exact mapped_at (a := 0x2000b00) (n := 48) (by decide +kernel) q hq
      · exact mapped_at (a := 0x2000c00) (n := 48) (by decide +kernel) q hq
      · exact mapped_at (a := 0x2000e00) (n := 96) (by decide +kernel) q hq
    stack := ⟨by decide, by decide, fun i hi ↦ mapped_at (a := 0x2010000) (n := 13680) (by decide +kernel) _ (inRange_ofNat hi (by decide))⟩
    rule := .of (by decide) rfl
    apart := apart1
    offR := fun q hq ↦ ⟨fun h ↦ apart_of (by decide +kernel) (hO q hq) (hR q h), fun h ↦ apart_of (by decide +kernel) (hO q hq) (hS q h)⟩
    readOff := fun q hq h ↦ apart_of (by decide +kernel) (hR q hq) (hS q h) }

theorem stage1 : StagePre argsS F0 F0 (F0 0) (machS vM) := by
  have hO : ∀ q, argsS.O q → InRegions outsC q := fun q hq ↦ by
    rcases hq with hq | hq | hq
    · exact mem_in (a := 0x2000b00) (n := 48) hq (by decide)
    · exact mem_in (a := 0x2000c00) (n := 48) hq (by decide)
    · exact mem_in (a := 0x2000e00) (n := 96) hq (by decide)
  have hR : ∀ q, argsS.R (machS vM) q → InRegions (((0x2000500 : BitVec 64), 40) :: readsC ++ [((0x20203a0 : BitVec 64), 16)]) q := fun q hq ↦ by
    unfold StageAt.R StageAt.Consts at hq
    rw [addr_t4, addr_t2, addr_one] at hq
    rcases hq with hq | hq | hq | hq | (hq | hq | hq) | hq
    · exact mem_in (a := 0x2000500) (n := 40) hq (by decide)
    · exact mem_in (a := 0x2000900) (n := 24) hq (by decide)
    · exact mem_in (a := 0x2000700) (n := 96) hq (by decide)
    · exact mem_in (a := 0x2000800) (n := 96) hq (by decide)
    · exact mem_in hq (by decide)
    · exact mem_in hq (by decide)
    · exact mem_in hq (by decide)
    · exact mem_in (a := 0x20203a0) (n := 16) hq (by decide)
  have hS : ∀ q, scratchRet (machS vM) stageStack q → InRegions [((0x2020000 : BitVec 64), 928)] q := fun q hq ↦ ⟨_, List.mem_cons_self, hq⟩
  exact {
    rdi := rfl, rsi := rfl, rdx := rfl, rcx := rfl, r8 := rfl, r9 := rfl
    start := word0 (a := 0x20203a0) (by decide +kernel)
    stop := word_at (a := 0x20203a0) 8 (by decide +kernel)
    le := by decide, pos := by decide
    env := ⟨in1.env.1, in1.env.2.1, in1.env.2.2.1, in1.env.2.2.2.1, in1.env.2.2.2.2.1⟩
    scalar := scalar0, f := zeros (a := 0x2000700) (by simp [ents]), b := zeros (a := 0x2000800) (by simp [ents]), consts := consts1
    noWrap := by unfold NoWrap; decide
    noWrapO := by unfold NoWrap; decide
    mapped := fun q hq ↦ by
      rcases hq with hq | hq | hq
      · exact mapped_at (a := 0x2000b00) (n := 48) (by decide +kernel) q hq
      · exact mapped_at (a := 0x2000c00) (n := 48) (by decide +kernel) q hq
      · exact mapped_at (a := 0x2000e00) (n := 96) (by decide +kernel) q hq
    stack := ⟨by decide, by decide, fun i hi ↦ mapped_at (a := 0x2020000) (n := 928) (by decide +kernel) _ (inRange_ofNat hi (by decide))⟩
    rule := .of (by decide) rfl
    apart := apart1
    offR := fun q hq ↦ ⟨fun h ↦ apart_of (by decide +kernel) (hO q hq) (hR q h), fun h ↦ apart_of (by decide +kernel) (hO q hq) (hS q h)⟩
    readOff := fun q hq h ↦ apart_of (by decide +kernel) (hR q hq) (hS q h) }

end

public section

/-- **The premises hold together**: one host with the four functions' code, one memory with the job's objects, and machines at the entries of the two closures. -/
theorem fold_sat : ∃ (h : Host) (k kt kb ka : Nat) (E : FoldEnv) (F G : ℕ → F192) (r : F192) (B : BitVec 64 → Prop) (d : DataMem) (A : TaskAt) (A' : StageAt) (m m' : MachineData),
    @Placed h WhirAccumulateMsgChunksClosure1.code k ∧ @Placed h FoldAndMsgLsbClosure0.code kt ∧ @Placed h Closure0Closure02.code kb ∧ @Placed h WhirAdjacentDots.code ka ∧
      @FoldIn (@instLabelsOfHost h) E F G r d ∧ @FoldPlaces (@instLabelsOfHost h) E B ∧ 0 < tasksN E.half ∧ 2 ≤ E.T ∧ A.stream = true ∧ m.dmem = d ∧ m'.dmem = d ∧
        @TaskPre (@instLabelsOfHost h) A F G r taskStack m ∧ @StagePre (@instLabelsOfHost h) A' F G r m' := by
  obtain ⟨k, hk⟩ := place_placed bytes_ok count_ok own_ok apart_ok (f := fnJ) (by simp [fns])
  obtain ⟨kt, hkt⟩ := place_placed bytes_ok count_ok own_ok apart_ok (f := fnT) (by simp [fns])
  obtain ⟨kb, hkb⟩ := place_placed bytes_ok count_ok own_ok apart_ok (f := fnB) (by simp [fns])
  obtain ⟨ka, hka⟩ := place_placed bytes_ok count_ok own_ok apart_ok (f := fnA) (by simp [fns])
  exact ⟨host, k, kt, kb, ka, E1, F0, F0, F0 0, _, mem vM, argsT, argsS, machT vM, machS vM, hk, hkt, hkb, hka, in1, places1, by decide, by decide, rfl, rfl, rfl, task1, stage1⟩

#guard_axioms fold_sat

end

end ProverX64V3Clmul.Whir.FoldMsg.Job.Sat
