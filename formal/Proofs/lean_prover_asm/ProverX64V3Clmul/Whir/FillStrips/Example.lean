module

public import ProverX64V3Clmul.Whir.FillStrips.Contract
public import ProverAsm.Witness.TranscriptTier
public import ProverAsm.Commit.X64.TwiddleSpec
public import ProverX64V3Clmul.Whir.ExampleLabels

/-!
# The first pass of the sparse transposed transform: a state with the precondition

A domain of `2^10` positions: one window, one row, one replica, and one nonzero, the value `1` at position `3`. The premise of the contract's claims (`ClaimPre`)
holds of the state `exM`, whose memory is a list of segments that do not meet.
-/

namespace ProverX64V3Clmul.Whir.FillStrips

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks
open ProverX64V3Clmul.Whir.SumStrips (tab32)
open ProverAsm.Witness.TranscriptTier (storeAll segsOk holdsAt_storeAll wordAt8 mapped_of)
open ProverAsm.Statement.Commit (NttAt nttEvals nttTables)
open LeanVM.Protocol.KeccakHash (wordBytes)

@[expose] public section

/-- The labels: the constants from `0x1000`, the runtime's GOT slots from `0x2000`, every other label at `0x1800`. -/
def exLab (l : Label) : Int64 :=
  if l = ".LCPI688_0" then 0x1000 else if l = ".LCPI688_6" then 0x1020 else if l = ".LCPI688_1" then 0x1040 else if l = ".LCPI688_2" then 0x1048 else
  if l = ".LCPI688_3" then 0x1050 else if l = ".LCPI688_4" then 0x1058 else if l = ".LCPI688_5" then 0x1060 else
  if l ∈ runtimeSyms.map gotLabel then Int64.ofNat (0x2000 + 8 * (runtimeSyms.map gotLabel).idxOf l) else 0x1800

/-- The labels that the proofs read. -/
def exNeeded : List Label := [".LCPI688_0", ".LCPI688_6"] ++ consts.map (·.1) ++ runtimeSyms.map gotLabel

def exAt : FillAt where
  env := 0x10000
  winP := 0x10050
  occV := 0x10100
  nzV := 0x10120
  lwP := 0x10058
  ntt := 0x10140
  ldP := 0x10060
  rowsP := 0x10068
  stripP := 0x10070
  stageP := 0x10078
  keepP := 0x10080
  occB := 0x10200
  nzB := 0x10210
  ev := 0x20000
  tb := 0x30000
  stage := 0x40000

def exD : FillData := ⟨0, 0, #[true], [(3, 1)]⟩

/-- The words: the environment, the numbers, the two vectors, the twiddles' table, and the worker's number. -/
def exWords : List (Nat × Nat) :=
  [(0x10000, 0x10050), (0x10008, 0x10100), (0x10010, 0x10120), (0x10018, 0x10058), (0x10020, 0x10140), (0x10028, 0x10060), (0x10030, 0x10068),
    (0x10038, 0x10070), (0x10040, 0x10078), (0x10048, 0x10080), (0x10050, 1024), (0x10058, 10), (0x10060, 10), (0x10068, 1), (0x10070, 16), (0x10078, 0x40000),
    (0x10080, 1024), (0x10100, 1), (0x10108, 0x10200), (0x10110, 1), (0x10120, 1), (0x10128, 0x10210), (0x10130, 1), (0x10140, 55), (0x10148, 0x20000),
    (0x10150, 55), (0x10158, 10), (0x10160, 0x30000), (0x10168, 10), (0x11000, 0), (0x1040, 4), (0x1048, 8), (0x1050, 12), (0x1058, 63), (0x1060, 16)]

/-- `n` zero bytes. -/
@[irreducible] def zeros (n : Nat) : List UInt8 := List.replicate n 0

/-- The constants, the buffers and the stack. -/
def exBufs : List (BitVec 64 × List UInt8) :=
  [(0x1000, lanes), (0x1020, tab32), (0x10200, [1]), (0x10210, nzBytes exD), (0x20000, (nttEvals 10).flatMap K.toBytes),
    (0x30000, (nttTables 10).flatMap K.toBytes), (0x40000, zeros 24576), (0x6FFEFFF8, zeros 65544)]

def exSegs : List (BitVec 64 × List UInt8) :=
  (exWords.map fun q ↦ (BitVec.ofNat 64 q.1, wordBytes q.2.toUInt64)) ++ ((List.range 13).map fun i ↦ (BitVec.ofNat 64 (0x2000 + 8 * i), wordBytes 0x1800)) ++ exBufs

/-- The machine at the claim's entry, with `2^16` bytes of stack. -/
def exM : MachineData where
  regs := { rsp := 0x6FFFFFF8, rdi := 0x10000, rsi := 0, rdx := 1 }
  dmem := storeAll ∅ exSegs
  fsBase := 0

end

public section

set_option maxRecDepth 100000


theorem zeros_len (n : Nat) : (zeros n).length = n := by unfold zeros; exact List.length_replicate

theorem flat_len {α β : Type} {f : α → List β} {n : Nat} (hf : ∀ a, (f a).length = n) : ∀ l : List α, (l.flatMap f).length = n * l.length
  | [] => by simp
  | a :: l => by rw [List.flatMap_cons, List.length_append, hf, flat_len hf l, List.length_cons, Nat.mul_succ, Nat.add_comm]

theorem key {a : BitVec 64} {n m : Nat} {bs : List UInt8} {l : List (BitVec 64 × List UInt8)} {l' : List (Nat × Nat)} (h1 : a.toNat = n) (h2 : bs.length = m)
    (h : l.map (fun s ↦ (s.1.toNat, s.2.length)) = l') : ((a, bs) :: l).map (fun s ↦ (s.1.toNat, s.2.length)) = (n, m) :: l' := by
  rw [List.map_cons, h1, h2, h]
theorem lanes_len : lanes.length = 32 := by decide
theorem tab_len : tab32.length = 32 := by decide
theorem nz_len : (nzBytes exD).length = 32 := by decide +kernel
theorem evals_len : ((nttEvals 10).flatMap K.toBytes).length = 440 := by
    rw [flat_len (n := 8) (fun a ↦ by simp [K.toBytes, NativeRustc.length_wordBytes]), show (nttEvals 10).length = 55 by decide +kernel]
theorem tables_len : ((nttTables 10).flatMap K.toBytes).length = 61440 := by
    rw [flat_len (n := 8) (fun a ↦ by simp [K.toBytes, NativeRustc.length_wordBytes]), show (nttTables 10).length = 7680 by decide +kernel]
theorem exBufs_len : exBufs.map (fun s ↦ (s.1.toNat, s.2.length)) = [(0x1000, 32), (0x1020, 32), (0x10200, 1), (0x10210, 32), (0x20000, 440), (0x30000, 61440), (0x40000, 24576), (0x6FFEFFF8, 65544)] := by
  unfold exBufs
  exact key rfl lanes_len (key rfl tab_len (key rfl rfl (key rfl nz_len (key rfl evals_len (key rfl tables_len (key rfl (zeros_len _) (key rfl (zeros_len _) rfl)))))))
theorem exSegs_len : exSegs.map (fun s ↦ (s.1.toNat, s.2.length)) = exWords.map (fun q ↦ (q.1, 8)) ++ (List.range 13).map (fun i ↦ (0x2000 + 8 * i, 8)) ++
    [(0x1000, 32), (0x1020, 32), (0x10200, 1), (0x10210, 32), (0x20000, 440), (0x30000, 61440), (0x40000, 24576), (0x6FFEFFF8, 65544)] := by
  rw [exSegs, List.map_append, List.map_append]
  refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) exBufs_len
  · · rw [List.map_map]
      refine List.map_congr_left fun q hq ↦ Prod.ext (Nat.mod_eq_of_lt ?_) (NativeRustc.length_wordBytes _)
      exact (by decide : ∀ q ∈ exWords, q.1 < 2 ^ 64) q hq
  · · rw [List.map_map]
      refine List.map_congr_left fun i hi ↦ Prod.ext (Nat.mod_eq_of_lt ?_) (NativeRustc.length_wordBytes _)
      have := List.mem_range.mp hi; omega

theorem exSegs_ok : segsOk (exSegs.map fun s ↦ (s.1.toNat, s.2.length)) = true := by
  rw [exSegs_len]; decide +kernel

theorem ex_holds {a : BitVec 64} {bs : List UInt8} (h : (a, bs) ∈ exSegs) : BytesAt exM.dmem a bs := holdsAt_storeAll ∅ exSegs exSegs_ok _ h

theorem ex_word {a v : Nat} (h : (a, v) ∈ exWords) : WordAt exM.dmem (BitVec.ofNat 64 a) 8 v := by
  have h1 := wordAt8 (ex_holds (a := BitVec.ofNat 64 a) (bs := wordBytes v.toUInt64)
    (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨(a, v), h, rfl⟩))))
  rwa [show v.toUInt64.toNat = v from Nat.mod_eq_of_lt ((by decide : ∀ q ∈ exWords, q.2 < 2 ^ 64) _ h)] at h1

theorem ex_big {a : BitVec 64} {bs : List UInt8} (h : (a, bs) ∈ exBufs) : BytesAt exM.dmem a bs := ex_holds (List.mem_append_right _ h)

theorem ex_bytes {a v : Nat} (h : (a, v) ∈ exWords) : BytesAt exM.dmem (BitVec.ofNat 64 a) (wordBytes v.toUInt64) :=
  ex_holds (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨(a, v), h, rfl⟩)))

theorem low {a : BitVec 64} {n : Nat} {p : BitVec 64} (h : a.toNat + n ≤ 0x40000) (hp : InRange a n p) : p.toNat < 0x40000 := by
  have := (NativeRustcX64.Sym.inRange_iff (show a.toNat + n ≤ 2 ^ 64 by omega)).mp hp
  omega

theorem exD_first : exD.first 0 = 0 ∧ exD.first 1 = 1 := by decide

/-- What the claim reads lies below `stage`. -/
theorem ex_rd [Host] (hl : LabelsAt exLab exNeeded) : ∀ p, fillRd exAt exD p → p.toNat < 0x40000 := fun p hp ↦ by
    rcases hp with hp | ⟨a, ha, hp⟩ | ⟨a, ha, hp⟩ | hp | hp | hp | hp | hp | hp | hp | ⟨c, hc, hp⟩
    · exact low (by decide) hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact low (by decide) hp
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl <;> exact low (by decide) hp
    · exact low (by decide) hp
    · exact low (by decide) hp
    · exact low (by decide) hp
    · exact low (by decide +kernel) hp
    · exact low (by decide) hp
    · rw [hl.addrOf (l := ".LCPI688_0") (by decide +kernel)] at hp
      exact low (by decide +kernel) hp
    · rw [hl.addrOf (l := ".LCPI688_6") (by decide +kernel)] at hp
      exact low (by decide +kernel) hp
    · have h := (by decide +kernel : ∀ c ∈ consts, (exLab c.1).toBitVec.toNat + 8 ≤ 0x40000) c hc
      rw [← hl.addrOf ((by decide +kernel : ∀ c ∈ consts, c.1 ∈ exNeeded) c hc)] at h
      exact low h hp

/-- `stage`. -/
theorem ex_stage : ∀ p, InRange exAt.stage (24 * 2 ^ exD.dim) p → 0x40000 ≤ p.toNat ∧ p.toNat < 0x46000 := fun p hp ↦ by
    have e : 24 * 2 ^ exD.dim = 24576 := by decide
    have e' : exAt.stage.toNat = 0x40000 := by decide
    rw [e] at hp
    have := (NativeRustcX64.Sym.inRange_iff (show exAt.stage.toNat + 24576 ≤ 2 ^ 64 from by rw [e']; decide)).mp hp
    rw [e'] at this; omega

/-- The GOT lies below `stage`. -/
theorem ex_got [Host] (hl : LabelsAt exLab exNeeded) : ∀ p, HeapGot p → p.toNat < 0x40000 := fun p ⟨l, hL, _, hp⟩ ↦ by
    have h := (by decide +kernel : ∀ l ∈ runtimeSyms, (exLab (gotLabel l)).toBitVec.toNat + 8 ≤ 0x40000) l hL
    rw [← hl.gotAddr (List.mem_append_right _ (List.mem_map_of_mem hL))] at h
    exact low h hp

theorem ex_words : ∀ a ∈ [exAt.winP, exAt.lwP, exAt.ldP, exAt.rowsP, exAt.stripP, exAt.stageP, exAt.keepP], NoWrap a 8 := fun a ha ↦ by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (unfold NoWrap; decide)

theorem ex_vecs : ∀ a ∈ [exAt.occV, exAt.nzV], NoWrap a 24 := fun a ha ↦ by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> (unfold NoWrap; decide)

theorem ex_inv [Host] (hl : LabelsAt exLab exNeeded) : FillInv exAt exD exM.dmem := by
  have hn1 := (by decide +kernel : (nttEvals 10).length = 55)
  have hcN : ∀ c ∈ consts, NoWrap (addrOf c.1) 8 := fun c hc ↦ by
    rw [hl.addrOf ((by decide +kernel : ∀ c ∈ consts, c.1 ∈ exNeeded) c hc)]
    unfold NoWrap
    exact (by decide +kernel : ∀ c ∈ consts, (exLab c.1).toBitVec.toNat + 8 ≤ 2 ^ 64) c hc
  have hal6 : (addrOf ".LCPI688_6").toNat % tab32.length = 0 := by
    rw [hl.addrOf (l := ".LCPI688_6") (by decide +kernel)]; decide +kernel
  have hal0 : (addrOf ".LCPI688_0").toNat % lanes.length = 0 := by
    rw [hl.addrOf (l := ".LCPI688_0") (by decide +kernel)]; decide +kernel
  refine ⟨⟨by decide, rfl, by decide, by decide, by decide⟩, ⟨by unfold NoWrap; decide +kernel, ex_words, ex_vecs, by unfold NoWrap; decide +kernel,
    by unfold NoWrap; decide +kernel, by unfold NoWrap; decide +kernel, hcN, by decide⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ⟨⟨⟨55, ⟨by decide, ex_bytes (a := 0x10140) (by decide)⟩, ⟨by decide, ex_bytes (a := 0x10148) (by decide)⟩, ⟨by decide +kernel, ?_⟩,
      by decide +kernel, by decide, by decide, by decide⟩, ⟨by unfold NoWrap; decide +kernel, ?_⟩⟩, ⟨10, ⟨by decide, ex_bytes (a := 0x10158) (by decide)⟩,
      ⟨by decide, ex_bytes (a := 0x10160) (by decide)⟩, ⟨by decide, ex_bytes (a := 0x10168) (by decide)⟩, by decide, by decide, by decide, by decide⟩,
      ⟨by unfold NoWrap; decide +kernel, ?_⟩⟩, ⟨?_, hal6⟩, ⟨?_, hal0⟩, ?_⟩, ?_, fun p hp hr ↦ ?_⟩
  · intro i v h
    have hi : i < 10 := by
      have := (List.getElem?_eq_some_iff.mp h).1; exact this
    have e : ∀ i < 10, (0x10000 + 8 * i, ([exAt.winP, exAt.occV, exAt.nzV, exAt.lwP, exAt.ntt, exAt.ldP, exAt.rowsP, exAt.stripP, exAt.stageP, exAt.keepP].getD i 0).toNat) ∈ exWords := by
      decide
    have := ex_word (e i hi)
    rw [List.getD_eq_getElem?_getD, h, Option.getD_some] at this
    rwa [show exAt.env + BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 (0x10000 + 8 * i) by rw [BitVec.ofNat_add]; rfl]
  · intro q hq
    have h := (by decide : ∀ q ∈ [(exAt.winP, 1024), (exAt.lwP, 10), (exAt.ldP, exD.dim), (exAt.rowsP, 2 ^ exD.k), (exAt.stripP, 16), (exAt.stageP, exAt.stage.toNat),
      (exAt.keepP, 2 ^ exD.k * 1024)], (q.1.toNat, q.2) ∈ exWords) q hq
    have := ex_word h
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  · intro q hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    have three : ∀ {a : Nat} {x y z : Nat}, (a, x) ∈ exWords → (a + 8, y) ∈ exWords → (a + 16, z) ∈ exWords → Mapped exM.dmem (BitVec.ofNat 64 a) 24 := fun {a x y z} h1 h2 h3 i hi ↦ by
      have m1 := (ex_word h1).1; have m2 := (ex_word h2).1; have m3 := (ex_word h3).1
      by_cases c1 : i < 8
      · exact m1 i c1
      · by_cases c2 : i < 16
        · have := m2 (i - 8) (by omega)
          rwa [← BitVec.ofNat_add, show a + 8 + (i - 8) = a + i by omega, BitVec.ofNat_add] at this
        · have := m3 (i - 16) (by omega)
          rwa [← BitVec.ofNat_add, show a + 16 + (i - 16) = a + i by omega, BitVec.ofNat_add] at this
    rcases hq with rfl | rfl
    · exact ⟨three (a := 0x10100) (x := 1) (y := 0x10200) (z := 1) (by decide) (by decide) (by decide), ex_word (a := 0x10108) (by decide), ex_word (a := 0x10110) (by decide)⟩
    · exact ⟨three (a := 0x10120) (x := 1) (y := 0x10210) (z := 1) (by decide) (by decide) (by decide), ex_word (a := 0x10128) (by decide), ex_word (a := 0x10130) (by decide)⟩
  · exact ex_big (bs := [1]) (by simp [exBufs, exAt])
  · exact ex_big (by simp [exBufs, exAt])
  · show BytesAt _ _ (wordBytes (nttEvals 10).length.toUInt64)
    rw [hn1]; exact ex_bytes (a := 0x10150) (v := 55) (by decide)
  · exact ex_big (by rw [show exD.dim = 10 from rfl]; simp [exBufs, exAt])
  · exact ex_big (by rw [show exD.dim = 10 from rfl]; simp [exBufs, exAt])
  · rw [hl.addrOf (l := ".LCPI688_6") (by decide +kernel), show (exLab ".LCPI688_6").toBitVec = 0x1020 by decide +kernel]
    exact ex_big (by simp [exBufs])
  · rw [hl.addrOf (l := ".LCPI688_0") (by decide +kernel), show (exLab ".LCPI688_0").toBitVec = 0x1000 by decide +kernel]
    exact ex_big (by simp [exBufs])
  · intro c hc
    have h := (by decide +kernel : ∀ c ∈ consts, ((exLab c.1).toBitVec.toNat, c.2.toNat) ∈ exWords) c hc
    rw [hl.addrOf ((by decide +kernel : ∀ c ∈ consts, c.1 ∈ exNeeded) c hc)]
    have := ex_bytes h
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, show c.2.toNat.toUInt64 = c.2 from UInt64.ofNat_toNat] at this
  · exact mapped_of (bs := zeros 24576) (ex_big (by simp [exBufs, exAt])) (by rw [zeros_len]; decide)
  · have := ex_rd hl p hr
    have := ex_stage p hp
    omega

/-- **The precondition holds in a state.** -/
theorem fillStrips_example [Host] (hl : LabelsAt exLab exNeeded) (vt : BitVec 64) (entry : Int64) : ClaimOf 1 exD.wins ⟨0, 1, 0⟩ ∧
    ClaimPre 65536 ⟨exAt.env, vt, exD.wins, entry⟩ 0x11000
      (fun d ↦ FillInv exAt exD d ∧ GotApart exAt.stage (24 * 2 ^ exD.dim))
      (fun q ↦ fillBytes exAt exD q ∨ HeapGot q) (fun _ _ ↦ True) ⟨0, 1, 0⟩ exM := by
  have hJ : ∀ p, fillBytes exAt exD p ∨ HeapGot p → p.toNat < 0x46000 := fun p hJ ↦ by
    rcases hJ with (hJ | hJ) | hJ
    · have := ex_rd hl p hJ; omega
    · exact (ex_stage p hJ).2
    · have := ex_got hl p hJ; omega
  refine ⟨⟨show 0 < 1 by decide, show 1 ≤ 1 by decide, show 0 < 1 by decide⟩, rfl, rfl, rfl, ⟨by decide, by decide, ?_⟩, by decide, fun p hp h ↦ ?_,
    ex_word (a := 0x11000) (by decide), ⟨ex_inv hl, ?_⟩, trivial, rfl⟩
  · show Mapped exM.dmem (0x6FFFFFF8 - 65536#64) 65544
    rw [show (0x6FFFFFF8 - 65536#64 : BitVec 64) = 0x6FFEFFF8 by decide]
    exact mapped_of (bs := zeros 65544) (ex_big (by simp [exBufs])) (by rw [zeros_len])
  · have h1 := hJ p h
    have h0 : (rspOf exM - BitVec.ofNat 64 65536).toNat = 0x6FFEFFF8 := by decide
    have hN : NoWrap (rspOf exM - BitVec.ofNat 64 65536) (65536 + 8) := by unfold NoWrap; omega
    have h2 := (NativeRustcX64.Sym.inRange_iff hN).mp hp
    omega
  · intro l hL i hi hq
    have h1 := ex_stage _ hq
    have h2 := (by decide +kernel : ∀ l ∈ runtimeSyms, ∀ i < 8, ((exLab (gotLabel l)).toBitVec + BitVec.ofNat 64 i).toNat < 0x40000) l hL i hi
    rw [← hl.gotAddr (List.mem_append_right _ (List.mem_map_of_mem hL))] at h2
    omega

#guard_axioms fillStrips_example

end

end ProverX64V3Clmul.Whir.FillStrips
