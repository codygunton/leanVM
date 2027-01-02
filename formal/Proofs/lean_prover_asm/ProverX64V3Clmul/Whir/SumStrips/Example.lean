module

public import ProverX64V3Clmul.Whir.SumStrips.Contract
public import ProverAsm.Witness.TranscriptTier
public import ProverAsm.Witness.Commit
public import ProverX64V3Clmul.Whir.ExampleLabels

/-!
# The sparse transform's second pass: a state with the precondition

Two rows, two replicas with one step each, three of the four windows marked, and a pool of two threads: worker `w` has the strips `32 w` to `32 w + 32` and a stack of
its own. The premises of the contract's claims (`ClaimOf`, `ClaimPre`, `GotSeen`) hold of both, in memories that differ only in the cell with the worker's number.
-/

namespace ProverX64V3Clmul.Whir.SumStrips

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime LeanVM.Parameters
open ProverX64V3Clmul.Whir.Chunks ProverX64V3Clmul.Whir.InducePacked
open ProverAsm.Witness.TranscriptTier (storeAll segsOk holdsAt_storeAll wordAt8 mapped_of)
open LeanVM.Protocol.KeccakHash (wordBytes)

@[expose] public section

/-- The labels: the constants from `0x1000`, the runtime's GOT slots from `0x2000`, every other label at `0x1800`. -/
def exLab (l : Label) : Int64 :=
  if l = ".LCPI695_0" then 0x1000 else if l = ".LCPI689_0" then 0x1020 else if l = ".LCPI689_1" then 0x1040 else if l = ".LCPI689_2" then 0x1060 else
  if l ∈ runtimeSyms.map gotLabel then Int64.ofNat (0x2000 + 8 * (runtimeSyms.map gotLabel).idxOf l) else 0x1800

/-- The labels that the proofs read. -/
def exNeeded : List Label := [".LCPI695_0", ".LCPI689_0", ".LCPI689_1", ".LCPI689_2"] ++ runtimeSyms ++ runtimeSyms.map gotLabel

def exAt : SumAt where
  env := 0x10000
  rowsP := 0x10050
  stripP := 0x10058
  occV := 0x10100
  stageV := 0x10120
  keepP := 0x10060
  kP := 0x10068
  lay := 0x10140
  repP := 0x10070
  keptP := 0x10078
  winP := 0x10080
  kl := 0x10088
  planV := 0x10160
  endsV := 0x10180
  occB := 0x10200
  stageB := 0x40000
  planB := 0x10210
  endsB := 0x10240
  kept := 0x60000

def exD : SumData := ⟨1, 1, #[true, true, false, true], Array.replicate 4096 0, [[[(0, 1)]], [[(0, 1)]]]⟩

/-- The words: the environment, the numbers, the vectors, the steps' ends. -/
def exWords : List (Nat × Nat) :=
  [(0x10000, 0x10050), (0x10008, 0x10058), (0x10010, 0x10100), (0x10018, 0x10120), (0x10020, 0x10060), (0x10028, 0x10068), (0x10030, 0x10140),
    (0x10038, 0x10070), (0x10040, 0x10078), (0x10048, 0x10080), (0x10050, 2), (0x10058, 16), (0x10060, 2048), (0x10068, 1), (0x10070, 2), (0x10078, 0x60000),
    (0x10080, 1024), (0x10088, 1), (0x10100, 4), (0x10108, 0x10200), (0x10110, 4), (0x10120, 4096), (0x10128, 0x40000), (0x10130, 4096), (0x10140, 0x10088),
    (0x10148, 0x10160), (0x10150, 0x10180), (0x10160, 2), (0x10168, 0x10210), (0x10170, 2), (0x10180, 3), (0x10188, 0x10240), (0x10190, 3),
    (0x10240, 0), (0x10248, 1), (0x10250, 2)]

/-- `n` zero bytes. -/
@[irreducible] def zeros (n : Nat) : List UInt8 := List.replicate n 0

/-- The constants, the buffers and the two stacks. -/
def exBufs : List (BitVec 64 × List UInt8) :=
  [(0x1000, tab32), (0x1020, over0), (0x1040, over1), (0x1060, over2), (0x10200, [1, 1, 0, 1]), (0x10210, planBytes exD), (0x40000, zeros 98304), (0x60000, zeros 49152),
    (0x5FFEFFF8, zeros 65544), (0x6FFEFFF8, zeros 65544)]

def exSegs (w : Nat) : List (BitVec 64 × List UInt8) := (0x11000, wordBytes w.toUInt64) ::
  ((exWords.map fun q ↦ (BitVec.ofNat 64 q.1, wordBytes q.2.toUInt64)) ++ ((List.range 13).map fun i ↦ (BitVec.ofNat 64 (0x2000 + 8 * i), wordBytes 0x1800)) ++ exBufs)

/-- Worker `w`'s claim, and the machine at its entry, with `2^16` bytes of stack. -/
def exC (w : Nat) : Claim := ⟨32 * w, 32 * w + 32, w⟩
def exM (w : Nat) : MachineData where
  regs := { rsp := ⟨BitVec.ofNat 64 (0x5FFFFFF8 + 0x10000000 * w)⟩, rdi := 0x10000, rsi := ⟨BitVec.ofNat 64 (32 * w)⟩, rdx := ⟨BitVec.ofNat 64 (32 * w + 32)⟩ }
  dmem := storeAll ∅ (exSegs w)
  fsBase := 0

end

public section

set_option maxRecDepth 100000


theorem zeros_len (n : Nat) : (zeros n).length = n := by unfold zeros; exact List.length_replicate

theorem zeros_get {n j : Nat} (hj : j < (zeros n).length) : (zeros n)[j] = 0 := by simp [zeros]

theorem key {a : BitVec 64} {n m : Nat} {bs : List UInt8} {l : List (BitVec 64 × List UInt8)} {l' : List (Nat × Nat)} (h1 : a.toNat = n) (h2 : bs.length = m)
    (h : l.map (fun s ↦ (s.1.toNat, s.2.length)) = l') : ((a, bs) :: l).map (fun s ↦ (s.1.toNat, s.2.length)) = (n, m) :: l' := by
  rw [List.map_cons, h1, h2, h]

theorem exBufs_len : exBufs.map (fun s ↦ (s.1.toNat, s.2.length)) = [(0x1000, 32), (0x1020, 32), (0x1040, 32), (0x1060, 8), (0x10200, 4), (0x10210, 32), (0x40000, 98304),
    (0x60000, 49152), (0x5FFEFFF8, 65544), (0x6FFEFFF8, 65544)] := by
  unfold exBufs
  exact key rfl (by decide) (key rfl (by decide) (key rfl (by decide) (key rfl (by decide) (key rfl rfl (key rfl (by decide +kernel) (key rfl (zeros_len _) (key rfl (zeros_len _)
    (key rfl (zeros_len _) (key rfl (zeros_len _) rfl)))))))))

theorem exSegs_ok (w : Nat) : segsOk ((exSegs w).map fun s ↦ (s.1.toNat, s.2.length)) = true := by
  have h : (exSegs w).map (fun s ↦ (s.1.toNat, s.2.length)) = (0x11000, 8) :: (exWords.map (fun q ↦ (q.1, 8)) ++ (List.range 13).map (fun i ↦ (0x2000 + 8 * i, 8)) ++
      [(0x1000, 32), (0x1020, 32), (0x1040, 32), (0x1060, 8), (0x10200, 4), (0x10210, 32), (0x40000, 98304), (0x60000, 49152), (0x5FFEFFF8, 65544), (0x6FFEFFF8, 65544)]) := by
    refine key rfl (NativeRustc.length_wordBytes _) ?_
    rw [List.map_append, List.map_append]
    refine congrArg₂ (· ++ ·) (congrArg₂ (· ++ ·) ?_ ?_) exBufs_len
    · rw [List.map_map]
      refine List.map_congr_left fun q hq ↦ Prod.ext (Nat.mod_eq_of_lt ?_) (NativeRustc.length_wordBytes _)
      exact (by decide : ∀ q ∈ exWords, q.1 < 2 ^ 64) q hq
    · rw [List.map_map]
      refine List.map_congr_left fun i hi ↦ Prod.ext (Nat.mod_eq_of_lt ?_) (NativeRustc.length_wordBytes _)
      have := List.mem_range.mp hi; omega
  rw [h]; decide +kernel

variable {w : Nat}

theorem ex_holds {a : BitVec 64} {bs : List UInt8} (h : (a, bs) ∈ exSegs w) : BytesAt (exM w).dmem a bs := holdsAt_storeAll ∅ (exSegs w) (exSegs_ok w) _ h

theorem ex_word {a v : Nat} (h : (a, v) ∈ exWords) : WordAt (exM w).dmem (BitVec.ofNat 64 a) 8 v := by
  have h1 := wordAt8 (ex_holds (w := w) (a := BitVec.ofNat 64 a) (bs := wordBytes v.toUInt64)
    (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨(a, v), h, rfl⟩)))))
  rwa [show v.toUInt64.toNat = v from Nat.mod_eq_of_lt ((by decide : ∀ q ∈ exWords, q.2 < 2 ^ 64) _ h)] at h1

theorem ex_big {a : BitVec 64} {bs : List UInt8} (h : (a, bs) ∈ exBufs) : BytesAt (exM w).dmem a bs := ex_holds (List.mem_cons_of_mem _ (List.mem_append_right _ h))

theorem low {a : BitVec 64} {n : Nat} {p : BitVec 64} (h : a.toNat + n ≤ 0x60000) (hp : InRange a n p) : p.toNat < 0x60000 := by
  have := (NativeRustcX64.Sym.inRange_iff (show a.toNat + n ≤ 2 ^ 64 by omega)).mp hp
  omega

theorem stage_size : exD.stage.size = 4096 := by unfold exD; exact Array.size_replicate
theorem keep_eq : exD.keep = 2048 := by decide

/-- What a claim reads lies below `kept`. -/
theorem ex_rd [Host] (hl : LabelsAt exLab exNeeded) {p : BitVec 64} (hp : sumRd exAt exD p) : p.toNat < 0x60000 := by
  rcases hp with hp | ⟨a, ha, hp⟩ | ⟨a, ha, hp⟩ | hp | hp | hp | hp | hp | hp | hp | hp
  · exact low (by decide) hp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact low (by decide) hp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl <;> exact low (by decide) hp
  · exact low (by decide) hp
  · refine low (n := 24 * exD.stage.size) ?_ hp
    rw [stage_size]; decide
  · exact low (by decide +kernel) hp
  · exact low (by decide +kernel) hp
  · rw [hl.addrOf (l := ".LCPI695_0") (by decide +kernel)] at hp
    exact low (by decide +kernel) hp
  · rw [hl.addrOf (l := ".LCPI689_0") (by decide +kernel)] at hp
    exact low (by decide +kernel) hp
  · rw [hl.addrOf (l := ".LCPI689_1") (by decide +kernel)] at hp
    exact low (by decide +kernel) hp
  · rw [hl.addrOf (l := ".LCPI689_2") (by decide +kernel)] at hp
    exact low (by decide +kernel) hp

/-- `kept`. -/
theorem ex_kept {p : BitVec 64} (hp : InRange exAt.kept (24 * exD.keep) p) : 0x60000 ≤ p.toNat ∧ p.toNat < 0x6C000 := by
  rw [keep_eq] at hp
  have hp : InRange (0x60000 : BitVec 64) (24 * 2048) p := hp
  have := (NativeRustcX64.Sym.inRange_iff (show (0x60000 : BitVec 64).toNat + 24 * 2048 ≤ 2 ^ 64 by decide)).mp hp
  have e : (0x60000 : BitVec 64).toNat = 0x60000 := by decide
  omega

theorem gotAddr_eq [Host] (hl : LabelsAt exLab exNeeded) : ∀ l ∈ runtimeSyms, gotAddr l = BitVec.ofNat 64 (0x2000 + 8 * runtimeSyms.idxOf l) := fun l hL ↦ by
  rw [hl.gotAddr (List.mem_append_right _ (List.mem_map_of_mem hL))]
  exact (by decide +kernel : ∀ l ∈ runtimeSyms, (exLab (gotLabel l)).toBitVec = BitVec.ofNat 64 (0x2000 + 8 * runtimeSyms.idxOf l)) l hL

theorem ex_got [Host] (hl : LabelsAt exLab exNeeded) {p : BitVec 64} (hp : HeapGot p) : p.toNat < 0x60000 := by
  obtain ⟨l, hL, -, hp⟩ := hp
  have h := (by decide +kernel : ∀ l ∈ runtimeSyms, (exLab (gotLabel l)).toBitVec.toNat + 8 ≤ 0x60000) l hL
  rw [← hl.gotAddr (List.mem_append_right _ (List.mem_map_of_mem hL))] at h
  exact low h hp

theorem three {a x y z : Nat} (h1 : (a, x) ∈ exWords) (h2 : (a + 8, y) ∈ exWords) (h3 : (a + 16, z) ∈ exWords) : Mapped (exM w).dmem (BitVec.ofNat 64 a) 24 := fun i hi ↦ by
  have m1 := (ex_word (w := w) h1).1; have m2 := (ex_word (w := w) h2).1; have m3 := (ex_word (w := w) h3).1
  by_cases c1 : i < 8
  · exact m1 i c1
  · by_cases c2 : i < 16
    · have := m2 (i - 8) (by omega)
      rwa [← BitVec.ofNat_add, show a + 8 + (i - 8) = a + i by omega, BitVec.ofNat_add] at this
    · have := m3 (i - 16) (by omega)
      rwa [← BitVec.ofNat_add, show a + 16 + (i - 16) = a + i by omega, BitVec.ofNat_add] at this

theorem ex_words : ∀ a ∈ [exAt.rowsP, exAt.stripP, exAt.keepP, exAt.kP, exAt.repP, exAt.keptP, exAt.winP, exAt.kl], NoWrap a 8 := fun a ha ↦ by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (unfold NoWrap; decide)

theorem ex_vecs : ∀ a ∈ [exAt.occV, exAt.stageV, exAt.lay, exAt.planV, exAt.endsV], NoWrap a 24 := fun a ha ↦ by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> (unfold NoWrap; decide)

theorem ex_inv [Host] (hl : LabelsAt exLab exNeeded) : SumInv exAt exD (exM w).dmem := by
  have hs := stage_size
  have hnw : (addrOf ".LCPI689_0").toNat + 32 ≤ 2 ^ 64 ∧ (addrOf ".LCPI689_1").toNat + 32 ≤ 2 ^ 64 ∧ (addrOf ".LCPI689_2").toNat + 8 ≤ 2 ^ 64 := by
    rw [hl.addrOf (l := ".LCPI689_0") (by decide +kernel), hl.addrOf (l := ".LCPI689_1") (by decide +kernel), hl.addrOf (l := ".LCPI689_2") (by decide +kernel)]
    decide +kernel
  have hal : (addrOf ".LCPI695_0").toNat % tab32.length = 0 := by
    rw [hl.addrOf (l := ".LCPI695_0") (by decide +kernel)]; decide +kernel
  refine ⟨⟨by decide, by rw [hs]; decide, by decide, by decide⟩, ⟨by unfold NoWrap; decide, ex_words, ex_vecs, by unfold NoWrap; decide,
    by unfold NoWrap; rw [hs]; decide, by unfold NoWrap; decide, by unfold NoWrap; decide, by unfold NoWrap; exact hnw, by decide⟩,
    ⟨fun i v h ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_, ⟨ex_word (a := 0x10140) (by decide), ex_word (a := 0x10148) (by decide), ex_word (a := 0x10150) (by decide)⟩,
      ex_big (by simp [exBufs, exAt, exD]), ?_, fun u hu hocc c hc e he i hi ↦ ?_, ex_big (by simp [exBufs, exAt]), fun i hi ↦ ?_, ⟨?_, hal⟩, ?_, ?_, ?_⟩, ?_,
    fun p hp hr ↦ ?_⟩
  · have hi : i < 10 := (List.getElem?_eq_some_iff.mp h).1
    have e : ∀ i < 10, (0x10000 + 8 * i, ([exAt.rowsP, exAt.stripP, exAt.occV, exAt.stageV, exAt.keepP, exAt.kP, exAt.lay, exAt.repP, exAt.keptP, exAt.winP].getD i 0).toNat) ∈ exWords := by
      decide
    have := ex_word (w := w) (e i hi)
    rw [List.getD_eq_getElem?_getD, h, Option.getD_some] at this
    rwa [show exAt.env + BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 (0x10000 + 8 * i) by rw [BitVec.ofNat_add]; rfl]
  · have h := (by decide : ∀ q ∈ [(exAt.rowsP, 2 ^ exD.k), (exAt.stripP, 16), (exAt.keepP, 2 ^ exD.k * 1024), (exAt.kP, exD.k), (exAt.repP, 2 ^ exD.R), (exAt.keptP, exAt.kept.toNat),
      (exAt.winP, 1024), (exAt.kl, exD.k)], (q.1.toNat, q.2) ∈ exWords) q hq
    have := ex_word (w := w) h
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  · rw [hs] at hq
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl
    · exact ⟨three (a := 0x10100) (x := 4) (y := 0x10200) (z := 4) (by decide) (by decide) (by decide), ex_word (a := 0x10108) (by decide), ex_word (a := 0x10110) (by decide)⟩
    · exact ⟨three (a := 0x10120) (x := 4096) (y := 0x40000) (z := 4096) (by decide) (by decide) (by decide), ex_word (a := 0x10128) (by decide), ex_word (a := 0x10130) (by decide)⟩
    · exact ⟨three (a := 0x10160) (x := 2) (y := 0x10210) (z := 2) (by decide) (by decide) (by decide), ex_word (a := 0x10168) (by decide), ex_word (a := 0x10170) (by decide)⟩
    · exact ⟨three (a := 0x10180) (x := 3) (y := 0x10240) (z := 3) (by decide) (by decide) (by decide), ex_word (a := 0x10188) (by decide), ex_word (a := 0x10190) (by decide)⟩
  · rw [hs]
    exact mapped_of (bs := zeros 98304) (ex_big (by simp [exBufs, exAt])) (by rw [zeros_len])
  · have hu : u < 4 := hu
    have hn : exD.at' u c e < 4096 := by
      unfold SumData.at'
      rw [show (2 : Nat) ^ exD.k = 2 by decide]
      omega
    have e0 : exD.stage.getD (exD.at' u c e) 0 = 0 := by
      show (Array.replicate 4096 (0 : E)).getD _ 0 = 0
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_replicate]; split <;> rfl
    have hi' : i < 24 := by rw [e0] at hi; exact hi
    have h := ex_big (w := w) (a := 0x40000) (bs := zeros 98304) (by simp [exBufs]) (24 * exD.at' u c e + i) (by rw [zeros_len]; omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    refine h.trans (congrArg some ?_)
    have a2 : ∀ (x : E) (hx : x = 0) (hj : i < x.toBytes.length), x.toBytes[i] = 0 := fun x hx hj ↦ by
      subst hx
      exact (by decide +kernel : ∀ i : Fin 24, (0 : E).toBytes.getD i 0 = 0) ⟨i, hi'⟩ ▸ (List.getD_eq_getElem _ 0 hj).symm
    exact (zeros_get _).trans (a2 _ e0 hi).symm
  · have h := (by decide : ∀ i ≤ 2, (0x10240 + 8 * i, exD.first i) ∈ exWords) i hi
    have := ex_word (w := w) h
    rwa [show exAt.endsB + BitVec.ofNat 64 (8 * i) = BitVec.ofNat 64 (0x10240 + 8 * i) by rw [BitVec.ofNat_add]; rfl]
  · rw [hl.addrOf (l := ".LCPI695_0") (by decide +kernel), show (exLab ".LCPI695_0").toBitVec = 0x1000 by decide +kernel]; exact ex_big (by simp [exBufs])
  · rw [hl.addrOf (l := ".LCPI689_0") (by decide +kernel), show (exLab ".LCPI689_0").toBitVec = 0x1020 by decide +kernel]; exact ex_big (by simp [exBufs])
  · rw [hl.addrOf (l := ".LCPI689_1") (by decide +kernel), show (exLab ".LCPI689_1").toBitVec = 0x1040 by decide +kernel]; exact ex_big (by simp [exBufs])
  · rw [hl.addrOf (l := ".LCPI689_2") (by decide +kernel), show (exLab ".LCPI689_2").toBitVec = 0x1060 by decide +kernel]; exact ex_big (by simp [exBufs])
  · exact mapped_of (bs := zeros 49152) (ex_big (by simp [exBufs, exAt])) (by rw [zeros_len]; decide)
  · have := ex_rd hl hr
    have := ex_kept hp
    omega

/-- A byte of worker `w`'s stack. -/
theorem ex_stk (hw : w < 2) {p : BitVec 64} (hp : scratchRet (exM w) 65536 p) : 0x5FFEFFF8 ≤ p.toNat := by
  have hp : InRange (BitVec.ofNat 64 (0x5FFFFFF8 + 0x10000000 * w) - 65536#64) 65544 p := hp
  have e : (BitVec.ofNat 64 (0x5FFFFFF8 + 0x10000000 * w) - 65536#64).toNat = 0x5FFEFFF8 + 0x10000000 * w := by
    rcases (by omega : w = 0 ∨ w = 1) with rfl | rfl <;> decide
  have := (NativeRustcX64.Sym.inRange_iff (by omega)).mp hp
  omega

/-- **The premises of `SumStripsRun`'s claims hold together**, for both workers of a pool of two threads. -/
theorem sumStrips_example [Host] (hl : LabelsAt exLab exNeeded) (hw : w < 2) (vt : BitVec 64) (entry : Int64) : ClaimOf 2 64 (exC w) ∧
    ClaimPre 65536 ⟨exAt.env, vt, 64, entry⟩ 0x11000 (fun d ↦ SumInv exAt exD d ∧ GotApart exAt.kept (24 * exD.keep)) (fun q ↦ sumBytes exAt exD q ∨ HeapGot q)
      (fun _ _ ↦ True) (exC w) (exM w) ∧ GotSeen (exM w) 65536 := by
  refine ⟨⟨show 32 * w < 32 * w + 32 by omega, show 32 * w + 32 ≤ 64 by omega, hw⟩, ⟨rfl, ?_, ?_, ⟨?_, ?_, ?_⟩, ?_, fun p hp h ↦ ?_, ?_,
    ⟨ex_inv hl, ProverAsm.Witness.Commit.gotApart_at (gotAddr_eq hl) (by decide) (by decide) (.inl (by decide))⟩, trivial, rfl⟩, fun l hL ↦ ?_, fun q hq ↦ ?_⟩
  · show (BitVec.ofNat 64 (32 * w)).toNat = 32 * w
    rw [BitVec.toNat_ofNat]; omega
  · show (BitVec.ofNat 64 (32 * w + 32)).toNat = 32 * w + 32
    rw [BitVec.toNat_ofNat]; omega
  · rcases (by omega : w = 0 ∨ w = 1) with rfl | rfl <;> decide
  · rcases (by omega : w = 0 ∨ w = 1) with rfl | rfl <;> decide
  · show Mapped (exM w).dmem (BitVec.ofNat 64 (0x5FFFFFF8 + 0x10000000 * w) - 65536#64) 65544
    rcases (by omega : w = 0 ∨ w = 1) with rfl | rfl
    · exact mapped_of (bs := zeros 65544) (ex_big (a := 0x5FFEFFF8) (by simp [exBufs])) (by rw [zeros_len])
    · exact mapped_of (bs := zeros 65544) (ex_big (a := 0x6FFEFFF8) (by simp [exBufs])) (by rw [zeros_len])
  · rcases (by omega : w = 0 ∨ w = 1) with rfl | rfl <;> decide
  · have h0 := ex_stk hw hp
    rcases h with (h | h) | h
    · have := ex_rd hl h; omega
    · have := ex_kept h; omega
    · have := ex_got hl h; omega
  · have := wordAt8 (ex_holds (w := w) (a := 0x11000) (bs := wordBytes w.toUInt64) List.mem_cons_self)
    rwa [show w.toUInt64.toNat = w from Nat.mod_eq_of_lt (by omega)] at this
  · have hj := runtimeSyms_idxOf_lt l hL
    rw [gotAddr_eq hl l hL, show (Kraken.label! l).toBitVec.toNat = 0x1800 from (congrArg (fun x : Int64 ↦ x.toBitVec.toNat) (hl l (List.mem_append_left _ (List.mem_append_right _ hL)))).trans ((by decide +kernel : ∀ l ∈ runtimeSyms, (exLab l).toBitVec.toNat = 0x1800) l hL)]
    refine ⟨wordAt8 (w := 0x1800) (ex_holds (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, List.mem_range.mpr hj, rfl⟩))))), ?_⟩
    rw [NoWrap, BitVec.toNat_ofNat]; omega
  · have h0 := ex_stk hw hq
    have := q.isLt
    exact ProverAsm.Witness.Commit.gotApart_at (gotAddr_eq hl) (by omega) (by decide) (.inl (by omega))

#guard_axioms sumStrips_example

end

end ProverX64V3Clmul.Whir.SumStrips
