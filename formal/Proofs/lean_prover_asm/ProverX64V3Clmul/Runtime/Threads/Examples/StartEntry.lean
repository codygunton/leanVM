import ProverX64V3Clmul.Runtime.Threads.Examples.ReplWait
import ProverX64V3Clmul.Runtime.Threads.Examples.StartLabels
import ProverX64V3Clmul.Runtime.Threads.Start.Theorem

/-!
# The worker at `thread_start`'s entry: its memory (threads, the examples)

Example (a1) of the start (C12.09): the worker stands at `thread_start`'s entry, in `DrainEndsEx`'s layout `exL`
(thread 1), with its box at `exBox`, the closure's data at `exDp`, its handle at `exTp` (its record in `exL`), its
name at `exNp` and RSP `exSp1` near the top of its stack. The memory `exD` is a list of words (`memOf`): the pool's
words at `exL.p` (the entry word `1`: one worker joined, open; `exited` `0`; the workers' array and its length `2`),
the worker's record (its `Once` word `3`), the box, the closure's data, the handle, the stack, the block of
thread-local storage (zeros, but `SPAWN_HOOKS`' state byte `1`: a new thread's), and the image's words the start
reads (`imgWs`: the GOT slots holding their functions, the vtables, the `tls_index`es, `DTORS` `0`).

Over any host whose labels pass `a1Check` (`hf`, `hB`) and whose thread-locals fit (`StartTlsFit`, `DtpoffIn 160`):

- `exD_startAt`: `StartAt.entry` at `exD`: `StartCommon` (`ThreadImage` and the rest), `StartBox`, `FreshTls`,
  `StartRecord` with the `Once` word `3`, the count `1 + 1`;
- `ex_stackIn`, `ex_stackApart`, `ex_countApart`, `ex_boxApart`, `ex_wordsApart`: the worker's apart facts.
-/

namespace ProverAsm.Threads.Examples

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
open ProverAsm.Threads.Start

/-- The worker's box: above the recorded host's image, whose last section (the C library's) ends below
`0x300000000000`, so that the box can be a live block of the witness library (`WLib.bhole`). -/
def exBox : BitVec 64 := 0x300000000000#64
/-- The worker closure's data. -/
def exDp : BitVec 64 := 0x42000100#64
/-- The worker's name (one byte, its `NUL`: nothing to copy). -/
def exNp : BitVec 64 := 0x42000200#64
/-- The worker's handle: its record in `exL`. -/
def exTp : BitVec 64 := 0x50000100#64
/-- The worker's RSP at `thread_start`'s entry, 8 below the top of its stack. -/
def exSp1 : BitVec 64 := 0x6001FFF8#64

theorem exL_tls1 : exL.tls 1 = (0x70001760#64, 160) := by decide
theorem exL_tb1 : exL.tb 1 = 0x70001800#64 := by decide
theorem exL_stack1 : exL.stack 1 = (0x60010000#64, 0x10000) := by decide

/-- The widths of the start's thread-local words. -/
theorem tlsw_size : ∀ w ∈ startTlsWords, 0 < w.2 ∧ w.2 ≤ 9 := by decide

/-- The example's words at numbers, as regions. -/
def hiRs : List (BitVec 64 × Nat) :=
  [(0x40000100#64, 8), (0x40000180#64, 8), (0x40000240#64, 8), (0x40000248#64, 8), (0x41000018#64, 12),
    (0x300000000000#64, 24), (0x42000100#64, 56), (0x50000100#64, 40), (0x60010000#64, 0x10000)]

theorem hiRs_pair : hiRs.Pairwise fun x y ↦ x.1.toNat + x.2 ≤ y.1.toNat ∨ y.1.toNat + y.2 ≤ x.1.toNat := by
  decide

theorem hiRs_low : ∀ e ∈ hiRs, 0x40000000 ≤ e.1.toNat ∧ (e.1.toNat + e.2 ≤ 0x70001760 ∨ 0x70001800 ≤ e.1.toNat) ∧
    e.1.toNat + e.2 ≤ 2 ^ 62 ∧ e.2 ≤ 0x10000 := by
  decide

/-- The worker's block of thread-local storage, zeros. -/
def tlsE : BitVec 64 × Nat × Nat := (0x70001760#64, 0, 160)

theorem a1_parts {f : Label → Option Nat} (hB : a1Check f = true) :
    imgLs.all (lowB f 0x40000000) = true ∧ startImageLs.all (lowB f 0x40000000) = true ∧
      lowB f 0x40000000 dtorsR = true ∧ imgLs.Pairwise (fun x y ↦ apartLB f x y = true) ∧
      startImageLs.all (apartLB f dtorsR) = true ∧
      startTlsCells.all (fun a ↦ startTlsCells.all fun b ↦ a == b || cellB f a b) = true ∧
      startTlsStd.all (fun a ↦ startTlsWords.all fun b ↦ a == b || cellB f a b) = true ∧
      stopLs.all (neB f threadStartLabel) = true ∧ threadTlsIndexes.all (eqB f · currentTlsIndexLabel) = true := by
  simp only [a1Check, Bool.and_eq_true, decide_eq_true_eq] at hB
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩ := hB
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

section
variable [Host]

/-- `SPAWN_HOOKS`' state byte in the worker's block. -/
def sbAddr : BitVec 64 := blockOf (exL.tb 1) (addrOf spawnHooksDtpoffLabel) + 8#64

/-- The words of the example at numbers: the pool's (entry, exited, the workers' array and its length), the worker's
record (handle `0`, `Once` `3`), the box (the handle, the closure's data, the vtable), the closure's data (no hooks,
the pool, the number `1`), the handle (count `2`, the name, its length `1`) and the worker's stack. -/
def hiWs : List (BitVec 64 × Nat × Nat) :=
  [(0x40000100#64, 1, 8), (0x40000180#64, 0, 8), (0x40000240#64, 0x41000000, 8), (0x40000248#64, 2, 8),
    (0x41000018#64, 3 * 256 ^ 8, 12),
    (0x300000000000#64, 0x50000100 + 0x42000100 * 256 ^ 8 + (addrOf startVtableLabel).toNat * 256 ^ 16, 24),
    (0x42000100#64, 0x40000000 * 256 ^ 32 + 256 ^ 40, 56),
    (0x50000100#64, 2 + 0x42000200 * 256 ^ 24 + 256 ^ 32, 40),
    (0x60010000#64, 0, 0x10000)]

/-- The image's words the start reads, with their values. -/
def imgWs : List (BitVec 64 × Nat × Nat) :=
  (threadSyms ++ startRtSyms).map (fun l ↦ (gotAddr l, (Kraken.label! l).toBitVec.toNat, 8)) ++
    [(addrOf startVtableLabel, (addrOf startCallLabel).toNat * 256 ^ 24, 32),
      (addrOf handleVtableLabel + 32#64, (addrOf handleClosureLabel).toNat, 8)] ++
    [(addrOf currentTlsIndexLabel, 0, 16)] ++ [(addrOf dtorsKeyLabel, 0, 16)]

/-- The example's words but the state byte. -/
def exWs : List (BitVec 64 × Nat × Nat) := tlsE :: (hiWs ++ imgWs)

/-- **The example's memory.** -/
def exD : DataMem := memOf ((sbAddr, 1, 1) :: exWs)

theorem hiWs_rs : hiWs.map (fun e ↦ (e.1, e.2.2)) = hiRs := rfl

theorem imgWs_at : imgWs.map (fun e ↦ (e.1, e.2.2)) = imgLs.map (fun e ↦ (e.at, e.2.2)) := by
  simp [imgWs, imgLs, LabRegion.at, gotAddr, addrOf, threadSyms, startRtSyms]

theorem hi_pair : hiWs.Pairwise fun x y ↦ x.1.toNat + x.2.2 ≤ y.1.toNat ∨ y.1.toNat + y.2.2 ≤ x.1.toNat := by
  have h := hiRs_pair
  rw [← hiWs_rs] at h
  exact List.pairwise_map.mp h

theorem hi_low {e : BitVec 64 × Nat × Nat} (he : e ∈ hiWs) :
    0x40000000 ≤ e.1.toNat ∧ (e.1.toNat + e.2.2 ≤ 0x70001760 ∨ 0x70001800 ≤ e.1.toNat) ∧
      e.1.toNat + e.2.2 ≤ 2 ^ 62 ∧ e.2.2 ≤ 0x10000 :=
  hiRs_low _ (hiWs_rs ▸ List.mem_map_of_mem (f := fun e : BitVec 64 × Nat × Nat ↦ (e.1, e.2.2)) he)

theorem got_memI {l : Label} (hl : l ∈ threadSyms ++ startRtSyms) :
    (gotAddr l, (Kraken.label! l).toBitVec.toNat, 8) ∈ imgWs :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
    (List.mem_map_of_mem (f := fun l ↦ (gotAddr l, (Kraken.label! l).toBitVec.toNat, 8)) hl)))

theorem idx_memI : (addrOf currentTlsIndexLabel, 0, 16) ∈ imgWs :=
  List.mem_append_left _ (List.mem_append_right _ (by simp))

theorem vt_memI : (addrOf startVtableLabel, (addrOf startCallLabel).toNat * 256 ^ 24, 32) ∈ imgWs :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (by simp)))

theorem hv_memI : (addrOf handleVtableLabel + 32#64, (addrOf handleClosureLabel).toNat, 8) ∈ imgWs :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (by simp)))

theorem dtors_memI : (addrOf dtorsKeyLabel, 0, 16) ∈ imgWs := List.mem_append_right _ (by simp)

theorem all_le {e : BitVec 64 × Nat × Nat} (he : e ∈ (sbAddr, 1, 1) :: exWs) : e.2.2 ≤ 2 ^ 64 := by
  have hm : ∀ e ∈ imgWs, e.2.2 ≤ 32 := by
    intro e he
    simp only [imgWs, List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with ((⟨l, -, rfl⟩ | rfl | rfl) | rfl) | rfl <;> simp
  rcases List.mem_cons.mp he with rfl | he
  · show 1 ≤ 2 ^ 64; norm_num
  rcases List.mem_cons.mp he with rfl | he
  · show 160 ≤ 2 ^ 64; norm_num
  rcases List.mem_append.mp he with h | h
  · have := (hi_low h).2.2.2; omega
  · have := hm e h; omega

/-- A word of the list, all its bytes mapped. -/
theorem exD_isSome {e : BitVec 64 × Nat × Nat} (he : e ∈ exWs) {q : BitVec 64} (hq : InRange e.1 e.2.2 q) :
    (exD.get? q).isSome :=
  memOf_isSome (fun _ h ↦ all_le h) (List.mem_cons_of_mem _ he) hq

theorem dtorsR_at : dtorsR.at = addrOf dtorsKeyLabel := by simp [dtorsR, LabRegion.at]

/-! ## What `a1Check` gives -/

section
variable {f : Label → Option Nat} (hf : ∀ l a, f l = some a → (addrOf l).toNat = a) (hB : a1Check f = true)
include hf hB

/-- **The image's words lie below `0x40000000`.** -/
theorem img_low {e : BitVec 64 × Nat × Nat} (he : e ∈ imgWs) : e.1.toNat + e.2.2 ≤ 0x40000000 := by
  have hm : (e.1, e.2.2) ∈ imgWs.map (fun e ↦ (e.1, e.2.2)) := List.mem_map_of_mem he
  rw [imgWs_at] at hm
  obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hm
  obtain ⟨a, -, ea, hle⟩ := at_of_low hf (by norm_num) (List.all_eq_true.mp (a1_parts hB).1 x hx)
  simp only [Prod.mk.injEq] at hxe
  rw [← hxe.1, ← hxe.2, ea]
  exact hle

/-- **The image's words are apart.** -/
theorem img_pair : imgWs.Pairwise fun x y ↦ x.1.toNat + x.2.2 ≤ y.1.toNat ∨ y.1.toNat + y.2.2 ≤ x.1.toNat := by
  have h1 : (imgLs.map (fun e ↦ (e.at, e.2.2))).Pairwise
      fun u v ↦ u.1.toNat + u.2 ≤ v.1.toNat ∨ v.1.toNat + v.2 ≤ u.1.toNat := by
    refine List.pairwise_map.mpr ((a1_parts hB).2.2.2.1.imp_of_mem fun {x y} hx hy h ↦ ?_)
    obtain ⟨a, ha, ea, -⟩ := at_of_low hf (by norm_num) (List.all_eq_true.mp (a1_parts hB).1 x hx)
    obtain ⟨b, hb, eb, -⟩ := at_of_low hf (by norm_num) (List.all_eq_true.mp (a1_parts hB).1 y hy)
    unfold apartLB at h
    rw [ha, hb] at h
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    simp only [ea, eb]
    exact h
  rw [← imgWs_at] at h1
  exact List.pairwise_map.mp h1

/-- Every word but the block of thread-local storage lies below it, or above it and below `InHole`. -/
theorem ws_low {e : BitVec 64 × Nat × Nat} (he : e ∈ hiWs ++ imgWs) :
    e.1.toNat + e.2.2 ≤ 0x70001760 ∨ 0x70001800 ≤ e.1.toNat ∧ e.1.toNat + e.2.2 ≤ 2 ^ 62 := by
  rcases List.mem_append.mp he with h | h
  · obtain ⟨-, h1 | h1, h2, -⟩ := hi_low h
    · exact .inl h1
    · exact .inr ⟨h1, h2⟩
  · have := img_low hf hB h; omega

/-- **The example's words are apart.** -/
theorem exWs_apart : WsApart exWs := by
  refine wsApart_of_nat (List.pairwise_cons.mpr ⟨fun y hy ↦ ?_, List.pairwise_append.mpr
    ⟨hi_pair, img_pair hf hB, fun x hx y hy ↦ .inr ?_⟩⟩) fun e he ↦ ?_
  · have := ws_low hf hB hy
    have e1 : tlsE.1.toNat = 0x70001760 := rfl
    have e2 : tlsE.2.2 = 160 := rfl
    rw [e1, e2]
    omega
  · have := img_low hf hB hy
    have := (hi_low hx).1
    omega
  · rcases List.mem_cons.mp he with rfl | he
    · decide
    · have := ws_low hf hB he; omega

/-- The start's thread-local cells apart (`StartWordsApart.cells`), at every block. -/
theorem ex_cells (tb : BitVec 64) : ∀ a ∈ startTlsCells, ∀ b ∈ startTlsCells, a ≠ b →
    ∀ q, InRange (blockOf tb (addrOf a.1)) a.2 q → ¬ InRange (blockOf tb (addrOf b.1)) b.2 q := by
  intro a ha b hb hne
  have h := List.all_eq_true.mp (List.all_eq_true.mp (a1_parts hB).2.2.2.2.2.1 a ha) b hb
  simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or] at h
  exact cell_of_B hf h tb

/-- `CURRENT` and `ID` apart from the start's other thread-local words (`StartWordsApart.std`), at every block. -/
theorem ex_std (tb : BitVec 64) : ∀ a ∈ startTlsStd, ∀ b ∈ startTlsWords, a ≠ b →
    ∀ q, InRange (blockOf tb (addrOf a.1)) a.2 q → ¬ InRange (blockOf tb (addrOf b.1)) b.2 q := by
  intro a ha b hb hne
  have h := List.all_eq_true.mp (List.all_eq_true.mp (a1_parts hB).2.2.2.2.2.2.1 a ha) b hb
  simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or] at h
  exact cell_of_B hf h tb

/-- **The image's words the start reads lie below `0x40000000`.** -/
theorem startImage_low {q : BitVec 64} (h : StartImage q) : q.toNat < 0x40000000 := by
  obtain ⟨x, hx, hq⟩ := startImage_mem h
  obtain ⟨a, -, ea, hle⟩ := at_of_low hf (by norm_num) (List.all_eq_true.mp (a1_parts hB).2.1 x hx)
  have := inRange_nat (by omega) hq
  omega

/-- `DTORS`' word lies below `0x40000000`. -/
theorem dtors_low {q : BitVec 64} (h : InRange (addrOf dtorsKeyLabel) 8 q) : q.toNat < 0x40000000 := by
  obtain ⟨a, -, ea, hle⟩ := at_of_low hf (by norm_num) (a1_parts hB).2.2.1
  rw [dtorsR_at] at ea
  simp only [dtorsR] at hle
  have := inRange_nat (by omega) h
  omega

/-- **`DTORS`' word is apart from the image's words the start reads.** -/
theorem dtors_image {q : BitVec 64} (h : InRange (addrOf dtorsKeyLabel) 8 q) : ¬ StartImage q := fun hs ↦ by
  obtain ⟨x, hx, hq⟩ := startImage_mem hs
  exact apart_of_B hf (by norm_num) (a1_parts hB).2.2.1 (List.all_eq_true.mp (a1_parts hB).2.1 x hx)
    (List.all_eq_true.mp (a1_parts hB).2.2.2.2.1 x hx) q (by rw [dtorsR_at]; exact h) hq

/-- **`thread_start` is at none of the stops' entries.** -/
theorem threadStart_ne {l : Label} (hl : l ∈ stopLs) : Kraken.label! threadStartLabel ≠ Kraken.label! l :=
  ne_of_B hf (List.all_eq_true.mp (a1_parts hB).2.2.2.2.2.2.2.1 l hl)

/-- **The `tls_index`es the start reads are one.** -/
theorem idx_eq {l : Label} (hl : l ∈ threadTlsIndexes) : addrOf l = addrOf currentTlsIndexLabel :=
  eq_of_B hf (List.all_eq_true.mp (a1_parts hB).2.2.2.2.2.2.2.2 l hl)

end

/-! ## The block of thread-local storage -/

section
variable (hfit : StartTlsFit) (hD : DtpoffIn 160)
include hfit hD

/-- The worker's thread-local words are in its block. -/
theorem ex_tlsIn : StartTlsIn exL 1 (exL.tb 1) :=
  startTlsIn_of (L := exL) (i := 1) (exL_tlsIn hD) (show 1 < 2 by omega) hfit

theorem tls_nat {w : Label × Nat} (hw : w ∈ startTlsWords) {q : BitVec 64}
    (h : InRange (blockOf (exL.tb 1) (addrOf w.1)) w.2 q) : 0x70001760 ≤ q.toNat ∧ q.toNat < 0x70001800 := by
  have := ex_tlsIn hfit hD w hw q h
  rw [exL_tls1] at this
  exact inR 0x70001760 160 this

/-- A byte from a thread-local word of the worker's is in its block. -/
theorem tls_in {w : Label × Nat} (hw : w ∈ startTlsWords) {i : Nat} (hi : i < w.2) :
    InRange 0x70001760#64 160 (blockOf (exL.tb 1) (addrOf w.1) + BitVec.ofNat 64 i) := by
  have := ex_tlsIn hfit hD w hw _ (inRange_add (by have := (tlsw_size w hw).2; omega) hi)
  rwa [exL_tls1] at this

omit hfit hD in
theorem sb_in : InRange (blockOf (exL.tb 1) (addrOf spawnHooksDtpoffLabel)) 9 sbAddr := by
  unfold InRange sbAddr
  simp

theorem sb_nat : 0x70001760 ≤ sbAddr.toNat ∧ sbAddr.toNat < 0x70001800 :=
  tls_nat hfit hD (w := (spawnHooksDtpoffLabel, 9)) (by decide) sb_in

/-- The worker's thread-local words do not wrap. -/
theorem tls_noWrap {w : Label × Nat} (hw : w ∈ startTlsWords) : NoWrap (blockOf (exL.tb 1) (addrOf w.1)) w.2 := by
  have hs := tlsw_size w hw
  have h0 := tls_in hfit hD hw hs.1
  have h1 := tls_in hfit hD hw (show w.2 - 1 < w.2 by omega)
  rw [show blockOf (exL.tb 1) (addrOf w.1) + BitVec.ofNat 64 0 = blockOf (exL.tb 1) (addrOf w.1) by simp] at h0
  exact noWrap_of_in hs.1 (by decide) (by simp; omega) h0 h1

end

/-! ## The memory's words -/

section
variable {f : Label → Option Nat} (hf : ∀ l a, f l = some a → (addrOf l).toNat = a) (hB : a1Check f = true)
  (hfit : StartTlsFit) (hD : DtpoffIn 160)
include hf hB hfit hD

/-- **A word of the example's memory**, in a word of `hiWs` or `imgWs`. -/
theorem exD_word {e : BitVec 64 × Nat × Nat} (he : e ∈ hiWs ++ imgWs) {o w : Nat} (hw : o + w ≤ e.2.2)
    {a : BitVec 64} (ha : e.1 + BitVec.ofNat 64 o = a) {v : Nat} (hv : e.2.1 / 256 ^ o % 256 ^ w = v) :
    WordAt exD a w v := by
  rw [← ha, ← hv]
  refine memOf_word_tail (by show 1 ≤ 2 ^ 64; norm_num) (exWs_apart hf hB) (List.mem_cons_of_mem _ he) hw
    fun i hi hin ↦ ?_
  have hlt := ws_low hf hB he
  have hs := sb_nat hfit hD
  have k2 : (e.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = e.1.toNat + o + i := toNat_add3 (by omega)
  have k3 : (e.1 + BitVec.ofNat 64 o + BitVec.ofNat 64 i).toNat = sbAddr.toNat := by rw [eq_of_inRange1 hin]
  omega

/-- A word of `hiWs` or `imgWs`, all of it. -/
theorem exD_word0 {e : BitVec 64 × Nat × Nat} (he : e ∈ hiWs ++ imgWs) (hv : e.2.1 < 256 ^ e.2.2) :
    WordAt exD e.1 e.2.2 e.2.1 :=
  exD_word hf hB hfit hD he (o := 0) (by omega) (by simp) (by simp [Nat.mod_eq_of_lt hv])

omit hf hB hfit hD in
/-- A byte of the block of thread-local storage but the state byte is `0`. -/
theorem exD_tls {q : BitVec 64} (hq : InRange 0x70001760#64 160 q) (hne : ¬ InRange sbAddr 1 q) :
    exD.get? q = some 0 := by
  have hq' : (q - 0x70001760#64).toNat < 160 := hq
  rw [exD, memOf_cons_out (e := (sbAddr, 1, 1)) (ws := exWs) (by show 1 ≤ 2 ^ 64; norm_num) hne, exWs,
    memOf_cons_get tlsE _ (by decide) q]
  simp only [tlsE, byteOf_zero, hq', ↓reduceIte]

omit hf hB in
/-- **A thread-local word of the worker's, not holding the state byte, is `0`.** -/
theorem exD_tls_word {w : Label × Nat} (hw : w ∈ startTlsWords) {n : Nat} (hn : n ≤ w.2)
    (hne : ∀ i < n, ¬ InRange sbAddr 1 (blockOf (exL.tb 1) (addrOf w.1) + BitVec.ofNat 64 i)) :
    WordAt exD (blockOf (exL.tb 1) (addrOf w.1)) n 0 :=
  wordAt_zero fun i hi ↦ exD_tls (tls_in hfit hD hw (by omega)) (hne i hi)

omit hf hB in
/-- A thread-local word of the worker's is mapped. -/
theorem exD_tls_mapped {w : Label × Nat} (hw : w ∈ startTlsWords) :
    Mapped exD (blockOf (exL.tb 1) (addrOf w.1)) w.2 := fun _ hi ↦
  exD_isSome List.mem_cons_self (tls_in hfit hD hw hi)

end

end

end ProverAsm.Threads.Examples
