module

public import ProverX64V3Clmul.Runtime.RealRun.Layouts
public import ProverX64V3Clmul.Runtime.RealRun.Alloc
public import Bridge.ProverAsm.Statement.Commit.X64
public import Bridge.ProverAsm.Statement.Whir.Layout
public import ProverAsm.Commit.X64.Keep.End

/-!
# The packet of a commitment at the L0 `rows` call: its ghosts and the backing's words

The ghosts of `L0RowsHandoff` (`ProverFV.Draft.C4`) and of `rows`' entry are read off the packet at `p` (the `ProverData`, `proverDataBytes` = 168
bytes): `N` is the word at `p + 8` (the codeword's `log_d`), `ρ` the word at `p + 24` (its `start`), so `logN = N + 6 - ρ`, and the `rows` call's message's
length `len` is the frame's word (at the L0 call) or R8 (at `rows`' entry). The committed witness `w` is a ghost: for a `Nothing` codeword (tag `2`) it is
the message, so `nLanes` and `rw` are `len / 2 ^ (logN - 6)` and `rowWordsOf nLanes`; for the other tags the stack was freed before the call and the
message is empty, so the record has no value of `w`, and `rw` is the packet's word at `p + 160` (`ProverDataAt`). The heap buffers
`b` are the pointers of the table's evaluations (`p + 72`), its tables (`p + 96`) and the tree's nodes (`p + 120`), each at its `Vec`'s second word.

- `l0BackingB` (`l0Backing_of`): `L0RowsBacking`, written out: the plan's `deep_start` at `p + 32`, `max_g` at `p + 40`, and the tag's three cases.
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime
open ProverAsm.Statement.Commit (UsizeAt off planDeepStart planFit RebuildsFromLanes tableBytes)
open ProverAsm.Statement.Commit.X64 (rowWordsOf CodewordBuf)
open ProverAsm.Statement.Whir (DataBufs)
open ProverAsm.Commit.X64.Keep (dataBlocks codewordBlock)

@[expose] public section

/-- **The ghosts of a packet at `p`**: its tag (`0` `Whole`, `1` `BeforeDeep`, `2` `Nothing`), the row words at
`p + 160`, and the length `len` of the `rows` call's message, which is empty unless the tag is `2`. -/
structure PacketG where
  p : BitVec 64
  N : Nat
  ρ : Nat
  tag : Nat
  rowWords : Nat
  len : Nat

def packetOf (s : Stop) (p : BitVec 64) (len : Nat) : PacketG :=
  { p, N := wordVal s (p + 8#64) 8, ρ := wordVal s (p + 24#64) 8, tag := wordVal s p 8, rowWords := wordVal s (p + 160#64) 8, len }

def PacketG.logN (k : PacketG) : Nat := k.N + 6 - k.ρ
def PacketG.rows (k : PacketG) : Nat := 2 ^ (k.logN - 6)
/-- The codeword is `Nothing`: the message is the committed witness `w`, which the row takes as its value. -/
def PacketG.kept (k : PacketG) : Bool := k.tag == 2
/-- The lane count of the witness `w`; for tag `2` the message's, else not recorded (`0`). -/
def PacketG.nLanes (k : PacketG) : Nat := if k.kept then k.len / k.rows else 0
/-- `rowWordsOf` of `w`'s lane count: of the message's for tag `2`, else the packet's word at `p + 160`, which
`ProverDataAt` says it is. -/
def PacketG.rw (k : PacketG) : Nat := if k.kept then rowWordsOf k.nLanes else k.rowWords
/-- Some lane count `n ≥ 1` has `rowWordsOf n = rowWords`: a multiple of `8` from `8` to `64`. -/
def PacketG.rwOk (k : PacketG) : Bool := decide (k.rowWords % 8 = 0 ∧ 0 < k.rowWords ∧ k.rowWords ≤ 64)

/-- The packet's ghosts, for the row's output. -/
def PacketG.text (k : PacketG) : String :=
  s!"N {k.N}, ρ {k.ρ}, logN {k.logN}, tag {k.tag}, msg.length {k.len}, rowWords at p+160 {k.rowWords}; w: " ++
    if k.kept then s!"the message, nLanes {k.nLanes}, rowWordsOf {k.rw}"
    else "freed (tag ≠ 2): any witness whose rowWordsOf is the word at p+160"

/-- `0 < nLanes` of the witness: for tag `2` of the message, else `rowWordsOf n > 0 ↔ n > 0`. -/
def PacketG.ltV (k : PacketG) : Verdict :=
  if k.kept then verdictOf (decide (0 < k.nLanes)) k.text else verdictOf k.rwOk k.text

/-- `nLanes ≤ rowWordsOf nLanes` of the witness: for tag `2` decided; else true of every `n` with `rowWordsOf n < 64`,
and for `64` it needs `n ≤ 64`, which the record does not hold. -/
def PacketG.leV (k : PacketG) : Verdict :=
  if k.kept then verdictOf (decide (k.nLanes ≤ k.rw)) k.text
  else if k.rwOk && decide (k.rowWords < 64) then .holds
  else if k.rwOk then .notChecked s!"free: w's lane count (rowWords 64: n ≤ 64 is not recorded); {k.text}"
  else .fails k.text

/-- `w.length = nLanes * rows`: for tag `2` of the message; else the witness's stack was freed (asm 267557). -/
def PacketG.lengthV (k : PacketG) : Verdict :=
  if k.kept then verdictOf (decide (k.len = k.nLanes * k.rows)) k.text
  else .notChecked s!"free: w's length: tag {k.tag}, its stack was freed before the call (asm 267557), no value in the record"

/-- `L0RowsMsg`: for tag `2` the message is `w` (the row's choice of `w`); else the message is empty. -/
def PacketG.msgV (k : PacketG) : Verdict :=
  if k.kept then .holds else verdictOf (decide (k.len = 0)) k.text

/-- `L0RowsBacking d p T N ρ rw nLanes` written out, at the stop. -/
def l0BackingB (s : Stop) (p : BitVec 64) (T N ρ rw nLanes : Nat) : Bool :=
  let ds := planDeepStart T N rw ρ
  let maxG := planFit (2 ^ 17) rw
  usizeAtB s (off p 32) ds && usizeAtB s (off p 40) maxG &&
    (usizeAtB s p 0 || (usizeAtB s p 1 && usizeAtB s (off p 64) (2 ^ N * rw)) ||
      (usizeAtB s p 2 && usizeAtB s (off p 48) nLanes &&
        decide (ρ < ds ∧ rw % 8 = 0 ∧ 3 ≤ N - ρ - min (ds - ρ) maxG ∧ ds - ρ ≤ maxG)))

/-- `CodewordBuf` from the recorded words: the buffer and its byte count, none for tag `2`. -/
def codewordBufOf (s : Stop) (p : BitVec 64) : Option (BitVec 64 × Nat) :=
  if wordVal s p 8 = 2 then none else some (BitVec.ofNat 64 (wordVal s (off p 56) 8), 8 * wordVal s (off p 64) 8)

/-- `dataBlocks` from the recorded words. -/
def dataBlocksOf (s : Stop) (b : DataBufs) (p : BitVec 64) : List (BitVec 64 × Nat) :=
  (b.ev, 8 * wordVal s (off p 72) 8) :: (b.tb, tableBytes * wordVal s (off p 96) 8) :: (b.nodes, 32 * wordVal s (off p 120) 8) ::
    (if wordVal s p 8 = 2 then [] else [(BitVec.ofNat 64 (wordVal s (off p 56) 8), 8 * wordVal s (off p 48) 8)])

end

public section

theorem codewordBuf_eq {s : Stop} (hf : fits s.dataRegions = true) (p : BitVec 64) :
    CodewordBuf s.data.dmem p = codewordBufOf s p := by
  simp [CodewordBuf, codewordBufOf, wordOf_data hf]

theorem dataBlocks_eq {s : Stop} (hf : fits s.dataRegions = true) (b : DataBufs) (p : BitVec 64) :
    dataBlocks b s.data.dmem p = dataBlocksOf s b p := by
  simp [dataBlocks, dataBlocksOf, codewordBlock, wordOf_data hf]

theorem l0Backing_of {s : Stop} {p : BitVec 64} {T N ρ rw nLanes : Nat} (h : l0BackingB s p T N ρ rw nLanes = true) :
    UsizeAt s.data.dmem (off p 32) (planDeepStart T N rw ρ) ∧ UsizeAt s.data.dmem (off p 40) (planFit (2 ^ 17) rw) ∧
      (UsizeAt s.data.dmem p 0 ∨ UsizeAt s.data.dmem p 1 ∧ UsizeAt s.data.dmem (off p 64) (2 ^ N * rw) ∨
        UsizeAt s.data.dmem p 2 ∧ UsizeAt s.data.dmem (off p 48) nLanes ∧ RebuildsFromLanes T N rw ρ) := by
  simp only [l0BackingB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  refine ⟨usizeAt_of h1, usizeAt_of h2, ?_⟩
  rcases h3 with (h3 | ⟨h3, h4⟩) | ⟨⟨h3, h4⟩, h5⟩
  · exact .inl (usizeAt_of h3)
  · exact .inr (.inl ⟨usizeAt_of h3, usizeAt_of h4⟩)
  · exact .inr (.inr ⟨usizeAt_of h3, usizeAt_of h4, by simpa [RebuildsFromLanes] using h5⟩)

end

end ProverX64V3Clmul.Runtime.RealRun
