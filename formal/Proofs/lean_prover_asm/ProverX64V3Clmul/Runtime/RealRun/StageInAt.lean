module

public import ProverX64V3Clmul.Runtime.RealRun.GatheredClaim
public import ProverX64V3Clmul.KeccakGkr.Skip.StageSpec

/-!
# `StageIn` at a stop: `SkipBlock::run` at `b51`

`stageParts s`: `StageIn` by its fields, the ghosts read from the record: `F` is RSP, `box` R15, `blk` the word at `F + 528`, `wb c` the buffers of the box's three weight vectors, `sb`'s weights and `block` the
words in memory. The other arrays of `sb`, which `StageIn` does not name, are zero. The lemma is `stageIn_of` (`StageInAtOf.lean`).
-/

namespace ProverX64V3Clmul.Runtime.RealRun

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.KeccakGkr.Skip

@[expose] public section

def skipBlk (s : Stop) : BitVec 64 := BitVec.ofNat 64 (wordVal s (s.reg .rsp + 528#64) 8)

def skipWb (s : Stop) (c : Nat) : BitVec 64 := BitVec.ofNat 64 (wordVal s (hdrAddr (s.reg .r15) c 1) 8)

def skipSb (s : Stop) : ProverAsm.Model.KeccakGkr.Clmul.SkipBlock where
  acc := fun _ _ ↦ 0
  packs := fun _ _ _ ↦ 0
  cofactors := fun _ _ _ ↦ 0
  factors := fun _ ↦ (0, 0)
  weights := fun c ↦ Array.ofFn (n := 1600) fun j ↦ BitVec.ofNat 64 (wordVal s (skipWb s c + BitVec.ofNat 64 (8 * j.val)) 8)

def skipBlock (s : Stop) (i : Nat) : BitVec 64 := BitVec.ofNat 64 (wordVal s (skipBlk s + BitVec.ofNat 64 (8 * i)) 8)

section
variable [Kraken.Labels]

/-- Closure1's read-only constants' bytes. -/
def skipConstR : List (BitVec 64 × Nat) := lcpiNs.map (fun n ↦ (addrOf (lcpi n), (lcpiBytes n).length)) ++ (List.range 2).map fun t ↦ (addrOf (skipJt t), 16)

/-- **`StageIn`** by its fields. -/
def stageParts (s : Stop) : Parts :=
  let F := s.reg .rsp; let box := s.reg .r15; let b := skipBlk s; let three := fun (p : BitVec 64 → Bool) ↦ (List.range 3).all fun c ↦ p (skipWb s c)
  [("frAl", fun _ ↦ decide (F.toNat % 32 = 0)), ("frM", fun _ ↦ mappedAtB s (F - 8#64) 33896), ("frN", fun _ ↦ noWrapB (F - 8#64) 33896), ("r14", fun _ ↦ decide (s.reg .r14 = F + 3816#64)),
    ("boxAl", fun _ ↦ decide (box.toNat % 32 = 0)), ("boxM", fun _ ↦ mappedAtB s box 30112), ("boxN", fun _ ↦ noWrapB box 30112), ("acc0", fun _ ↦ bytesB s box (List.replicate 16640 0)),
    ("hdr", fun _ ↦ (List.range 3).all fun c ↦ mappedAtB s (hdrAddr box c 1) 8 && wordAtB s (hdrAddr box c 2) 8 1600), ("wM", fun _ ↦ three fun w ↦ mappedAtB s w 12800 && noWrapB w 12800),
    ("masks", fun _ ↦ bytesB s (F + 3680#64) maskBytes), ("blkW", fun _ ↦ mappedAtB s (F + 528#64) 8), ("blkM", fun _ ↦ mappedAtB s b 102400), ("blkN", fun _ ↦ noWrapB b 102400),
    ("consts", fun _ ↦ (lcpiNs.all fun n ↦ bytesB s (addrOf (lcpi n)) (lcpiBytes n) && noWrapB (addrOf (lcpi n)) (lcpiBytes n).length && decide ((lcpiBytes n).length = 32 → (addrOf (lcpi n)).toNat % 32 = 0)) &&
      ((List.range 2).all fun t ↦ (List.range 4).all fun j ↦ let v : BitVec 32 := BitVec.ofNat 32 (wordVal s (jtAddr t + BitVec.ofNat 64 (4 * j)) 4)
        wordAtB s (jtAddr t + BitVec.ofNat 64 (4 * j)) 4 v.toNat && decide (jtAddr t + v.signExtend 64 = (Kraken.Labels.label! (blk ((jtTargets t).getD j 0))).toBitVec)) &&
      (List.range 2).all fun t ↦ mappedAtB s (jtAddr t) 16 && noWrapB (jtAddr t) 16),
    ("frBox", fun _ ↦ apartB (F - 8#64) 33896 box 30112), ("frBlk", fun _ ↦ apartB (F - 8#64) 33896 b 102400), ("frW", fun _ ↦ three fun w ↦ apartB (F - 8#64) 33896 w 12800),
    ("boxBlk", fun _ ↦ apartB box 30112 b 102400), ("boxW", fun _ ↦ three fun w ↦ apartB box 30112 w 12800), ("constFr", fun _ ↦ regionsApartB skipConstR [(F - 8#64, 33896), (box, 30112)]),
    ("df", fun _ ↦ dfB s)]

end

/-- **The field `p` of `StageIn`** at the stop `id`. -/
def stagePremise (key id p : String) : Premise :=
  { name := key, stops := [id], check := fun c ↦ c.at id fun s ↦ c.onHost fun h ↦ letI : Host := h
      let t := s!"F = {s.reg .rsp}, box = {s.reg .r15}, blk = {skipBlk s}, wb = {(List.range 3).map (skipWb s)}"
      (verdictOf (((stageParts s).lookup p).any (· ())) s!"r14 {s.reg .r14}; {t}", t) }

end

end ProverX64V3Clmul.Runtime.RealRun
