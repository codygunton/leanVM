module

public import ProverX64V3Clmul.Runtime.RealRun.Rows.C9C11Kit
public import ProverX64V3Clmul.Runtime.RealRun.Rows.W2Kit
public import Bridge.ProverX64V3Clmul.Code.KeccakGkr.SkipClmulSkipBlockClosure1
public import ProverX64V3Clmul.KeccakGkr.Skip.StageSpec

/-!
# C9.08 draft on a record: `SkipBlock::run` at `b51`

`ProverFv.Draft.C9.SkipAccumulate` (draft `C9Kernels.lean`, text only). From `b51` (after the `memset` of the sums) at `StageIn`, the stage reaches a stop or `b127`. The row checks `StageIn` at the first arrival at `b51`.

The variables, and how each is read from the record:

- `k : ℕ`: where the closure is placed on the record's host (`placeOf`).
- `st : MachineState`: the state at the stop.
- `F`, `box`, `blk : BitVec 64`: RSP, R15 and the word at `F + 528`.
- `wb : ℕ → BitVec 64`: the words at the box's header (`hdrAddr box c 1`).
- `sb : SkipBlock`, `block : ℕ → BitVec 64`: ghosts: the weights' and the block's words are read from memory.

What the theorem claims besides (not premises; no run decides it): from this state the stage reaches a stop or `b127` with the box's sums those of `SkipBlock::run`.
-/

namespace ProverX64V3Clmul.Runtime.RealRun.Rows

open NativeRustcX64 ProverAsm.Runtime ProverX64V3Clmul.KeccakGkr.Skip

@[expose] public section

def c908Code : List Directive := ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1.code

def rowD9_08 : Row where
  id := "C9.08d"
  thm := "ProverFv.Draft.C9.SkipAccumulate"
  work := ["C9.08d"]
  stops := [atD "b51" c908Code ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1.b51Offset]
  premises := [
    placedP "Placed" c908Code,
    { name := "pc", stops := ["b51"]
      check := fun c ↦ c.at "b51" fun s ↦ c.onHost fun h ↦ letI : Host := h
        match placeOf c908Code with
        | none => (.fails "the function is not in the program", "")
        | some k => (verdictOf (pcB s (k + ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1.b51Offset)) s!"pc {s.pc}", s!"k = {k}") },
    onStop "b51" "StageIn.rsp" ["rsp"] fun _ ↦ true,
    onStop "b51" "StageIn.frAl" ["rsp"] fun s ↦ decide (regNat s "rsp" % 32 = 0),
    onStop "b51" "StageIn.frM" ["rsp"] fun s ↦ mappedAtB s (reg64 s "rsp" - 8) 33896,
    onStop "b51" "StageIn.frN" ["rsp"] fun s ↦ decide ((reg64 s "rsp" - 8).toNat + 33896 ≤ 2 ^ 64),
    onStop "b51" "StageIn.r15" ["r15"] fun _ ↦ true,
    onStop "b51" "StageIn.r14" ["r14", "rsp"] fun s ↦ decide (reg64 s "r14" = reg64 s "rsp" + 3816),
    onStop "b51" "StageIn.boxAl" ["r15"] fun s ↦ decide (regNat s "r15" % 32 = 0),
    onStop "b51" "StageIn.boxM" ["r15"] fun s ↦ mappedAtB s (reg64 s "r15") 30112,
    onStop "b51" "StageIn.boxN" ["r15"] fun s ↦ noWrapB (reg64 s "r15") 30112,
    onStop "b51" "StageIn.acc0" ["r15"] fun s ↦ bytesB s (reg64 s "r15") (List.replicate 16640 0),
    onStop "b51" "StageIn.hdr" ["r15"] fun s ↦ (List.range 3).all fun c ↦
      mappedAtB s (hdrAddr (reg64 s "r15") c 1) 8 && wordVal s (hdrAddr (reg64 s "r15") c 2) 8 == 1600,
    onStop "b51" "StageIn.w" ["r15"] fun s ↦ (List.range 3).all fun c ↦
      let wb := BitVec.ofNat 64 (wordVal s (hdrAddr (reg64 s "r15") c 1) 8); mappedAtB s wb 12800,
    onStop "b51" "StageIn.wM" ["r15"] fun s ↦ (List.range 3).all fun c ↦
      let wb := BitVec.ofNat 64 (wordVal s (hdrAddr (reg64 s "r15") c 1) 8); mappedAtB s wb 12800 && noWrapB wb 12800,
    onStop "b51" "StageIn.masks" ["rsp"] fun s ↦ bytesB s (reg64 s "rsp" + 3680) maskBytes,
    onStop "b51" "StageIn.blkW" ["rsp"] fun s ↦ mappedAtB s (reg64 s "rsp" + 528) 8,
    onStop "b51" "StageIn.block" ["rsp"] fun s ↦ mappedAtB s (BitVec.ofNat 64 (wordVal s (reg64 s "rsp" + 528) 8)) 102400,
    onStop "b51" "StageIn.blkM" ["rsp"] fun s ↦ mappedAtB s (BitVec.ofNat 64 (wordVal s (reg64 s "rsp" + 528) 8)) 102400,
    onStop "b51" "StageIn.blkN" ["rsp"] fun s ↦ noWrapB (BitVec.ofNat 64 (wordVal s (reg64 s "rsp" + 528) 8)) 102400,
    { name := "StageIn.consts", stops := ["b51"]
      check := fun c ↦ c.at "b51" fun s ↦ c.onHost fun h ↦ letI : Host := h
        (verdictOf ((lcpiNs.all fun n ↦ bytesB s (Kraken.label! (lcpi n)).toBitVec (lcpiBytes n) && noWrapB (Kraken.label! (lcpi n)).toBitVec (lcpiBytes n).length &&
            (decide ((lcpiBytes n).length ≠ 32) || decide ((Kraken.label! (lcpi n)).toBitVec.toNat % 32 = 0))) &&
          ((List.range 2).all fun t ↦ (List.range 4).all fun j ↦
            let v : BitVec 32 := BitVec.ofNat 32 (wordVal s (jtAddr t + BitVec.ofNat 64 (4 * j)) 4)
            mappedAtB s (jtAddr t + BitVec.ofNat 64 (4 * j)) 4 && decide (jtAddr t + v.signExtend 64 = (Kraken.label! (blk ((jtTargets t).getD j 0))).toBitVec)) &&
          (List.range 2).all fun t ↦ mappedAtB s (jtAddr t) 16 && noWrapB (jtAddr t) 16) "a constant or a jump table entry differs", "") },
    onStop "b51" "StageIn.frBox" ["rsp", "r15"] fun s ↦ apartB (reg64 s "rsp" - 8) 33896 (reg64 s "r15") 30112,
    onStop "b51" "StageIn.frBlk" ["rsp"] fun s ↦ apartB (reg64 s "rsp" - 8) 33896 (BitVec.ofNat 64 (wordVal s (reg64 s "rsp" + 528) 8)) 102400,
    onStop "b51" "StageIn.frW" ["rsp", "r15"] fun s ↦ (List.range 3).all fun c ↦
      apartB (reg64 s "rsp" - 8) 33896 (BitVec.ofNat 64 (wordVal s (hdrAddr (reg64 s "r15") c 1) 8)) 12800,
    onStop "b51" "StageIn.boxBlk" ["rsp", "r15"] fun s ↦ apartB (reg64 s "r15") 30112 (BitVec.ofNat 64 (wordVal s (reg64 s "rsp" + 528) 8)) 102400,
    onStop "b51" "StageIn.boxW" ["r15"] fun s ↦ (List.range 3).all fun c ↦
      apartB (reg64 s "r15") 30112 (BitVec.ofNat 64 (wordVal s (hdrAddr (reg64 s "r15") c 1) 8)) 12800,
    { name := "StageIn.constFr", stops := ["b51"]
      check := fun c ↦ c.at "b51" fun s ↦ c.onHost fun h ↦ letI : Host := h
        (verdictOf ((lcpiNs.all fun n ↦ apartB (Kraken.label! (lcpi n)).toBitVec (lcpiBytes n).length (reg64 s "rsp" - 8) 33896 &&
            apartB (Kraken.label! (lcpi n)).toBitVec (lcpiBytes n).length (reg64 s "r15") 30112) &&
          (List.range 2).all fun t ↦ apartB (Kraken.label! (skipJt t)).toBitVec 16 (reg64 s "rsp" - 8) 33896 &&
            apartB (Kraken.label! (skipJt t)).toBitVec 16 (reg64 s "r15") 30112) "a constant meets the frame or the box", "") },
    C9C11.keyed (dfAt "b51" "") "StageIn.df"]

end

end ProverX64V3Clmul.Runtime.RealRun.Rows
