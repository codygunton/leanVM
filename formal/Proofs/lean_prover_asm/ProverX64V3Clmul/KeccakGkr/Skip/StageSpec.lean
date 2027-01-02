module

public import ProverX64V3Clmul.KeccakGkr.Skip.Contract
public import ProverX64V3Clmul.KeccakGkr.Skip.Reduce
public import ProverX64V3Clmul.KeccakGkr.Skip.RunGroup.Model

/-!
# `SkipBlock::run` on a task's block: the interface (x86-64)

Each task of the claim loop runs `SkipBlock::run` (`skip_clmul.rs:113`) on the block
`Witness::layer` returned, from `b51` (after the `memset` of the sums) to `b127` (the reductions):
the five rows, their sixteen slice groups staged (`kernels::embed`), each through `run_group`.

- `SkipConsts`: the function's read-only constants in memory, `.LCPI236_1` to `.LCPI236_15` and the
  jump tables (`JtAt`).
- `StageIn`: the state at `b51`.
- `StageSpec k`: from `b51` at `StageIn` to `b127` with the box's sums `SkipBlock.run`'s
  (`AccAt`), memory kept but for the box's first `30016` bytes and the frame's scratch words.
-/

namespace ProverX64V3Clmul.KeccakGkr.Skip

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Model.KeccakGkr.Clmul
open ProverX64V3Clmul.KeccakGkr.SkipClmulSkipBlockClosure1

@[expose] public section

/-- **The function's read-only constants in `d`**: each `.LCPI236_<n>` its bytes, the 32-byte ones
`32`-aligned, none wrapping around; the jump tables' entries (`JtAt`), their `16` bytes each not
wrapping around. -/
def SkipConsts [Kraken.Labels] (d : DataMem) : Prop :=
  (∀ n ∈ lcpiNs, BytesAt d (addrOf (lcpi n)) (lcpiBytes n) ∧ NoWrap (addrOf (lcpi n)) (lcpiBytes n).length ∧
    ((lcpiBytes n).length = 32 → (addrOf (lcpi n)).toNat % 32 = 0)) ∧
  JtAt d ∧ ∀ t < 2, Mapped d (jtAddr t) 16 ∧ NoWrap (jtAddr t) 16

/-- Jump table `t`'s address, as the contract names it. -/
theorem addrOf_skipJt [Kraken.Labels] (t : Nat) : addrOf (skipJt t) = jtAddr t := rfl

/-- The frame's words a task keeps across `SkipBlock::run`, at `F` plus: the totals' buffer (`16`),
the task closure and the claim's end (`240`, `248`), the slot, the row, the next task and the totals'
length (`464` to `488`), the block and `posix_memalign`'s out word, which the runtime may own
(`528`, `536`), the masks (`3680` to `3744`). -/
def StageKeep (F p : BitVec 64) : Prop :=
  InRange (F + 16#64) 8 p ∨ InRange (F + 240#64) 16 p ∨ InRange (F + 464#64) 32 p ∨
    InRange (F + 528#64) 16 p ∨ InRange (F + 3680#64) 64 p

/-- The masks `b43` stores at `F + 3680`: `.LCPI236_10`'s two bytes, then `.LCPI236_5`'s, broadcast
to `32` bytes each (`_mm256_set1_epi16(0xff00)`, `(0x00ff)`). -/
def maskBytes : List UInt8 :=
  (List.replicate 16 [0, 255]).flatten ++ (List.replicate 16 [255, 0]).flatten

/-- **The state at `b51`**: RSP `F` (`32`-aligned, the frame's `33896` bytes from `F - 8`), R15 the
box `box` (`32`-aligned, `30112` bytes, its sums' `16640` zero), R14 `F + 3816`; the masks at
`F + 3680`; the box's vector headers at `30016` pointing to the weights `wb c` (`1600` words,
`sb`'s weights); the block `blk` at `F + 528`, its `12800` words `block`; the constants; the
regions apart where the run writes; the direction flag clear. -/
structure StageIn [Kraken.Labels] (m : MachineData) (F box blk : BitVec 64) (wb : ℕ → BitVec 64)
    (sb : SkipBlock) (block : ℕ → BitVec 64) : Prop where
  rsp : rspOf m = F
  frAl : F.toNat % 32 = 0
  frM : Mapped m.dmem (F - 8#64) 33896
  frN : (F - 8#64).toNat + 33896 ≤ 2 ^ 64
  r15 : reg m .r15 = box
  r14 : reg m .r14 = F + 3816#64
  boxAl : box.toNat % 32 = 0
  boxM : Mapped m.dmem box 30112
  boxN : NoWrap box 30112
  acc0 : ∀ i < 16640, m.dmem.get? (box + BitVec.ofNat 64 i) = some 0
  hdr : ∀ c < 3, WordAt m.dmem (hdrAddr box c 1) 8 (wb c).toNat ∧ WordAt m.dmem (hdrAddr box c 2) 8 1600
  w : ∀ c < 3, ∀ j < 1600,
    WordAt m.dmem (wb c + BitVec.ofNat 64 (8 * j)) 8 ((sb.weights c).getD j 0).toNat
  wM : ∀ c < 3, Mapped m.dmem (wb c) 12800 ∧ NoWrap (wb c) 12800
  masks : BytesAt m.dmem (F + 3680#64) maskBytes
  blkW : WordAt m.dmem (F + 528#64) 8 blk.toNat
  block : ∀ i < 12800, WordAt m.dmem (blk + BitVec.ofNat 64 (8 * i)) 8 (block i).toNat
  blkM : Mapped m.dmem blk 102400
  blkN : NoWrap blk 102400
  consts : SkipConsts m.dmem
  frBox : Apart (F - 8#64) 33896 box 30112
  frBlk : Apart (F - 8#64) 33896 blk 102400
  frW : ∀ c < 3, Apart (F - 8#64) 33896 (wb c) 12800
  boxBlk : Apart box 30112 blk 102400
  boxW : ∀ c < 3, Apart box 30112 (wb c) 12800
  constFr : ∀ p, SkipConstFp p → ¬ InRange (F - 8#64) 33896 p ∧ ¬ InRange box 30112 p
  df : m.df = false

/-- **`SkipBlock::run` from `b51` to `b127`**, placed at `k`: from `StageIn`, to `b127` with
RSP, RBP and R15 kept, the direction flag clear, the box's sums those of `SkipBlock::run` on the
block from `sb` (`embedR`, `avx2::embed`), memory mapped as it was and kept but for the box's first
`30016` bytes and the frame's bytes outside `StageKeep`. -/
def StageSpec [Host] (k : Nat) : Prop :=
  ∀ (st : MachineState) (F box blk : BitVec 64) (wb : ℕ → BitVec 64) (sb : SkipBlock)
    (block : ℕ → BitVec 64), st.pc = Host.addrOf (k + b51Offset) →
    StageIn st.data F box blk wb sb block →
    Eventually (step1 Host.exe) (fun st' ↦
      st'.pc = Host.addrOf (k + b127Offset) ∧ rspOf st'.data = F ∧ reg st'.data .r15 = box ∧
      reg st'.data .rbp = reg st.data .rbp ∧ st'.data.df = false ∧
      AccAt st'.data.dmem box (sb.run embedR block) ∧ Kept st.data.dmem st'.data.dmem ∧
      ∀ p, ¬ InRange box 30016 p → ¬ (InRange (F - 8#64) 33896 p ∧ ¬ StageKeep F p) →
        st'.data.dmem.get? p = st.data.dmem.get? p) st

/-- **`StageSpec` under the run `C`**, which may write the first `6304` bytes of the frame and the box, and reads these, the weights, the block and the constants. -/
def StageSpecW [Host] (C : Conf) (k : Nat) : Prop :=
  ∀ (st : MachineState) (F box blk : BitVec 64) (wb : ℕ → BitVec 64) (sb : SkipBlock)
    (block : ℕ → BitVec 64), st.pc = Host.addrOf (k + b51Offset) →
    StageIn st.data F box blk wb sb block →
    (∀ p, InRange F 6304 p ∨ InRange box 30112 p → C.Rd p ∧ C.Wr p) →
    (∀ p, (∃ c < 3, InRange (wb c) 12800 p) ∨ InRange blk 102400 p ∨ SkipConstFp p → C.Rd p) →
    Eventually C.tr (fun st' ↦
      st'.pc = Host.addrOf (k + b127Offset) ∧ rspOf st'.data = F ∧ reg st'.data .r15 = box ∧
      reg st'.data .rbp = reg st.data .rbp ∧ st'.data.df = false ∧
      AccAt st'.data.dmem box (sb.run embedR block) ∧ Kept st.data.dmem st'.data.dmem ∧
      ∀ p, ¬ InRange box 30016 p → ¬ (InRange (F - 8#64) 33896 p ∧ ¬ StageKeep F p) →
        st'.data.dmem.get? p = st.data.dmem.get? p) st

end

end ProverX64V3Clmul.KeccakGkr.Skip
