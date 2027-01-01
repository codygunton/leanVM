module

public import ProverX64V3Clmul.Execute.SegWalk.Keccak.Row.Walks
public import ProverX64V3Clmul.Execute.SegWalk.RowKit.Run

/-!
# `walk::<Segment>`'s `KECCAK` handler (x86-64), `row(5)`: table `5`'s facts and walks

`keccakOk` table `5`'s facts; `keccakD` its drain's walks, `keccakR` its row's (`RowKit.DWD`,
`RowKit.DWR`), from `Keccak.Row.Walks`. The new chunk's walks are not the kit's (`DW`): `push_mut`
pushes it (`Keccak.Row.Push`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Keccak.Row

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegWalk.RowKit

public section

/-- `176 x` at 64 bits, as `imulq $176` forms it. -/
theorem mul176_eval [Kraken.Labels] {E : Env} {x : Sym} {n : Nat}
    (hx : x.eval E = BitVec.ofNat 64 n) :
    (mkBin .mul .W64 x (.lit 176)).eval E = BitVec.ofNat 64 (176 * n) := by
  rw [eval_mkBin]
  show BinOp.apply .mul .W64 (x.eval E) (BitVec.ofNat 64 176) = _
  rw [hx]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [Nat.mul_comm, BitVec.ofNat_mul]

/-- **Table `5`'s facts.** -/
theorem keccakOk : keccakT.Ok where
  ht := by decide
  hoff := rfl
  hrb := rfl
  rowOff_eval _ _ _ hx _ := mul176_eval hx
  hdv := by decide

/-- **Table `5`'s drain's walks.** -/
def keccakD : DWD keccakT where
  jt := jt
  tag0 := wTag.S0
  tag1 := wTag.S1
  loop0 := wLoop.S0
  loop1 := wLoop.S1
  grown := wGrown.S0
  body := wBody.S0
  wTag := wTag
  wLoop := wLoop
  wGrown := wGrown
  wBody := wBody
  ok := ok_drain
  born := ok_bornD
  mTag := mem_tag
  mBody := mem_body

/-- **Table `5`'s row's walks.** -/
def keccakR : DWR keccakT where
  jt := jt
  hdr0 := wHdr.S0
  hdr1 := wHdr.S1
  row := wRow.S0
  wHdr := wHdr
  wRow := wRow
  ok := ok_row
  born := ok_bornR
  mRow := mem_row
  mFld := mem_fld
  rsp := rsp_row

/-- **The row's push to 8256**, its length raised: before the pc's step. -/
def keccakIn : RowTo keccakT rowIn where
  jt := jt
  row := wRowIn.S0
  wRow := wRowIn
  rs := rfl
  noAl := ⟨rfl, rfl⟩
  ok := ok_rowIn.1
  cov := ok_rowIn.2
  born := keccakR.hb_row
  mRow := mem_rowIn
  mFld := mem_fldIn

end

end ProverX64V3Clmul.Execute.SegWalk.Keccak.Row
