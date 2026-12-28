module

public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.DeltaInv
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.LinksEntry

/-!
# `merge`'s links in `segments::run` (x86-64): the iterator over the table taken

hashbrown's iterator over the full buckets (`ExecOnce.MemDrop.It`) in group `G` from bit `j0`, after `v` of
them, in the ghosts `70` (R12, the group's mask), `71` (RBX, the group's buckets' end), `72` (R15, the next
group). The code takes an item off the count before it reads its bucket, so after the last one no item is left.

- `LScan`: the iterator; `LScan.start`, `LScan.nextGroup`, `LScan.item` move it;
- `LScan.bucket`: the bucket the mask gives (ghost `73`, its end).
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Merge

open NativeRustcX64 NativeRustcX64.Sym

open ProverAsm.Model.Segments (RawTable)

open ProverX64V3Clmul.Execute.SegRun (linkBucket)

open ProverX64V3Clmul.Execute.SegRun.Worker (fullBits iter_ctz ctz32_apply)

open ProverX64V3Clmul.Execute.ExecOnce.MemDrop (It lit_add sub_sub_ofNat ctzShl lview)

@[expose] public section

/-- **The iterator in group `G` from bit `j0`**, `v` items taken. -/
structure LScan (T : RawTable (List Nat)) (ctrl : BitVec 64) (g : Nat → BitVec 64) (G j0 v : Nat) :
    Prop where
  j0le : j0 ≤ 16
  it : v < (lview T).fullList.length → It (lview T) G j0 v
  mask : (g 70).toNat % 2 ^ 16 = fullBits (lview T) G >>> j0 <<< j0
  bend : g 71 = ctrl - BitVec.ofNat 64 (512 * G)
  next : g 72 = ctrl + BitVec.ofNat 64 (16 * (G + 1))

end

public section

variable {T : RawTable (List Nat)} {ctrl : BitVec 64} {g g' : Nat → BitVec 64} {G j0 v : Nat}

/-- **The start**: the first group's mask. -/
theorem LScan.start (e70 : (g 70).toNat % 2 ^ 16 = fullBits (lview T) 0) (e71 : g 71 = ctrl)
    (e72 : g 72 = ctrl + BitVec.ofNat 64 16) : LScan T ctrl g 0 0 0 where
  j0le := Nat.zero_le _
  it := It.start
  mask := by rw [Nat.shiftRight_zero, Nat.shiftLeft_zero]; exact e70
  bend := e71.trans (BitVec.sub_zero ctrl).symm
  next := e72

/-- The iterator across an edge that keeps its ghosts. -/
theorem LScan.congr (S : LScan T ctrl g G j0 v) (e70 : g' 70 = g 70) (e71 : g' 71 = g 71)
    (e72 : g' 72 = g 72) : LScan T ctrl g' G j0 v :=
  ⟨S.j0le, S.it, by rw [e70]; exact S.mask, e71.trans S.bend, e72.trans S.next⟩

/-- **The next group**, the mask empty and an item left: it is in the table, its buckets' end 512 bytes lower. -/
theorem LScan.nextGroup (S : LScan T ctrl g G j0 v) (hs : (lview T).Shape)
    (hv : v < (lview T).fullList.length) (hz : (g 70).toNat % 2 ^ 16 = 0)
    (e70 : (g' 70).toNat % 2 ^ 16 = fullBits (lview T) (G + 1))
    (e71 : g' 71 = BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551104) (g 71))
    (e72 : g' 72 = BinOp.apply .add .W64 (BitVec.ofNat 64 16) (g 72)) :
    16 * (G + 1) + 16 ≤ T.mask + 1 ∧ LScan T ctrl g' (G + 1) 0 v := by
  obtain ⟨h1, h2⟩ := (S.it hv).next hs (S.mask.symm.trans hz)
  refine ⟨h1, Nat.zero_le _, fun _ ↦ h2, ?_, ?_, ?_⟩
  · rw [e70, Nat.shiftRight_zero, Nat.shiftLeft_zero]
  · have h512 : BitVec.ofNat 64 18446744073709551104 + g 71 = g 71 - BitVec.ofNat 64 512 :=
      lit_add (k := 512) (by decide) (by norm_num) (g 71)
    show _ = ctrl - BitVec.ofNat 64 (512 * G + 512)
    rw [e71, ProverX64V3Clmul.Trace.add_apply, h512, S.bend, sub_sub_ofNat]
  · show _ = ctrl + BitVec.ofNat 64 (16 * (G + 1) + 16)
    rw [e72, ProverX64V3Clmul.Trace.add_apply, S.next, BitVec.add_comm, BitVec.add_assoc,
      ← BitVec.ofNat_add]

/-- **An item taken**: the mask gives the `v`-th full bucket `i`, and its lowest bit is cleared. -/
theorem LScan.item (S : LScan T ctrl g G j0 v) (hv : v < (lview T).fullList.length)
    (hnz : (g 70).toNat % 2 ^ 16 ≠ 0)
    (e70 : g' 70 = BinOp.apply .and .W32 (g 70) (BinOp.apply .sub .W32 (g 70) (BitVec.ofNat 64 1)))
    (e71 : g' 71 = g 71) (e72 : g' 72 = g 72) :
    let i := 16 * G + tz (g 70)
    (lview T).fullList[v]? = some i ∧ i ≤ T.mask ∧ (T.ctrl i).toNat < 0x80 ∧
      LScan T ctrl g' G (tz (g 70) + 1) (v + 1) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := iter_ctz S.mask hnz
  obtain ⟨c1, c2, c3⟩ := (S.it hv).cur h1 h2 h3 h4
  exact ⟨c1, c2, c3, h2, fun hmore ↦ (S.it hv).after h1 h2 h4 c1 hmore, by rw [e70]; exact h5,
    e71.trans S.bend, e72.trans S.next⟩

/-- **The bucket the mask gives** ends at `RBX - 32 tzcnt(R12)`, 32 bytes past its start. -/
theorem LScan.bucket (S : LScan T ctrl g G j0 v) (hnz : (g 70).toNat % 2 ^ 16 ≠ 0) :
    BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (g 71)
        (BinOp.apply .shl .W32 (UnOp.apply .ctz .W32 (g 70)) (BitVec.ofNat 64 5))) (BitVec.ofNat 64 32) =
      linkBucket ctrl (16 * G + tz (g 70)) := by
  obtain ⟨-, h2, -⟩ := iter_ctz S.mask hnz
  have hs : ∀ a b : BitVec 64, BinOp.apply .sub .W64 a b = a - b := fun a b ↦ by
    simp only [BinOp.apply, low_W64, ext_W64]
  rw [hs, hs, ctz32_apply, ctzShl _ h2, S.bend, sub_sub_ofNat, sub_sub_ofNat]
  unfold linkBucket
  congr 2
  show 512 * G + 32 * tz (g 70) + 32 = 32 * (16 * G + tz (g 70) + 1)
  ring

end

end ProverX64V3Clmul.Execute.SegRun.Top.Merge
