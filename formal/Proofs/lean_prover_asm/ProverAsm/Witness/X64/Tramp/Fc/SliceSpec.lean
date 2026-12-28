module

public import ProverAsm.Witness.X64.Tramp.Fc.SliceLoop

/-!
# `from_committed`'s slice: `FcSliceSpec`

`fcSlice_spec`: `from_committed`'s trampoline placed at `k` meets `FcSliceSpec k`. From directive
`150` with `FcSlicePre`, the loops (`sLoops_spec`) reach `653` with every word of the state the
model's word; the state is then `sliceIn` of the committed inputs (`sliceIn_at`), and memory
changed only in the state and the frame's bytes `[96, 160)` and `[192, 1408)`.
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Witness.X64.Transpose
open ProverAsm.Model.KeccakGkr.Witness (sliceIn)

public section

variable [Kraken.Labels] {m0 : MachineData}

/-- **The state at the end** is `sliceIn` of the committed inputs. -/
theorem sBufIs_of_done (hp : SPre m0) {d : MachineData} (hB : SBase m0 d) (hD : SDone m0 200 d) :
    BufIs d.dmem (sSt m0) 12800 (sliceIn (sIn m0)) := by
  intro i hi
  have hst := hp.stateNoWrap
  simp only [NoWrap, stateBytes] at hst
  have hl : i / 512 < 25 := by omega
  have hz : i / 8 % 64 < 64 := Nat.mod_lt _ (by decide)
  have hw : i % 8 < 8 := Nat.mod_lt _ (by decide)
  have he : i = 8 * (64 * (i / 512) + i / 8 % 64) + i % 8 := by omega
  have hmap : Mapped d.dmem (sSt m0 + BitVec.ofNat 64 (8 * i)) 8 := fun j hj ↦ by
    rw [Slice.add_ofNat_add]
    exact hB.mem _ (hp.state _ (by simp only [stateBytes]; omega))
  refine Slice.wordAt_of_word hmap ?_
  have := hD (i / 512) (i % 8) (i / 8 % 64) (by omega) hw hz
  rw [sSlot, ← he] at this
  rw [this, sWord, he, Slice.sliceIn_at _ hl hw hz, ← he]

/-- The bytes the loops write are the state's and the frame's `[96, 160)` and `[192, 1408)`. -/
theorem sWritten_sub (hp : SPre m0) {p : BitVec 64} (h : SWritten m0 p) :
    InRange (sSt m0) stateBytes p ∨ InRange (rspOf m0 + 96#64) 64 p ∨
      InRange (rspOf m0 + 192#64) (fcFrameBytes - 192) p := by
  have hF := hp.frameNoWrap
  simp only [NoWrap, fcFrameBytes] at hF
  rcases h with h | h | h
  · exact .inl h
  · simp only [FrameRange] at h
    have e : (rspOf m0 + 96#64).toNat = (rspOf m0).toNat + 96 :=
      Slice.toNat_add_ofNat' (x := 96) (by omega)
    exact .inr (.inl (Slice.inRange_of_toNat (by omega) (by rw [e]; omega)))
  · simp only [FrameRange, fcFrameBytes] at h
    have e : (rspOf m0 + 192#64).toNat = (rspOf m0).toNat + 192 :=
      Slice.toNat_add_ofNat' (x := 192) (by omega)
    exact .inr (.inr (Slice.inRange_of_toNat (by omega) (by rw [e]; simp only [fcFrameBytes]; omega)))

end

/-- **`from_committed`'s slice**: `FcSliceSpec` for its trampoline placed at `k`. -/
public theorem fcSlice_spec [Host] {rt : Runtime} {k : Nat} (hp : Placed fcCode k) : FcSliceSpec rt k := by
  intro Rd Wr m hin hm
  have hpre := sPre_of hm
  refine (toRun (sLoops_spec hp hpre hin)).monoR fun st ⟨hpc, hB, hD⟩ ↦ .inl ⟨hpc, ?_⟩
  exact ⟨hB.rsp, hB.rbp, hB.rbx, hB.r10, hB.df, sBufIs_of_done hpre hB hD,
    hB.same.mono fun p h ↦ sWritten_sub hpre h, hB.mem⟩

end ProverAsm.Witness.X64.Tramp.Fc
