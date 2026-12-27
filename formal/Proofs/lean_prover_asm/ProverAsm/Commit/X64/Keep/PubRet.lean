module

public import ProverAsm.Commit.X64.Absorb.LeadGap
public import ProverAsm.Commit.X64.Keep.PubBack
import all ProverAsm.Commit.X64.Absorb.Exit
import ProverAsm.Heavy

/-!
# The return of a sink call whose task is done

The claim's task is at the place `.done` at boundary `3` (`SinkAt3`): the block's arrival did not fill the unit, or the
block was the whole level of the cut. The machine then has only returns to do: `complete`'s (`cXa_exitR`), if it is
still in `complete`, and `absorb`'s epilogue. The sink's closure called `absorb` with a jump, so `absorb`'s return is
the sink's.

- `cC_at`, `cC_exitR`: `absorb`'s epilogue from the frame alone. No node, counter or flag is compared with the entry's.
- `climbBack_exitR`: both returns, from the snapshot of a boundary `SinkClimb`. The steps read the call's stack, the
  builder's header and `memcpy`'s GOT slot, and write only the call's stack (`backRd`). `xaddBack_exitR`: from boundary
  `3`'s snapshot.
- `SinkRet`: the call returned. `sinkRet_done` is the field `done` of `SinkCodeSteps`, `sinkRet_stable` the field
  `stable`, and the structure's field `rep` the field `rep`.
- `sinkClimb_exit`: from a boundary `SinkClimb` with the task done to `SinkRet`, in the model's state there.
  `sinkAt3_exit`: from boundary `3`.
- `sinkAt3_seg_done`, `sinkRet_seg`: these runs as segments. There is no atomic step in them, so they use the third end
  of the field `seg`. That end has no condition `b + 1 < segs.length`, so it can be the end of the last segment too.
  A model's step of a task that is done changes nothing (`pSegs_held`). So segment `3` is the run of both returns, and
  each later segment has no machine step: `SinkRet` holds at each boundary from `4` to the last one.

Not here: the run from boundary `3` with the task at a node.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.MerkleInst ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.Merkle ProverAsm.Model.Merkle
open ProverAsm.Bus.X64.Coarsen (usize_known)

@[expose] public section

/-- A property of each byte of a frame, return address included, holds of a byte below the return address. -/
theorem range_frame {W : BitVec 64 → Prop} {a q : BitVec 64} {F : Nat} (h : InRange a F q)
    (hW : ∀ j < F + 8, W (a + BitVec.ofNat 64 j)) : W q := by
  have h1 := hW (q - a).toNat (Nat.lt_of_lt_of_le h (Nat.le_add_right F 8))
  rwa [← ProverAsm.Runtime.eq_add_of_inRange h] at h1

/-- The `F` bytes below the return address are of the call's scratch stack. -/
theorem scratch_low {m : MachineData} {Ss F : Nat} {q : BitVec 64} (hF : F ≤ Ss) (hS : Ss < 2 ^ 64)
    (h : InRange (rspOf m - BitVec.ofNat 64 F) F q) : scratch m Ss q := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hF
  have h3 : ∀ t y : BitVec 64, q - (t - y) = q - t + y := fun t y ↦ by bv_omega
  have hx : ∀ r x y : BitVec 64, q - (r - (x + y)) = q - (r - x) + y := fun r x y ↦ by
    have h4 : r - (x + y) = r - x - y := by bv_omega
    rw [h4, h3]
  have hd : d < 2 ^ 64 := by omega
  have hm := Nat.mod_le ((q - (rspOf m - BitVec.ofNat 64 F)).toNat + d) (2 ^ 64)
  unfold InRange at h
  unfold scratch InRange
  rw [BitVec.ofNat_add, hx, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hd]
  omega

/-! ## `absorb`'s epilogue -/

/-- The epilogue's walk without the header's `OnceLock` has the same leaf: it reads no byte of it, and stores to neither
the builder nor `memcpy`'s slot. -/
theorem wCGap : runGap Absorb.headGap ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code
    (jumpTable ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code) Absorb.cuts Absorb.cC.i Absorb.cC.S =
      run ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code
        (jumpTable ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code) Absorb.cuts Absorb.cC.i Absorb.cC.S := by
  rw [Absorb.wC]; decide +kernel

/-- `cC` reads no memory. -/
theorem cC_memFree : MemFree Absorb.cC := by decide +kernel

/-- `cC`'s words: the frame's (region `0`) and `memcpy`'s GOT slot (region `2`). -/
theorem cC_words : ∀ w ∈ Absorb.cC.words,
    (w.r = 0 ∧ w.off + w.n ≤ Absorb.fsz + 8) ∨ (w.r = 2 ∧ w.off + w.n ≤ 8) := by
  decide +kernel

section
variable [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {rel : Option (BitVec 64 → Prop)}

/-- The regions of `cC`, from the machine's entry facts there. -/
theorem cC_regions {st : MachineState} (hA : At2 k m0 Absorb.fsz Out H Absorb.cC P g st rel) :
    Absorb.cC.regions g =
      [(rspOf m0 - BitVec.ofNat 64 Absorb.fsz, Absorb.fsz + 8), (reg m0 .rdi, 328), (gotAddr "memcpy", 8)] := by
  have h18 : g 18 = gotAddr "memcpy" := by
    rw [← Env.base_eq (show (Absorb.cC.envAt k g st.data).regions[2]? = some (g 18, 8) from rfl)]
    exact hA.m.labels _ 2 rfl
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 Absorb.fsz := by rw [← hA.fixed.base, BitVec.add_sub_cancel]
  show [(g 17, Absorb.fsz + 8), (g 5, 328), (g 18, (8 : Nat))] = _
  rw [h17, h18, show (5 : Nat) = Reg64.rdi.idx from rfl, hA.fixed.regs .rdi]

/-- **`absorb` at its epilogue, in the memory `M`.** The cut held in the state `st`, in some memory of the past. `M` has
the same frame (`hfr`) and the same GOT slot (`hgot`), and the builder's header is mapped in it (`hhdr`). The entry's
memory is `M`. -/
theorem cC_at {st : MachineState} (hA : At2 k m0 Absorb.fsz Out H Absorb.cC P g st rel) {M : DataMem}
    (hfr : ∀ i < Absorb.fsz + 8, M.get? (rspOf m0 - BitVec.ofNat 64 Absorb.fsz + BitVec.ofNat 64 i) =
      st.data.dmem.get? (rspOf m0 - BitVec.ofNat 64 Absorb.fsz + BitVec.ofNat 64 i))
    (hgot : ∀ i < 8, M.get? (gotAddr "memcpy" + BitVec.ofNat 64 i) =
      st.data.dmem.get? (gotAddr "memcpy" + BitVec.ofNat 64 i))
    (hhdr : ∀ i < 328, (M.get? (reg m0 .rdi + BitVec.ofNat 64 i)).isSome) :
    At2 k { m0 with dmem := M } Absorb.fsz (fun a ↦ ¬ InRegions (Absorb.cC.regions g) a) (fun _ _ ↦ False)
      Absorb.cC (fun _ _ ↦ True) g ⟨{ st.data with dmem := M }, st.pc⟩ rel := by
  have hreg := cC_regions hA
  have hE : (Absorb.cC.envAt k g st.data).regions = Absorb.cC.regions g := rfl
  have hret0 : word st.data.dmem (rspOf m0) = g 16 := by
    have hb0 : (Absorb.cC.envAt k g st.data).regions[0]? = some (g 17, Absorb.fsz + 8) := rfl
    have hu := usize_known hA.m hA.m hb0 (off := Absorb.fsz) (v := .var 16) (by decide) (by decide)
      (fun _ _ ↦ rfl)
    rw [hA.fixed.base] at hu
    rw [ProverAsm.Bus.X64.word_of_usizeAt hu, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  have hret : word M (rspOf m0) = g 16 := by
    refine (word_same fun i hi ↦ ?_).trans hret0
    have h1 := hfr (Absorb.fsz + i) (by omega)
    rwa [frame_ret] at h1
  refine At2.toRel (At2.reanchor (Out' := fun a ↦ ¬ InRegions (Absorb.cC.regions g) a) (H' := fun _ _ ↦ False)
    (P' := fun _ _ ↦ True) hA cC_memFree (fun r b n hb i hi ↦ ?_) (fun w hw i hi ↦ ?_) hret
    (fun r b n hb _ i hi h ↦ h ⟨_, List.mem_of_getElem? hb, ProverAsm.Runtime.inRange_add hi⟩)
    (fun r hr ↦ by cases hr) trivial)
  · have hmap := hA.wf.mapped r b n (by rw [hE]; exact hb) i hi
    rw [hreg] at hb
    match r, hb with
    | 0, hb => cases hb; rw [hfr i hi]; exact hmap
    | 1, hb => cases hb; exact hhdr i hi
    | 2, hb => cases hb; rw [hgot i hi]; exact hmap
    | _ + 3, hb => simp at hb
  · rcases cC_words w hw with ⟨hr, hn⟩ | ⟨hr, hn⟩
    · rw [hr, Env.base_eq (b := rspOf m0 - BitVec.ofNat 64 Absorb.fsz) (n := Absorb.fsz + 8)
        (by rw [hE, hreg]; rfl)]
      exact hfr _ (by omega)
    · rw [hr, Env.base_eq (b := gotAddr "memcpy") (n := 8) (by rw [hE, hreg]; rfl)]
      exact hgot _ (by omega)

/-- **`absorb`'s epilogue, from the frame alone.** The walk reads the frame, the builder's header without its
`OnceLock` and `memcpy`'s GOT slot, and writes the frame alone, under each step relation that takes such steps. -/
theorem cC_exitR {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop}
    (hlift : ∀ s Q, step1Acc Rd Wr Host.exe s Q → tr s Q)
    (hk : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code k) {st : MachineState}
    (hA : At2 k m0 Absorb.fsz Out H Absorb.cC P g st rel) (hd : st.data.dmem = m0.dmem) (hdf : st.data.df = false)
    (hS0 : Absorb.fsz ≤ (rspOf m0).toNat)
    (hfr : ∀ i < Absorb.fsz + 8, Rd (rspOf m0 - BitVec.ofNat 64 Absorb.fsz + BitVec.ofNat 64 i) ∧
      Wr (rspOf m0 - BitVec.ofNat 64 Absorb.fsz + BitVec.ofNat 64 i))
    (hhdr : ∀ i < 328, i < 288 ∨ 312 ≤ i → Rd (reg m0 .rdi + BitVec.ofNat 64 i))
    (hgot : ∀ i < 8, Rd (gotAddr "memcpy" + BitVec.ofNat 64 i)) :
    Eventually tr (RetOver (InRange (rspOf m0 - BitVec.ofNat 64 Absorb.fsz) Absorb.fsz) m0) st := by
  have hreg := cC_regions hA
  have hin : Absorb.headGap.In Rd Wr (Absorb.cC.envAt k g st.data) := by
    intro r b n hb i hi
    change (Absorb.cC.regions g)[r]? = some (b, n) at hb
    rw [hreg] at hb
    match r, hb with
    | 0, hb => cases hb; exact ⟨fun _ ↦ (hfr i hi).1, fun _ ↦ (hfr i hi).2⟩
    | 1, hb => cases hb; exact ⟨fun h ↦ hhdr i hi (h rfl), fun h ↦ (h (by decide)).elim⟩
    | 2, hb => cases hb; exact ⟨fun _ ↦ hgot i hi, fun h ↦ (h (by decide)).elim⟩
    | _ + 3, hb => simp at hb
  refine At2.walkGap hlift hk hA (Absorb.headGap_fits (k := k) (A := Absorb.cC) (d := st.data) hreg rfl) hin
    (cuts := Absorb.cuts) (jt := jumpTable ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code) (wCGap.trans Absorb.wC)
    ⟨trivial, trivial⟩
    ⟨fun s ⟨hm, _, hpc⟩ ↦ .done _ ?_, trivial⟩
  obtain ⟨h1, h2, h3⟩ := hA.fixed.exit hm hpc Absorb.eR_ok
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 Absorb.fsz := by rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have hnw : NoWrap (g 17) Absorb.fsz := by
    have := (rspOf m0).isLt
    unfold NoWrap
    rw [h17, toNat_sub_ofNat hS0]
    omega
  have hs : SameOutside st.data.dmem s.data.dmem (InRange (g 17) Absorb.fsz) :=
    frame_same hm hA.wf (sz := Absorb.fsz + 8) rfl hnw Absorb.eR_ww
  have hkp : Kept st.data.dmem s.data.dmem := hm.kept_ro hA.wf
  rw [h17, hd] at hs
  rw [hd] at hkp
  exact ⟨h1, h2, h3, (show s.data.df = st.data.df from hm.df).trans hdf, hkp, hs⟩

end

/-! ## Both returns, from the snapshot -/

section
variable [Host] {rt : Runtime} {S Ss Sc S0 : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {pin : JPins} {cx : Ctx} {a : BitVec 64} {w : Nat}

/-- **`absorb`'s epilogue in the memory now.** `absorb` is at its epilogue in the memory `dF`, a memory of the model's
alone (`RetIn`) or one of the past. The memory now has the same frame, its GOT slot is `memcpy`'s, and the builder's
header is mapped in it. -/
theorem absorbEnd_exitR {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop}
    (hlift : ∀ s Q, step1Acc Rd Wr Host.exe s Q → tr s Q) {ka : Nat}
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka) {σ₀ : RtState} {m1 : MachineData}
    {b : Builder} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K} {s : MachineState}
    {dF : DataMem} (hE : AbsorbEnd rt Ss ka σ₀ m1 b pin fp done first xs ⟨{ s.data with dmem := dF }, s.pc⟩)
    (hsame : ∀ i < Absorb.fsz + 8, s.data.dmem.get? (rspOf m1 - BitVec.ofNat 64 Absorb.fsz + BitVec.ofNat 64 i) =
      dF.get? (rspOf m1 - BitVec.ofNat 64 Absorb.fsz + BitVec.ofNat 64 i))
    (hgw : WordAt s.data.dmem (gotAddr "memcpy") 8 (Kraken.label! "memcpy").toBitVec.toNat)
    (hmap : ∀ i < 328, (s.data.dmem.get? (reg m1 .rdi + BitVec.ofNat 64 i)).isSome)
    (hS0 : Absorb.fsz ≤ (rspOf m1).toNat)
    (hfr : ∀ i < Absorb.fsz + 8, Rd (rspOf m1 - BitVec.ofNat 64 Absorb.fsz + BitVec.ofNat 64 i) ∧
      Wr (rspOf m1 - BitVec.ofNat 64 Absorb.fsz + BitVec.ofNat 64 i))
    (hhdr : ∀ i < 328, i < 288 ∨ 312 ≤ i → Rd (reg m1 .rdi + BitVec.ofNat 64 i))
    (hgot : ∀ i < 8, Rd (gotAddr "memcpy" + BitVec.ofNat 64 i)) :
    Eventually tr (RetOver (InRange (rspOf m1 - BitVec.ofNat 64 Absorb.fsz) Absorb.fsz)
      { m1 with dmem := s.data.dmem }) s := by
  obtain ⟨g, hA⟩ := hE
  obtain ⟨-, -, hdf, -, -, ⟨σ₂, _, hσ, -⟩, -⟩ := hA.p
  have h1 := (hσ.2.2.1.1 "memcpy" (by decide)).1
  have hB := cC_at hA (M := s.data.dmem) hsame
    (fun i hi ↦ (ProverAsm.Runtime.WordAt.byte hgw hi).trans (ProverAsm.Runtime.WordAt.byte h1 hi).symm) hmap
  exact cC_exitR (st := s) (m0 := { m1 with dmem := s.data.dmem }) hlift hpa hB rfl hdf hS0 hfr hhdr hgot

/-- **What the two returns read**: the call's stack, the builder's header without its `OnceLock` and
`memcpy`'s GOT slot. They write the call's stack alone. -/
def backRd [Kraken.Labels] (Ss : Nat) (m0 m : MachineData) (q : BitVec 64) : Prop :=
  scratchRet m Ss q ∨ Absorb.headO (frameAt m0 1344) q ∨ InRange (gotAddr "memcpy") 8 q

/-- **The call returns**, from a snapshot (`ClimbBack`) with the task done, in the memory of `st`. That memory is as in
the snapshot on the call's stack alone. The premises on it are the stack's place, the GOT slot and the mapped
header. -/
theorem climbBack_exitR {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop}
    (hlift : ∀ s Q, step1Acc Rd Wr Host.exe s Q → tr s Q) {ka kq i : Nat}
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq) {m : MachineData}
    {st : MachineState} (hb : ClimbBack rt Ss Sc S0 m0 msg pin cx ka kq w i m .done st)
    (hF : Absorb.fsz + Complete.fsz ≤ Ss) (hst : Ss ≤ (rspOf m).toNat)
    (hgw : WordAt st.data.dmem (gotAddr "memcpy") 8 (Kraken.label! "memcpy").toBitVec.toNat)
    (hgo : ∀ j < 8, ¬ scratchRet m Ss (gotAddr "memcpy" + BitVec.ofNat 64 j))
    (hhdr : ∀ j < 328, (st.data.dmem.get? (frameAt m0 1344 + BitVec.ofNat 64 j)).isSome)
    (hRd : ∀ q, backRd Ss m0 m q → Rd q) (hWr : ∀ q, scratchRet m Ss q → Wr q) :
    Eventually tr (RetOver (scratch m Ss) { m with dmem := st.data.dmem }) st := by
  obtain ⟨d, dc, σ₀, b, fp, done, m1, -, hT, h5, -, hcase⟩ := hb
  have hA0 : Absorb.fsz = 16528 := rfl
  have hC0 : Complete.fsz = 112 := rfl
  have hrsp : rspOf m1 = rspOf m := (Sink.rspOf_tail hT).trans rfl
  have hlt : Ss < 2 ^ 64 := Nat.lt_of_le_of_lt hst (rspOf m).isLt
  have hsa : ∀ j < Absorb.fsz + 8,
      scratchRet m Ss (rspOf m1 - BitVec.ofNat 64 Absorb.fsz + BitVec.ofNat 64 j) := fun j hj ↦ by
    rw [hrsp]; exact scratchRet_frame (by omega) hj
  have hsf : ∀ j < Absorb.fsz + 8,
      absorbFrame m (rspOf m1 - BitVec.ofNat 64 Absorb.fsz + BitVec.ofNat 64 j) := fun j hj ↦ by
    rw [hrsp]; exact ProverAsm.Runtime.inRange_add hj
  have hS1 : Absorb.fsz ≤ (rspOf m1).toNat := by rw [hrsp]; omega
  have hrh : ∀ j < 328, j < 288 ∨ 312 ≤ j → Rd (reg m1 .rdi + BitVec.ofNat 64 j) := fun j hj ho ↦ by
    rw [h5]; exact hRd _ (Or.inr (Or.inl (Absorb.headO_add hj ho)))
  -- from `absorb`'s epilogue, in a memory that is as in `st` but for the call's stack below `absorb`'s frame
  have hend : ∀ (s : MachineState) (dF : DataMem),
      AbsorbEnd rt Ss ka σ₀ m1 b pin fp done (callRow cx m0 msg pin w i) (callRows cx m0 msg pin w i)
        ⟨{ s.data with dmem := dF }, s.pc⟩ →
      (∀ j < Absorb.fsz + 8, s.data.dmem.get? (rspOf m1 - BitVec.ofNat 64 Absorb.fsz + BitVec.ofNat 64 j) =
        st.data.dmem.get? (rspOf m1 - BitVec.ofNat 64 Absorb.fsz + BitVec.ofNat 64 j)) →
      (∀ j < Absorb.fsz + 8, dF.get? (rspOf m1 - BitVec.ofNat 64 Absorb.fsz + BitVec.ofNat 64 j) =
        st.data.dmem.get? (rspOf m1 - BitVec.ofNat 64 Absorb.fsz + BitVec.ofNat 64 j)) →
      Kept st.data.dmem s.data.dmem → SameOutside st.data.dmem s.data.dmem (scratch m Ss) →
      Eventually tr (RetOver (scratch m Ss) { m with dmem := st.data.dmem }) s := by
    intro s dF hE h1 h2 hk hs
    refine (absorbEnd_exitR hlift hpa hE (fun j hj ↦ (h1 j hj).trans (h2 j hj).symm)
      (ProverAsm.Runtime.WordAt.of_agree hgw fun j hj ↦
        hs _ fun h' ↦ hgo j hj (Absorb.scratchRet_of_scratch h'))
      (fun j hj ↦ by rw [h5]; exact hk _ (hhdr j hj)) hS1
      (fun j hj ↦ ⟨hRd _ (Or.inl (hsa j hj)), hWr _ (hsa j hj)⟩) hrh
      (fun j hj ↦ hRd _ (Or.inr (Or.inr (ProverAsm.Runtime.inRange_add hj))))).monoR
      fun s' ⟨e1, e2, e3, e4, e5, e6⟩ ↦ ⟨?_, ?_, fun r hr ↦ ?_, e4, fun q hq ↦ e5 q (hk q hq), fun q hq ↦ ?_⟩
    · refine e1.trans (retOf_same (m := { m with dmem := st.data.dmem }) (m' := { m1 with dmem := s.data.dmem }) hrsp
        (word_same fun j hj ↦ ?_))
      have h := h1 (Absorb.fsz + j) (by omega)
      rw [frame_ret, hrsp] at h
      exact h
    · exact e2.trans (congrArg (fun r : BitVec 64 ↦ r + 8#64) hrsp)
    · exact (e3 r hr).trans (hT.2.2.2 r (by rintro rfl; cases hr))
    · refine (e6 q fun h' ↦ hq ?_).trans (hs q hq)
      rw [hrsp] at h'
      exact scratch_low (Nat.le_trans (Nat.le_add_right _ _) hF) hlt h'
  rcases hcase with ⟨C, B, hxC, hX, hRI, hag⟩ | ⟨-, hE, hag⟩
  · -- in `complete`, right after its `lock xadd`, the unit not filled
    obtain ⟨g, hA, fuel, hpc⟩ := hX
    obtain ⟨hdf, -, -, -, -, -, -, -, hun0, stc, hps, hun, -⟩ := hA.p
    obtain rfl : stc = B := hps
    have hne : (g 44).toNat + (g 38).toNat ≠ (g 31).toNat := fun e ↦ by
      rw [ite_eq_left (hun.trans e)] at hpc
      cases hpc
    have hrC : rspOf C.m0 = rspOf m - BitVec.ofNat 64 Absorb.fsz := hxC.rsp_eq
    have hsc : ∀ j < Complete.fsz + 8,
        scratchRet m Ss (rspOf C.m0 - BitVec.ofNat 64 Complete.fsz + BitVec.ofNat 64 j) := fun j hj ↦ by
      rw [hrC, sub_two]; exact scratchRet_frame hF (by omega)
    have hdi : reg C.m0 .rdi = frameAt m0 1344 := hxC.p_eq
    have hS2 : Complete.fsz ≤ (rspOf C.m0).toNat := by rw [hrC, toNat_sub_ofNat (by omega)]; omega
    have hrc : ∀ j < 288, Rd (reg C.m0 .rdi + BitVec.ofNat 64 j) := fun j hj ↦ by
      rw [hdi]; exact hRd _ (Or.inr (Or.inl (Absorb.headO_add (Nat.lt_trans hj (by decide)) (Or.inl hj))))
    have hB := cXa_at hA (M := st.data.dmem) (fun j hj ↦ hag _ (hsc j hj))
      (fun j hj ↦ by rw [hdi]; exact hhdr j (Nat.lt_trans hj (by decide)))
    have hrun := cXa_exitR (st := st) (m0 := { C.m0 with dmem := st.data.dmem }) hlift hpq hB rfl hdf hun0 hne hS2
      (fun j hj ↦ ⟨hRd _ (Or.inl (hsc j hj)), hWr _ (hsc j hj)⟩) hrc
    obtain ⟨dF, hq, hr⟩ := hRI
    refine hrun.bindR fun s ⟨e1, e2, e3, e4, e5, e6⟩ ↦ ?_
    have hps' : s.pc = retOf C.m0 :=
      e1.trans (retOf_same (m := C.m0) (m' := { C.m0 with dmem := st.data.dmem }) rfl
        (hB.fixed.ret.symm.trans hA.fixed.ret))
    have hE := hr s.data e2 e4 e3
    rw [← hps'] at hE
    refine hend s dF hE (fun j hj ↦ e6 _ ?_)
      (fun j hj ↦ (hq _ fun h' ↦ h' (hsf j hj)).trans (hag _ (hsa j hj)).symm) e5 fun q hq' ↦ e6 q fun h' ↦ hq' ?_
    · have h := below_apart (r := rspOf C.m0) (F := Complete.fsz) (i := j) (by omega)
      rw [hrsp, ← hrC]
      exact h
    · replace h' : InRange (rspOf C.m0 - BitVec.ofNat 64 Complete.fsz) Complete.fsz q := h'
      rw [hrC, sub_two] at h'
      exact scratch_low hF hlt (Nat.lt_of_lt_of_le h' (Nat.le_add_left _ _))
  · -- at `absorb`'s epilogue
    exact hend st dc hE (fun _ _ ↦ rfl) (fun j hj ↦ (hag _ (hsf j hj)).symm) (fun _ h ↦ h) fun _ _ ↦ rfl

/-- **The call returns**, from the snapshot at boundary `3` with the task done (`climbBack_exitR`). -/
theorem xaddBack_exitR {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop}
    (hlift : ∀ s Q, step1Acc Rd Wr Host.exe s Q → tr s Q) {ka kq i : Nat}
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq) {m : MachineData}
    {st : MachineState} (hb : XaddBack rt Ss Sc S0 m0 msg pin cx ka kq w i m .done st)
    (hF : Absorb.fsz + Complete.fsz ≤ Ss) (hst : Ss ≤ (rspOf m).toNat)
    (hoff : ∀ q, scratchRet m Ss q →
      ¬ InBuilder pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut q)
    (hgw : WordAt st.data.dmem (gotAddr "memcpy") 8 (Kraken.label! "memcpy").toBitVec.toNat)
    (hgo : ∀ j < 8, ¬ scratchRet m Ss (gotAddr "memcpy" + BitVec.ofNat 64 j))
    (hhdr : ∀ j < 328, (st.data.dmem.get? (frameAt m0 1344 + BitVec.ofNat 64 j)).isSome)
    (hRd : ∀ q, backRd Ss m0 m q → Rd q) (hWr : ∀ q, scratchRet m Ss q → Wr q) :
    Eventually tr (RetOver (scratch m Ss) { m with dmem := st.data.dmem }) st :=
  climbBack_exitR hlift hpa hpq (hb.climb (Nat.le_trans (Nat.le_add_right _ _) hF) hoff) hF hst hgw hgo hhdr hRd hWr

/-! ## The call returned -/

/-- **The sink's call for block `i` of claim `c`, entered with the data `m`, returned** in the state `st`. The model is
in the state `s`, with the block's task done.

- `pc`, `rsp`, `saved`, `df`, `next`, `live`: the facts of the field `done` of `SinkCodeSteps`.
- `place`: the task is done, so each later step of the model for this block changes nothing.
- `rep`, `once`: the memory now represents `s`, and the flags are allocated. -/
structure SinkRet [Host] (rt : Runtime) (σ0 : RtState) (T : Nat) (sc : Scratches) (m0 : MachineData) (msg : List K)
    (pin : JPins) (cx : Ctx) (a : BitVec 64) (w : Nat) (c : Claim) (i : Nat) (m : MachineData) (st : MachineState)
    (s : DataMem × (Claim → MLoc)) : Prop where
  claim : ClaimOf T (2 ^ (cx.sh.h - cx.sh.b - pin.b)) c
  lo : c.start ≤ i
  hi : i < c.stop
  pc : st.pc = retOf m
  rsp : rspOf st.data = rspOf m + 8#64
  saved : SavedOff (fun q ↦ (readJobP cx σ0 T sc 4 m0 msg pin a).Fresh q ∧
    ¬ InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q) m st.data
  df : st.data.df = false
  next : mBl (winTask cx pin w) c (i + 1) (s.2 c)
  live : ∃ σ, RtAt rt σ st.data.dmem ∧ ∀ b ∈ readHeap 4 m0 pin st.data.dmem, b ∈ σ.live
  place : s.2 c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b) = some .done
  once : OnceDone (frameAt m0 1344) st.data.dmem
  rep : readPRep cx σ0 T sc 4 m0 pin w st.data.dmem s

/-- **The field `done` of `SinkCodeSteps`**, from the state after the return. -/
theorem sinkRet_done {c : Claim} {i : Nat} {m : MachineData} {st : MachineState} {s : DataMem × (Claim → MLoc)}
    (h4 : SinkRet rt σ0 T sc m0 msg pin cx a w c i m st s) :
    st.pc = retOf m ∧ rspOf st.data = rspOf m + 8#64 ∧
      SavedOff (fun q ↦ (readJobP cx σ0 T sc 4 m0 msg pin a).Fresh q ∧
        ¬ InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q) m st.data ∧
      st.data.df = false ∧ mBl (winTask cx pin w) c (i + 1) (s.2 c) ∧
      ∃ σ', RtAt rt σ' st.data.dmem ∧ ∀ b ∈ readHeap 4 m0 pin st.data.dmem, b ∈ σ'.live :=
  ⟨h4.pc, h4.rsp, h4.saved, h4.df, h4.next, h4.live⟩

/-- **The field `stable` of `SinkCodeSteps`** after the return. Another claim makes one step of the model. The registers
are the same, and no fact here is on a node, a counter or a flag of the machine but `rep` and `once`. -/
theorem sinkRet_stable (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) (c : Claim) (i : Nat)
    (_ : RtState) (m : MachineData) (st : MachineState) (s s' : DataMem × (Claim → MLoc)) (M' : DataMem)
    (h4 : SinkRet rt σ0 T sc m0 msg pin cx a w c i m st s)
    (hstep : OtherStep T (2 ^ (cx.sh.h - cx.sh.b - pin.b))
      (pSteps cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0) (builder0 4 m0).cut
        (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w)) c s s')
    (hM : readPRep cx σ0 T sc 4 m0 pin w M' s')
    (hkept : KeptOff (readJobP cx σ0 T sc 4 m0 msg pin a).Fresh st.data.dmem M')
    (hk : ∀ q, scratchRet m Ss q ∨ InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q →
      M'.get? q = st.data.dmem.get? q)
    (hrt : ∀ σ₀, RtAt rt σ₀ st.data.dmem → (∀ b ∈ readHeap 4 m0 pin st.data.dmem, b ∈ σ₀.live) →
      ∃ σ₁, RtAt rt σ₁ M' ∧ (∀ b ∈ readHeap 4 m0 pin M', b ∈ σ₁.live) ∧
        (∀ q, σ₁.own q → σ₀.own q ∨ ¬ (scratchRet m Ss q ∨
          InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q ∨
          JobByte (readJ m0 4 pin) (readHeap 4 m0 pin) st.data.dmem q)) ∧
        RtFresh (readJobP cx σ0 T sc 4 m0 msg pin a) σ₁ M' ∧
        ∀ b ∈ readHeap 4 m0 pin M', b ∈ readHeap 4 m0 pin st.data.dmem ∨
          ∀ q, InRange b.1 b.2 q → ¬ (scratchRet m Ss q ∨
            InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q)) :
    SinkRet rt σ0 T sc m0 msg pin cx a w c i m ⟨{ st.data with dmem := M' }, st.pc⟩ s' := by
  have hloc : s'.2 c = s.2 c := by
    rcases hstep with rfl | ⟨c', -, hcc, f, -, rfl⟩
    · rfl
    · have hne : c ≠ c' := fun e ↦ hcc.1 (congrArg Claim.worker e)
      simp only [liftStep, hne, ↓reduceIte]
  obtain ⟨σ, hσ, hl⟩ := h4.live
  obtain ⟨σ₁, h1, h2, -⟩ := hrt σ hσ hl
  exact
    { claim := h4.claim
      lo := h4.lo
      hi := h4.hi
      pc := h4.pc
      rsp := h4.rsp
      saved := ⟨h4.saved.1, fun q hq hm ↦ by
        have h3 := h4.saved.2 q hq hm
        by_cases hr : InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q
        · show (M'.get? q).isSome
          rw [hk q (Or.inr hr)]; exact h3
        · exact hkept q (fun hf ↦ hq ⟨hf, hr⟩) h3⟩
      df := h4.df
      next := by rw [hloc]; exact h4.next
      live := ⟨σ₁, h1, h2⟩
      place := by rw [hloc]; exact h4.place
      once := sinkOnce_stable h hS hps h4.rep h4.once hstep hM
      rep := hM }

/-- **From a boundary `SinkClimb` with the task done, the call returns** (`SinkRet`), the model in the state there. The
run is confined to sets that hold `backRd` and the call's stack. It has no atomic step. `RetOver` says what the run
itself does: it writes only below the return address, and each byte that was data memory stays so. -/
theorem sinkClimb_exitR {ka kq : Nat}
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {σp : RtState} {dp : MachineData}
    (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i))
    (hF : Absorb.fsz + Complete.fsz ≤ Ss) {pr : RtState → Prop} {Rd Wr : BitVec 64 → Prop} {c : Claim} {i : Nat}
    {m : MachineData} {st : MachineState} {s : DataMem × (Claim → MLoc)}
    (h3 : SinkClimb rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m st s)
    (hdone : s.2 c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b) = some .done)
    (hRd : ∀ q, backRd Ss m0 m q → Rd q) (hWr : ∀ q, scratchRet m Ss q → Wr q) :
    Eventually (SegStepIn Host.exe { rt with pre := pr } Rd Wr)
      (fun st' ↦ SinkRet rt σ0 T sc m0 msg pin cx a w c i m st' s ∧
        RetOver (scratch m Ss) { m with dmem := st.data.dmem } st') st := by
  obtain ⟨σ, hc, -⟩ := id h3.call
  obtain ⟨⟨hst, hinv, hla, hso, hgs, hgo⟩, -, -, -, hks, -, -, hsJ, -, hlv, -⟩ := id hc
  obtain ⟨pc, hpc, hb⟩ := h3.loc
  obtain rfl : pc = .done := Option.some.inj (hpc.symm.trans hdone)
  -- the builder's header is mapped now
  have hhdr : ∀ j < 328, (st.data.dmem.get? (frameAt m0 1344 + BitVec.ofNat 64 j)).isSome := by
    obtain ⟨⟨hi, -⟩, d, hd, -, ha⟩ := id h3.rep
    have hC := readHeap_composes (msg := msg) h hS hps hfa
    have hs : (readJobP cx σ0 T sc 4 m0 msg pin a).Same s.1 d := hC.symm d s.1 hd
    intro j hj
    rw [ha _ (Or.inl (readJ_header j hj))]
    exact hC.mapped _ _ (hC.invSame _ _ hs hi) (readJ_header j hj)
  refine (climbBack_exitR (tr := SegStepIn Host.exe { rt with pre := pr } Rd Wr) (Rd := Rd) (Wr := Wr)
    (fun _ _ h' ↦ .inl (.inl (step1Acc_iff.mp h'))) hpa hpq hb hF hst.1
    (hgs.1 "memcpy" (by decide)).1 (hgo "memcpy" (by decide)) hhdr hRd
    hWr).monoR fun st' hr ↦ ⟨?_, hr⟩
  obtain ⟨e1, e2, e3, e4, e5, e7⟩ := hr
  have e6 : ∀ q, ¬ scratchRet m Ss q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    e7 q fun h' ↦ hq (Absorb.scratchRet_of_scratch h')
  have hdr : ∀ k < mbBytes, st'.data.dmem.get? (frameAt m0 1344 + BitVec.ofNat 64 k) =
      st.data.dmem.get? (frameAt m0 1344 + BitVec.ofNat 64 k) := fun k hk ↦
    e6 _ fun hq ↦ hsJ _ hq (readJ_header k hk)
  have hH : readHeap 4 m0 pin st'.data.dmem = readHeap 4 m0 pin st.data.dmem :=
    congrArg (fun l : List (BitVec 64 × Nat) ↦ l ++ (pinRegions 4 m0 pin).tail)
      (merkleHeap_hdr st.data.dmem st'.data.dmem fun q ⟨k, hk, e⟩ ↦ by rw [e]; exact hdr k hk)
  exact
    { claim := h3.claim
      lo := h3.lo
      hi := h3.hi
      pc := e1.trans (retOf_same (m := m) (m' := { m with dmem := st.data.dmem }) rfl h3.ret)
      rsp := e2
      saved := ⟨e3, fun q hq hm ↦ e5 q (by
        show (st.data.dmem.get? q).isSome
        by_cases hr : InRange (reg m .rdx) (8 * (callRows cx m0 msg pin w i).length) q
        · exact rows_mapped hks hr
        · exact h3.kept q (fun hf ↦ hq ⟨hf, hr⟩) hm)⟩
      df := e4
      next := h3.next
      live := ⟨σ, ⟨rt.inv_frame σ _ _ hinv fun q ho ↦ e6 q fun hs ↦ hso q hs ho,
        ProverAsm.Runtime.LibcWitness.LiveApart.kept hla e5,
        ProverAsm.Runtime.LibcWitness.GotSlots.frame hgs fun l hl j hj ↦ e6 _ (hgo l hl j hj)⟩,
        fun b hb' ↦ hlv b (by rwa [hH] at hb')⟩
      place := hdone
      once := (hdr_words (cx := cx) (p := frameAt m0 1344) (Arena := keepArena σ0 T sc 4 m0 pin) hdr).1.mpr h3.once
      rep := readPRep_reads w _ _ s h3.rep fun q hq ↦ e6 q fun hs ↦ by
        rcases hq with hq | ⟨b, hb', hin⟩
        · exact hsJ q hs hq
        · exact sinkCallAt_off (m := { m with dmem := st.data.dmem }) (H := readHeap 4 m0 pin) hc
            (readHeap_sub (lanes := 4) (pin := pin) _ _ hb') hin (Or.inl hs) }

/-- `sinkClimb_exitR` without the run's own frame. -/
theorem sinkClimb_exit {ka kq : Nat}
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {σp : RtState} {dp : MachineData}
    (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i))
    (hF : Absorb.fsz + Complete.fsz ≤ Ss) {pr : RtState → Prop} {Rd Wr : BitVec 64 → Prop} {c : Claim} {i : Nat}
    {m : MachineData} {st : MachineState} {s : DataMem × (Claim → MLoc)}
    (h3 : SinkClimb rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m st s)
    (hdone : s.2 c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b) = some .done)
    (hRd : ∀ q, backRd Ss m0 m q → Rd q) (hWr : ∀ q, scratchRet m Ss q → Wr q) :
    Eventually (SegStepIn Host.exe { rt with pre := pr } Rd Wr)
      (SinkRet rt σ0 T sc m0 msg pin cx a w c i m · s) st :=
  (sinkClimb_exitR hpa hpq h hS hps hfa hF h3 hdone hRd hWr).monoR fun _ hr ↦ hr.1

/-- **From boundary `3` with the task done, the call returns** (`sinkClimb_exit`). -/
theorem sinkAt3_exit {ka kq : Nat}
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {σp : RtState} {dp : MachineData}
    (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i))
    (hF : Absorb.fsz + Complete.fsz ≤ Ss) {pr : RtState → Prop} {Rd Wr : BitVec 64 → Prop} {c : Claim} {i : Nat}
    {m : MachineData} {st : MachineState} {s : DataMem × (Claim → MLoc)}
    (h3 : SinkAt3 rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m st s)
    (hdone : s.2 c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b) = some .done)
    (hRd : ∀ q, backRd Ss m0 m q → Rd q) (hWr : ∀ q, scratchRet m Ss q → Wr q) :
    Eventually (SegStepIn Host.exe { rt with pre := pr } Rd Wr) (SinkRet rt σ0 T sc m0 msg pin cx a w c i m · s) st :=
  sinkClimb_exit hpa hpq h hS hps hfa hF (sinkAt3_toClimb (Nat.le_trans (Nat.le_add_right _ _) hF) h3) hdone hRd hWr

end

/-! ## The segments of a task that is done -/

/-- Steps that each keep a state keep it one after the other. -/
theorem runSteps_fixed {σ : Type} (s : σ) : ∀ l : List (σ → σ), (∀ f ∈ l, f s = s) → runSteps l s = s
  | [], _ => rfl
  | f :: l, h => by
    show runSteps l (f s) = s
    rw [h f List.mem_cons_self]
    exact runSteps_fixed s l fun f' hf ↦ h f' (List.mem_cons_of_mem _ hf)

/-- Each step of each segment of a block is the block's step. -/
theorem blockSegs_mem {α : Type} {f f' : α → α} {j : Nat} (h : f' ∈ (blockSegs f).getD j []) : f' = f := by
  rw [List.getD_eq_getElem?_getD] at h
  cases hj : (blockSegs f)[j]? with
  | none => rw [hj] at h; exact absurd h List.not_mem_nil
  | some l =>
    rw [hj] at h
    have h1 : f' ∈ (blockSegs f).flatten := List.mem_flatten.mpr ⟨l, List.mem_of_getElem? hj, h⟩
    rw [blockSegs_flatten] at h1
    exact List.eq_of_mem_replicate h1

/-- **With the block's task done, each segment from segment `1` on changes nothing** in the model. -/
theorem pSegs_held {cx : Ctx} {p base : BitVec 64} {uptr : Nat → BitVec 64} {N cut : Nat} {Arena : BitVec 64 → Prop}
    {fa : DataMem → BitVec 64} {first0 : Nat} {c : Claim} {i b : Nat} {s : DataMem × (Claim → MLoc)} (hb : 1 ≤ b)
    (h : s.2 c (first0 + i) = some .done) :
    runSteps (((pSegs cx p base uptr N cut Arena fa first0 c i).getD b []).map (liftStep c)) s = s := by
  obtain ⟨j, rfl⟩ : ∃ j, b = j + 1 := ⟨b - 1, by omega⟩
  rw [pSegs_succ]
  refine runSteps_fixed s _ fun f hf ↦ ?_
  obtain ⟨f', hf', rfl⟩ := List.mem_map.mp hf
  have e : f' = cstep cx p base uptr N cut Arena fa c (first0 + i) := blockSegs_mem hf'
  rw [e]
  exact liftStep_self (cstep_done (s := (s.1, s.2 c)) h)

section
variable [Host] {rt : Runtime} {S Ss Sc S0 : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64} {sc : Scratches}
  {msg : List K} {m0 : MachineData} {pin : JPins} {cx : Ctx} {a : BitVec 64} {w : Nat}

/-- **The segment of the two returns**: from boundary `3` with the task done, the machine reaches `SinkRet` in the
model's state after segment `b`. It is the third end of the field `seg`, with no atomic step. -/
theorem sinkAt3_seg_done {ka kq b : Nat} (hb : 1 ≤ b)
    (hpa : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderAbsorb.code ka)
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0) (hS : 8 ≤ S) {σp : RtState} {dp : MachineData}
    (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp) (hcx : KeepCtx cx T 4 m0 msg)
    (hfa : NoWrap a cx.G0 ∧ ∀ i < cx.G0, keepArena σ0 T sc 4 m0 pin (a + BitVec.ofNat 64 i))
    (hF : Absorb.fsz + Complete.fsz ≤ Ss) {pr : RtState → Prop} {Rd Wr : BitVec 64 → Prop} {c : Claim} {i : Nat}
    {m : MachineData} {st : MachineState} {s : DataMem × (Claim → MLoc)}
    (h3 : SinkAt3 rt Ss Sc S0 σ0 T sc m0 msg pin cx a ka kq w c i m st s)
    (hdone : s.2 c (callRow cx m0 msg pin w i / 2 ^ cx.sh.b) = some .done)
    (hRd : ∀ q, backRd Ss m0 m q → Rd q) (hWr : ∀ q, scratchRet m Ss q → Wr q) :
    Eventually (SegStepIn Host.exe { rt with pre := pr } Rd Wr)
      (SinkRet rt σ0 T sc m0 msg pin cx a w c i m ·
        (runSteps (((pSegs cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
          (builder0 4 m0).cut (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w) c i).getD b []).map
            (liftStep c)) s)) st := by
  rw [pSegs_held hb (by rw [← callRow_task h hps hcx w i]; exact hdone)]
  exact sinkAt3_exit hpa hpq h hS hps hfa hF h3 hdone hRd hWr

/-- **A segment after the return**: no machine step, and `SinkRet` in the model's state after it. The last boundary is
reached so. -/
theorem sinkRet_seg {b : Nat} (hb : 1 ≤ b) (h : CommitPre rt S σ0 T pool wp cell sc proveCommitLoc msg m0)
    {σp : RtState} {dp : MachineData} (hps : PinStart rt σ0 T pool wp cell 4 sc m0 pin σp dp)
    (hcx : KeepCtx cx T 4 m0 msg) {pr : RtState → Prop} {Rd Wr : BitVec 64 → Prop} {c : Claim} {i : Nat}
    {m : MachineData}
    {st : MachineState} {s : DataMem × (Claim → MLoc)} (h4 : SinkRet rt σ0 T sc m0 msg pin cx a w c i m st s) :
    Eventually (SegStepIn Host.exe { rt with pre := pr } Rd Wr)
      (SinkRet rt σ0 T sc m0 msg pin cx a w c i m ·
        (runSteps (((pSegs cx (frameAt m0 1344) pin.np (fun j => pin.ups.getD j 0) (2 ^ codeLogOf m0)
          (builder0 4 m0).cut (keepArena σ0 T sc 4 m0 pin) (fun _ ↦ a) (winTask cx pin w) c i).getD b []).map
            (liftStep c)) s)) st := by
  rw [pSegs_held hb (by rw [← callRow_task h hps hcx w i]; exact h4.place)]
  exact .done _ h4

end

end

#guard_axioms cC_exitR
#guard_axioms absorbEnd_exitR
#guard_axioms climbBack_exitR
#guard_axioms xaddBack_exitR
#guard_axioms sinkRet_done
#guard_axioms sinkRet_stable
#guard_axioms sinkClimb_exitR
#guard_axioms sinkClimb_exit
#guard_axioms sinkAt3_exit
#guard_axioms pSegs_held
#guard_axioms sinkAt3_seg_done
#guard_axioms sinkRet_seg

end ProverAsm.Commit.X64.Keep
