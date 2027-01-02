module

public import ProverAsm.Commit.X64.Keep.PubXadd
public import ProverAsm.Commit.X64.Complete.StepX
import ProverAsm.Heavy

/-!
# `complete`'s return after a `lock xadd` that does not fill the unit

After its `lock xadd`, `complete` compares the counter's new value with the unit's size. Both are in registers. If they
differ, it returns. Other claims can change the counter, the nodes and the flags before this comparison, and no fact on
these bytes is needed.

- `RetOver`: a return, with the registers and the memory of the entry but for a set of bytes.
- `cXa_at`: the cut after the `lock xadd` (`Complete.cXa`), taken in some memory of the past, holds in each memory that
  has the same frame and in which the builder's header is mapped. The entry's memory is then this memory.
- `cXa_exitR`: from that cut, with the unit not filled, `complete` returns. Each step reads only the frame and the
  builder's header, and writes only the frame.
-/

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.Coarsen (usize_known)

@[expose] public section

/-- **A return to the caller of the function entered at `m`**: at the return address, RSP `8` above, the callee-saved
registers and the mapped bytes kept, the direction flag clear. Memory is that of `m` but for the bytes `W`. -/
def RetOver (W : BitVec 64 → Prop) (m : MachineData) (s : MachineState) : Prop :=
  s.pc = retOf m ∧ rspOf s.data = rspOf m + 8#64 ∧
    (∀ r, calleeSaved r = true → s.data.regs.get64 r = m.regs.get64 r) ∧ s.data.df = false ∧
    Kept m.dmem s.data.dmem ∧ SameOutside m.dmem s.data.dmem W

/-! ## Addresses -/

theorem sub_two (r : BitVec 64) (a c : Nat) :
    r - BitVec.ofNat 64 a - BitVec.ofNat 64 c = r - BitVec.ofNat 64 (a + c) := by
  rw [BitVec.ofNat_add]; bv_omega

/-- A byte of the frame at offset `F + j` is byte `j` from the return address. -/
theorem frame_ret (r : BitVec 64) (F j : Nat) :
    r - BitVec.ofNat 64 F + BitVec.ofNat 64 (F + j) = r + BitVec.ofNat 64 j := by
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]

/-- The return address, from the word at RSP. -/
theorem retOf_same {m m' : MachineData} (hr : rspOf m' = rspOf m)
    (h : word m'.dmem (rspOf m) = word m.dmem (rspOf m)) : retOf m' = retOf m := by
  rw [retOf_eq_word, retOf_eq_word, hr, h]

/-- The `F` bytes below `r` have no byte at `r` or after it. -/
theorem below_apart {r : BitVec 64} {F i : Nat} (h : F + i < 2 ^ 64) :
    ¬ InRange (r - BitVec.ofNat 64 F) F (r + BitVec.ofNat 64 i) := by
  unfold InRange
  rw [show r + BitVec.ofNat 64 i - (r - BitVec.ofNat 64 F) = BitVec.ofNat 64 (F + i) by
    rw [BitVec.ofNat_add]; bv_omega, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  omega

/-- A walk that writes only bytes `0` to `hi` of region `0` changes no other byte. -/
theorem frame_same [Host] {env : Env} {S : SState} {d : MachineData} {hi sz : Nat} {b : BitVec 64}
    (hm : Match env S d) (hwf : env.WFRo) (hb : env.regions[0]? = some (b, sz)) (hnw : NoWrap b hi)
    (hw : writesWithin S [(0, 0, hi)] = true) : SameOutside env.mem0 d.dmem (InRange b hi) :=
  (hm.sameOutside_within hwf hw).mono fun _ h ↦ inLim_single (lo := 0) hb hnw h

/-! ## The cut after the `lock xadd`, in the memory now -/

/-- `cXa` reads no memory. -/
theorem cXa_memFree : MemFree Complete.cXa := by decide +kernel

/-- `cXa`'s words are the frame's. -/
theorem cXa_words : ∀ w ∈ Complete.cXa.words, w.r = 0 ∧ w.off + w.n ≤ Complete.fsz + 8 := by decide +kernel

section
variable [Host] {k : Nat} {m0 : MachineData} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
  {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {rel : Option (BitVec 64 → Prop)}

/-- The regions of `cXa`, from the machine's entry facts there. -/
theorem cXa_regions {st : MachineState} (hA : At2 k m0 Complete.fsz Out H Complete.cXa P g st rel) :
    Complete.cXa.regions g =
      [(rspOf m0 - BitVec.ofNat 64 Complete.fsz, Complete.fsz + 8), (reg m0 .rdi, 288)] := by
  have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 Complete.fsz := by rw [← hA.fixed.base, BitVec.add_sub_cancel]
  show [(g 17, Complete.fsz + 8), (g 5, (288 : Nat))] = _
  rw [h17, show (5 : Nat) = Reg64.rdi.idx from rfl, hA.fixed.regs .rdi]

/-- At `cXa` the frame holds the entry's return address. -/
theorem cXa_ret {st : MachineState} (hA : At2 k m0 Complete.fsz Out H Complete.cXa P g st rel) :
    word st.data.dmem (rspOf m0) = g 16 := by
  have hb0 : (Complete.cXa.envAt k g st.data).regions[0]? = some (g 17, Complete.fsz + 8) := rfl
  have hu := usize_known hA.m hA.m hb0 (off := Complete.fsz) (v := .var 16) (by decide) (by decide) (fun _ _ ↦ rfl)
  rw [hA.fixed.base] at hu
  rw [ProverAsm.Bus.X64.word_of_usizeAt hu, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rfl

/-- **`complete` right after its `lock xadd`, in the memory `M`.** The cut held in the state `st`, in some memory of the
past. `M` has the same frame (`hfr`), and the builder's header is mapped in it (`hhdr`). The entry's memory is `M`. -/
theorem cXa_at {st : MachineState} (hA : At2 k m0 Complete.fsz Out H Complete.cXa P g st rel) {M : DataMem}
    (hfr : ∀ i < Complete.fsz + 8, M.get? (rspOf m0 - BitVec.ofNat 64 Complete.fsz + BitVec.ofNat 64 i) =
      st.data.dmem.get? (rspOf m0 - BitVec.ofNat 64 Complete.fsz + BitVec.ofNat 64 i))
    (hhdr : ∀ i < 288, (M.get? (reg m0 .rdi + BitVec.ofNat 64 i)).isSome) :
    At2 k { m0 with dmem := M } Complete.fsz (fun a ↦ ¬ InRegions (Complete.cXa.regions g) a) (fun _ _ ↦ False)
      Complete.cXa (fun _ _ ↦ True) g ⟨{ st.data with dmem := M }, st.pc⟩ rel := by
  have hreg := cXa_regions hA
  have hE : (Complete.cXa.envAt k g st.data).regions = Complete.cXa.regions g := rfl
  have hret : word M (rspOf m0) = g 16 := by
    refine (word_same fun i hi ↦ ?_).trans (cXa_ret hA)
    have h1 := hfr (Complete.fsz + i) (by omega)
    rwa [frame_ret] at h1
  refine At2.toRel (At2.reanchor (Out' := fun a ↦ ¬ InRegions (Complete.cXa.regions g) a) (H' := fun _ _ ↦ False)
    (P' := fun _ _ ↦ True) hA cXa_memFree
    (fun r b n hb i hi ↦ ?_) (fun w hw i hi ↦ ?_) hret
    (fun r b n hb _ i hi h ↦ h ⟨_, List.mem_of_getElem? hb, ProverAsm.Runtime.inRange_add hi⟩)
    (fun r hr ↦ by cases hr) trivial)
  · have hmap := hA.wf.mapped r b n (by rw [hE]; exact hb) i hi
    rw [hreg] at hb
    match r, hb with
    | 0, hb => cases hb; rw [hfr i hi]; exact hmap
    | 1, hb => cases hb; exact hhdr i hi
    | _ + 2, hb => simp at hb
  · obtain ⟨hr, hn⟩ := cXa_words w hw
    rw [hr, Env.base_eq (b := rspOf m0 - BitVec.ofNat 64 Complete.fsz) (n := Complete.fsz + 8)
      (by rw [hE, hreg]; rfl)]
    exact hfr _ (by omega)

/-! ## The return -/

/-- **The unit is not filled: `complete` returns.** The machine is right after the `lock xadd`, with the counter's old
value in ghost `44`, the group's size in `38` and the unit's in `31`. Their sum is not the unit's size (`hne`). The walk
reads the frame and the builder's header and writes the frame alone, under each step relation that takes such steps.
Nothing is asked of the counter's value in memory, of the nodes or of the flags. -/
theorem cXa_exitR {tr : MachineState → (MachineState → Prop) → Prop} {Rd Wr : BitVec 64 → Prop}
    (hlift : ∀ s Q, step1Acc Rd Wr Host.exe s Q → Eventually tr Q s)
    (hk : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code k) {st : MachineState}
    (hA : At2 k m0 Complete.fsz Out H Complete.cXa P g st rel) (hd : st.data.dmem = m0.dmem) (hdf : st.data.df = false)
    (hlt : (g 44).toNat + (g 38).toNat < 2 ^ 64) (hne : (g 44).toNat + (g 38).toNat ≠ (g 31).toNat)
    (hS0 : Complete.fsz ≤ (rspOf m0).toNat)
    (hfr : ∀ i < Complete.fsz + 8, Rd (rspOf m0 - BitVec.ofNat 64 Complete.fsz + BitVec.ofNat 64 i) ∧
      Wr (rspOf m0 - BitVec.ofNat 64 Complete.fsz + BitVec.ofNat 64 i))
    (hhdr : ∀ i < 288, Rd (reg m0 .rdi + BitVec.ofNat 64 i)) :
    Eventually tr (RetOver (InRange (rspOf m0 - BitVec.ofNat 64 Complete.fsz) Complete.fsz) m0) st := by
  have hreg := cXa_regions hA
  have hin : Cut.In Rd Wr Complete.cXa.toCut g := by
    intro r b n hb i hi
    change (Complete.cXa.regions g)[r]? = some (b, n) at hb
    rw [hreg] at hb
    match r, hb with
    | 0, hb => cases hb; exact ⟨(hfr i hi).1, fun _ ↦ (hfr i hi).2⟩
    | 1, hb => cases hb; exact ⟨hhdr i hi, fun h ↦ (h (by decide)).elim⟩
    | _ + 2, hb => simp at hb
  have hcond : CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g 38) (g 44)) (g 31) = false := by
    rw [eq_toNat, add_toNat (by omega), Nat.add_comm]
    exact decide_eq_false hne
  refine At2.walkR hlift hk hA hin (cuts := Complete.cuts)
    (jt := jumpTable ProverX64V3Clmul.Commit.MerkleBuilderComplete.code) Complete.wXa
    ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, _, hpc⟩ ↦ .done _ ?_, fun s ⟨_, hc, _⟩ ↦ ?_, fun s ⟨_, hc, _⟩ ↦ ?_, trivial⟩
  · obtain ⟨h1, h2, h3⟩ := hA.fixed.exit hm hpc Complete.eXa_exit
    have h17 : g 17 = rspOf m0 - BitVec.ofNat 64 Complete.fsz := by rw [← hA.fixed.base, BitVec.add_sub_cancel]
    have hnw : NoWrap (g 17) Complete.fsz := by
      have := (rspOf m0).isLt
      unfold NoWrap
      rw [h17, toNat_sub_ofNat hS0]
      omega
    have hs : SameOutside st.data.dmem s.data.dmem (InRange (g 17) Complete.fsz) :=
      frame_same hm hA.wf (sz := Complete.fsz + 8) rfl hnw Complete.wXa_ww.1
    have hkp : Kept st.data.dmem s.data.dmem := hm.kept_ro hA.wf
    rw [h17, hd] at hs
    rw [hd] at hkp
    exact ⟨h1, h2, h3, (show s.data.df = st.data.df from hm.df).trans hdf, hkp, hs⟩
  · have hc2 : (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g 38) (g 44)) (g 31))) = false := hc.2.1
    rw [hcond] at hc2
    cases hc2
  · have hc2 : (!(CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (g 38) (g 44)) (g 31))) = false := hc.2.1
    rw [hcond] at hc2
    cases hc2

end

end

#guard_axioms cXa_at
#guard_axioms cXa_exitR

end ProverAsm.Commit.X64.Keep
