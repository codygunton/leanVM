module

public import ProverX64V3Clmul.Shim.ProgramNew.KeccakHash.Blocks
public import ProverAsm.Bus.X64.LayoutTables.VerifierKeccakF
public import ProverAsm.Commit.X64.Mem
import ProverAsm.Heavy

/-!
# `keccak_hash` meets its contract (x86-64)

`keccakHash_spec`: `KeccakHashSpec` for the pinned `verifier::hash::keccak_hash`, from its placed code,
the placed `verifier::hash::keccak_f` it calls and `memcpy`'s contract. The stack: its frame's 528
bytes, then `keccak_f`'s 480 or `memcpy`'s. `out_step` is the end: the state's first 32 bytes to `out`,
the epilogue, `ret`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.KeccakHash

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Hasher ProverAsm.Runtime
open LeanVM.Semantics LeanVM.Protocol.KeccakHash ProverAsm.Model.Keccak.Sponge
open ProverAsm.Statement.Transcript (lanesBytes)
open ProverAsm.Bus.X64.LayoutTables (VerifierKeccakFSpec verifierKeccakF_spec word_of_bytes)
open ProverX64V3Clmul.Isa.HashKeccakHash (code)

public section

variable [Host] {k S : Nat} {rt : Runtime} {σ : RtState} {bs : List UInt8} {m0 : MachineData}

omit [Host] in
/-- **A pushed register**, loaded back. -/
theorem load_slot {o : Nat} {d : MachineData} (h : Fr S m0 o d) {p : Nat × Reg64} (hp : p ∈ slots)
    {rs : List (BitVec 64 × Nat)} {vs : Nat → BitVec 64} {ret : BitVec 64} :
    (Env.ofMachine d ((frAt m0, 536) :: rs) vs ret).load 0 p.1 8 = reg m0 p.2 := by
  rw [Env.load_of_bytesAt (bs := (List.range 8).map (byteOf (reg m0 p.2))) (by simp) ?_,
    ofInt_ofBytes_byteOf]
  intro i hi
  have hi8 : i < 8 := by simpa using hi
  show d.dmem.get? (frAt m0 + BitVec.ofNat 64 p.1 + BitVec.ofNat 64 i) = _
  rw [Hasher.add_ofNat_add, h.slots p hp i hi8]
  simp

omit [Host] in
/-- **The return address**, loaded from the frame. -/
theorem load_ret [Kraken.Labels] (hpre : KeccakHashPre rt S σ bs m0) (g : Geo S m0 bs.length) {o : Nat}
    {d : MachineData} (h : Fr S m0 o d) {rs : List (BitVec 64 × Nat)} {vs : Nat → BitVec 64}
    {ret : BitVec 64} : Int64.ofBitVec
      ((Env.ofMachine d ((frAt m0, 536) :: rs) vs ret).load 0 528 8) = retOf m0 := by
  have hs8 := g.s8
  rw [retOf_eq_word, word_of_bytes fun i hi ↦ ?_]
  have ht := toNat_add_ofNat (rspOf m0) i (by omega)
  rw [byteOf_frame hi, fb, frAt_528, h.same _ (by omega)]
  have := stack_mapped hpre (p := rspOf m0 + BitVec.ofNat 64 i) (by omega) (by omega)
  revert this
  cases m0.dmem.get? (rspOf m0 + BitVec.ofNat 64 i) <;> simp

/-- **The end**: the digest to `out`, the epilogue, `ret`. -/
theorem out_step (hp : Placed code k) (hpre : KeccakHashPre rt S σ bs m0) (g : Geo S m0 bs.length)
    {d : MachineData} (h : Fr S m0 8 d) {A : KeccakState} (hA : St m0 d A)
    (hd : digestOf A = digestBytes (keccak256 bs)) :
    Eventually (step1 Host.exe) (fun st ↦ st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      KeccakHashPost rt S σ bs m0 st.data) ⟨d, Host.addrOf (k + 102)⟩ := by
  obtain ⟨hmapO, -, hoo⟩ := hpre.2.2.2.2.1 (reg m0 .rdi, 32) (by simp)
  have hmapO : Mapped m0.dmem (reg m0 .rdi) 32 := hmapO
  let env := Env.ofMachine d [(frAt m0, 536), (reg m0 .rdi, 32)]
  have hwf : env.WFRo := h.wf2 hpre g (fun i hi ↦ h.kept _ (hmapO i hi)) g.o g.os
  have hm : Match env outS d :=
    match_ofMachine ⟨rfl, rfl, trivial⟩ ⟨h.rsp, h.rbx.trans (BitVec.add_zero _).symm, trivial⟩
      trivial trivial trivial
  have h0 : env.regions[0]? = some (frAt m0, 536) := rfl
  refine walk_then hp wOut hwf ⟨trivial, trivial⟩ rfl hm ⟨fun st ⟨hm1, _, hpc⟩ ↦ ?_, trivial⟩
  have hm1 : Match env wOut.S0 st.data := hm1
  have hslot : ∀ p ∈ slots, wOut.S0.reg p.2 = some (.load 0 p.1 8) → reg st.data p.2 = reg m0 p.2 :=
    fun p hpm hr ↦ (hm1.regs p.2 _ hr).trans (load_slot h hpm)
  have hO : ∀ p : BitVec 64, InRange (reg m0 .rdi) 32 p ↔
      (reg m0 .rdi).toNat ≤ p.toNat ∧ p.toNat < (reg m0 .rdi).toNat + 32 := fun p ↦
    NativeRustcX64.Sym.inRange_iff g.o
  -- Memory changed only in the scratch stack and `out`.
  have hsame : SameOutside m0.dmem st.data.dmem
      (fun p ↦ scratch m0 S p ∨ InRange (reg m0 .rdi) 32 p) := fun p hpn ↦ by
    have hn1 : ¬scratch m0 S p := fun h ↦ hpn (.inl h)
    have hn2 : ¬InRange (reg m0 .rdi) 32 p := fun h ↦ hpn (.inr h)
    rw [scratch_iff g.s] at hn1
    rw [hO] at hn2
    refine (hm1.get?_mem0_ro hwf fun ⟨w, hw, b, sz, hb, h1, h2⟩ ↦ hn2 ?_).trans (h.same p hn1)
    obtain ⟨hr, hle⟩ := out_mem w hw
    rw [hr] at hb
    have hb' : some (reg m0 .rdi, 32) = some (b, sz) := hb
    rw [Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    omega
  have hkept : Kept m0.dmem st.data.dmem := fun p hp ↦ hm1.kept_ro hwf p (h.kept p hp)
  have hown : ∀ p, scratch m0 S p ∨ InRange (reg m0 .rdi) 32 p → ¬σ.own p := fun p hpw ho ↦ by
    rcases hpw with hpw | hpw
    · refine hpre.1.2.2.2.1 p ?_ ho
      rw [scratch_iff g.s] at hpw
      rw [scratchRet_iff g.s g.s8]
      omega
    · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hpw
      exact (hoo i hi).1 ho
  have hgot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬(scratch m0 S (gotAddr l + BitVec.ofNat 64 i) ∨
      InRange (reg m0 .rdi) 32 (gotAddr l + BitVec.ofNat 64 i)) := fun l hl i hi hpw ↦ by
    rcases hpw with hpw | hpw
    · refine hpre.1.2.2.2.2.2 l hl i hi ?_
      rw [scratch_iff g.s] at hpw
      rw [scratchRet_iff g.s g.s8]
      omega
    · exact hpre.2.2.2.2.2.2.1 l hl i hi hpw
  refine .done _ ⟨hpc.trans (load_ret hpre g h), ?_, σ, hm1.df.trans h.df,
    ⟨⟨⟨fun r hr ↦ ?_, hkept⟩, rt.inv_frame σ _ _ hpre.1.2.1 fun p hp ↦ hsame p fun hw ↦ hown p hw hp,
      ProverX64V3Clmul.Runtime.LiveApart.of_kept hpre.1.2.2.1 hkept, fun p hpn ↦ hsame p fun hw ↦
        hpn (hw.elim (fun hw ↦ .inr (.inl hw)) fun hw ↦ .inr (.inr (.inl hw))),
      fun p hp ↦ .inl hp, ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hpre.1.2.2.2.2.1 hsame hgot⟩,
      fun p hp ↦ .inl hp⟩, fun _ hb ↦ hb, fun _ hb ↦ hb, fun j hj ↦ ?_,
    HoleKept.of_sameOutside hsame fun p hpw ↦ ?_⟩
  · refine (hm1.regs .rsp (.ptr 0 536) rfl).trans ((eval_ptr h0 536).trans ?_)
    exact frAt_528 m0 8
  · cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr
    · exact hslot (488, .rbx) (by simp [slots]) rfl
    · exact (hm1.regs .rbp (.reg .rbp) rfl).trans h.rbp
    · exact hslot (496, .r12) (by simp [slots]) rfl
    · exact hslot (504, .r13) (by simp [slots]) rfl
    · exact hslot (512, .r14) (by simp [slots]) rfl
    · exact hslot (520, .r15) (by simp [slots]) rfl
  · have hj32 : j < 32 := by rwa [length_digest] at hj
    rw [hm1.mem 1 (reg m0 .rdi) 32 rfl j hj32]
    unfold memByte
    rw [out_digest j hj32]
    show some (byteOf (env.load 0 (8 + 8 * (j / 8)) 8) (j % 8)) = _
    rw [byteOf_frame (by omega), show 8 + 8 * (j / 8) + j % 8 = 8 + j by omega, hA j (by omega),
      ← getD_digestOf A hj32, hd, List.getD_eq_getElem _ _ hj]
  · rcases hpw with hpw | hpw
    · exact StackOk.isSome_of_scratch hpre.1.1 (Nat.le_refl _) hpw
    · exact Mapped.isSome_of_inRange hmapO hpw

/-- **`keccak_hash` meets its contract**, given `keccak_f`'s and `memcpy`'s. -/
theorem keccakHash_spec_of (hp : Placed code k) (hkf : VerifierKeccakFSpec) {Sm : Nat}
    (hmc : MemcpySpec Sm) (hSm : Sm + 528 ≤ S) (hS : 1008 ≤ S) : KeccakHashSpec rt S := by
  intro σ bs m0 hpre
  have g := geo_of hpre hS
  rw [show Kraken.label! keccakHashLabel = Host.addrOf (k + 0) from hp.label (j := 0) rfl]
  refine blocks_run hp hkf hpre g fun st hc ↦ ?_
  refine memcpy_step hmc hSm hpre g hc.pc hc.ret hc.md hc.rdi hc.rsi hc.rdx fun d1 h1 ↦ ?_
  have ht : bs.length % 136 < 136 := Nat.mod_lt _ (by decide)
  have hmap := h1.fr.mapped hpre g
  -- `PAD_FIRST` after the tail.
  refine xorb_step (x := frAt m0 + BitVec.ofNat 64 (216 + bs.length % 136)) hp wPad rfl
    (fun r ↦ by cases r <;> rfl) (b := 1) rfl ?_ (hmap _ (by omega)) fun d2 hr2 hs2 hx2 hk2 hd2 ↦ ?_
  · show BinOp.apply .add .W64 (BinOp.apply .add .W64 (reg d1 .rsp) (reg d1 .r14)) (BitVec.ofNat 64 208) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [h1.fr.rsp, h1.r14, Hasher.add_ofNat_add, Hasher.add_ofNat_add]
    congr 2
    omega
  have h2 := pad_step g ht h1 hr2 hs2 hx2 hk2 hd2
  -- `PAD_LAST` in the last byte.
  refine xorb_step (x := frAt m0 + BitVec.ofNat 64 (216 + 135)) hp wLast rfl
    (fun r ↦ by cases r <;> rfl) (b := 0x80) rfl ?_ (h2.fr.mapped hpre g _ (by omega))
    fun d3 hr3 hs3 hx3 hk3 hd3 ↦ ?_
  · show BinOp.apply .add .W64 (reg d2 .rsp) (BitVec.ofNat 64 343) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [h2.fr.rsp, Hasher.add_ofNat_add]
  have h3 := pad_step g (by decide) h2 hr3 hs3 hx3 hk3 hd3
  have h3' : Md S m0 8 (stN bs (bs.length / 136)) (bs.length % 136)
      (fun j ↦ (padBlock (tailOf bs)).getD j 0) d3 :=
    { h3 with blk := fun j hj ↦ (h3.blk j hj).trans (getD_pad bs hj).symm }
  exact fin_step hp hkf hpre g h3' fun d4 hfr4 hst4 ↦ out_step hp hpre g hfr4 hst4 (digest_eq bs)

/-- **`keccak_hash` meets its contract**, from its placed code, `keccak_f`'s and `memcpy`'s contract:
its frame's 528 bytes of stack, then `keccak_f`'s 480 or `memcpy`'s `Sm`. -/
theorem keccakHash_spec {kf : Nat} (hp : Placed code k)
    (hpf : Placed ProverX64V3Clmul.Verifier.HashKeccakF.code kf) {Sm : Nat} (hmc : MemcpySpec Sm)
    (hSm : Sm + 528 ≤ S) (hS : 1008 ≤ S) : KeccakHashSpec rt S :=
  keccakHash_spec_of hp (verifierKeccakF_spec hpf) hmc hSm hS

end

#guard_axioms keccakHash_spec

end ProverX64V3Clmul.Shim.ProgramNew.KeccakHash
