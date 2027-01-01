module

public import ProverAsm.Whir.Open.Walk
public import ProverAsm.Runtime.X64.Reach
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.LibcWitness.Steps
import ProverAsm.Commit.X64.LeafHash.Digest
import ProverX64V3Clmul.Runtime.Common
import ProverAsm.Heavy

/-!
# A copy or a fill from the opening's body

`copy_step`, `move_step`, `fill_step`: a call of `memcpy`, `memmove` or `memset` with a destination in the body's own memory (`Mine`). After it the cut is kept, and memory has changed only in the destination
and on the callee's stack. `fr_out` and `own_out` give from this that the frame's other words and the held blocks' other bytes are the same.
-/

namespace ProverAsm.Whir.Open

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir ProverAsm.Whir.Rec.Kit
open ProverAsm.Statement.Whir (proverStateBytes)

public section

section
variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 m m' : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {F n : Nat} {W : BitVec 64 → Prop}

section
variable (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (h : CallKept rt S σ T pool wp tb cell sc (F + 8) blocks ps m0 σ' lines' own m) (hSr : Sr + (F + 8) ≤ S)
  (hs : SameOutside m.dmem m'.dmem fun q ↦ W q ∨ scratch m Sr q)
include H h hSr hs

/-- **The frame after a callee that writes `W` and its stack**: the words out of `L` are the same. -/
theorem fr_out (hAr : Args σ T pool wp tb cell sc blocks ps m0 n) {L : List (Nat × Nat)} (hW : ∀ o < F + 8 + n, W (slot m0 F o) → ∃ r ∈ L, r.1 ≤ o ∧ o < r.2) : FrSame m0 F (F + 8 + n) L m.dmem m'.dmem :=
  fun o ho hr ↦ hs _ fun hx ↦ hx.elim
    (fun hx ↦ by
      obtain ⟨r, hm, h1, h2⟩ := hW o ho hx
      have := hr r hm
      omega)
    (slot_scratch H hAr h hSr ho)

/-- **A held block after it**, where `W` has no byte of it. -/
theorem own_out {bs : List (BitVec 64 × Nat)} (hb : ∀ b ∈ bs, b ∈ own) (hW : ∀ b ∈ bs, ∀ q, InRange b.1 b.2 q → ¬ W q) : OwnSame bs m.dmem m'.dmem := fun b hm q hq ↦ hs q fun hx ↦ hx.elim (hW b hm q hq) fun hx ↦ by
  have := (h.callee_stk H hSr).mp hx
  have h1 := H.rsp
  exact h.own_stk H (hb b hm) hq (H.stkR.mpr (by omega))

/-- **The `ProverState` after it.** -/
theorem ps_out (hW : ∀ q, InRange ps proverStateBytes q → ¬ W q) : ∀ q, InRange ps proverStateBytes q → m'.dmem.get? q = m.dmem.get? q := fun q hq ↦ hs q fun hx ↦ hx.elim (hW q hq) fun hx ↦ by
  have := (h.callee_stk H hSr).mp hx
  have h1 := H.rsp
  exact H.stk_blocks (H.stkR.mpr (by omega)) ⟨_, List.mem_cons_self, hq⟩

/-- **The cut after it.** -/
theorem out_kept (hF : 48 ≤ F) (hk : Kept m.dmem m'.dmem) (hsp : rspOf m' = rspOf m + 8#64) (hdf : m'.df = false) (hW : ∀ q, W q → Mine S ps own m0 q) :
    CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ' lines' own m' := by
  refine h.walk H (by omega) ?_ (hdf.trans h.df.symm) hk hs fun q hq ↦ hq.elim (hW q) fun hq ↦ h.callee_mine H (by omega) hSr hq
  rw [hsp, h.rsp, BitVec.ofNat_add, ← BitVec.sub_sub]
  exact BitVec.sub_add_cancel _ _

end

/-- The bytes of the body's own memory are data memory, and the runtime owns none of them. -/
theorem mine_data (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (h : CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ' lines' own m) (hS : 48 ≤ S) {a : BitVec 64} {k : Nat}
    (hm : ∀ q, InRange a k q → Mine S ps own m0 q) : Mapped m.dmem a k ∧ ∀ q, InRange a k q → ¬ σ'.own q := by
  refine ⟨fun i hi ↦ ?_, fun q hq hx ↦ (h.mine H hS (hm q hq)).2.1 (.inl hx)⟩
  have := (h.mine H hS (hm _ (inRange_lt' hi))).2.1
  cases hg : m.dmem.get? (a + BitVec.ofNat 64 i) with
  | some _ => rfl
  | none => exact absurd (.inr (.inl (by rw [hg]; rfl))) this

end

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {F n : Nat} {s0 st : MachineState} {D A : BitVec 64} {R : MachineState → Prop}

/-- The destination is apart from the callee's return address. -/
theorem dest_apart (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (h : CallKept rt S σ T pool wp tb cell sc (F + 8) blocks ps m0 σ' lines' own st.data) (hF : 48 ≤ F) (hSr : Sr + (F + 8) ≤ S)
    (hw : NoWrap D n) (hD : ∀ q, InRange D n q → Mine S ps own m0 q ∧ ¬ scratchRet st.data Sr q) (h0 : 0 < n) : Apart D n (rspOf st.data) 8 := by
  have h1 := H.rsp
  have h2 : (rspOf st.data).toNat = (rspOf m0).toNat - (F + 8) := by rw [h.rsp, H.sub (by omega)]
  refine Fragment.apart_of_disjoint h0 (by decide) hw (by unfold NoWrap; omega) fun q hq hx ↦ (hD q hq).2 ?_
  have hb : (rspOf st.data - BitVec.ofNat 64 Sr).toNat = (rspOf st.data).toNat - Sr := by
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have := (inRange_iff (by omega)).mp hx
  exact (inRange_iff (by rw [hb]; omega)).mpr (by omega)

omit [Host] in
/-- Off a callee's stack and return address, so off its stack. -/
theorem off_scratch {m : MachineData} {q : BitVec 64} (hq : ¬ scratchRet m Sr q) : ¬ scratch m Sr q := fun hx ↦ hq (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _))

omit [Host] in
/-- A byte of a copied string. -/
theorem copied {d d' : DataMem} (hA : Mapped d A n) (hb : BytesAt d' D (NativeRustcX64.bytesOf d A n)) {i : Nat} (hi : i < n) : d'.get? (D + BitVec.ofNat 64 i) = d.get? (A + BitVec.ofNat 64 i) := by
  have := hb i (by rw [show (NativeRustcX64.bytesOf d A n).length = n by simp [NativeRustcX64.bytesOf]]; exact hi)
  rw [this]
  have hm := hA i hi
  simp only [NativeRustcX64.bytesOf, List.getElem_map, List.getElem_range]
  cases hg : d.get? (A + BitVec.ofNat 64 i) with
  | some _ => rfl
  | none => rw [hg] at hm; cases hm

section
variable (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (h : CallKept rt S σ T pool wp tb cell sc (F + 8) blocks ps m0 σ' lines' own st.data) (hF : 48 ≤ F) (h16 : (F + 8) % 16 = 0) (hSr : Sr + (F + 8) ≤ S)
  (hdi : reg st.data .rdi = D) (hdx : (reg st.data .rdx).toNat = n) (h0 : 0 < n) (hw : NoWrap D n) (hD : ∀ q, InRange D n q → Mine S ps own m0 q ∧ ¬ scratchRet st.data Sr q) (hr : Reaches s0 st)
include H h hF h16 hSr hdi hdx h0 hw hD hr

/-- **A call of `memcpy`.** -/
theorem copy_step (hspec : MemcpySpec rt Sr) (hpc : st.pc = Kraken.label! "memcpy") (hsi : reg st.data .rsi = A) (hA : Mapped st.data.dmem A n) (hwA : NoWrap A n) (hap : Apart D n A n)
    (cont : ∀ st', st'.pc = retOf st.data → CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ' lines' own st'.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) →
      (∀ i < n, st'.data.dmem.get? (D + BitVec.ofNat 64 i) = st.data.dmem.get? (A + BitVec.ofNat 64 i)) → (SameOutside st.data.dmem st'.data.dmem fun q ↦ InRange D n q ∨ scratch st.data Sr q) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hm, ho⟩ := mine_data H h (by omega) fun q hq ↦ (hD q hq).1
  have hrt := h.rtPre H (Sr := Sr) (by omega) hSr
  have hrun := hspec st.data ⟨by
    show StackOk st.data 0 ∧ Mapped st.data.dmem (reg st.data .rdi) (reg st.data .rdx).toNat ∧ Mapped st.data.dmem (reg st.data .rsi) (reg st.data .rdx).toNat ∧ NoWrap (reg st.data .rdi) (reg st.data .rdx).toNat ∧
      NoWrap (reg st.data .rsi) (reg st.data .rdx).toNat ∧ Apart (reg st.data .rdi) (reg st.data .rdx).toNat (reg st.data .rsi) (reg st.data .rdx).toNat ∧ Apart (reg st.data .rdi) (reg st.data .rdx).toNat (rspOf st.data) 8
    rw [hdi, hdx, hsi]
    exact ⟨LibcWitness.stackOk_zero hrt.1, hm, hA, hw, hwA, hap, dest_apart H h hF hSr hw hD h0⟩, hrt.1, .of_rt (h.rule H h16 (by omega)) hrt (by rw [hdi, hdx]; exact ho)⟩
  rw [← hpc] at hrun
  refine (eventually_reaches hrun).bind fun st' ⟨⟨hpc', hsp, ⟨⟨d, ⟨_, hb, hso, hsv⟩, hsc⟩, hk⟩, hdf⟩, hr'⟩ ↦ ?_
  simp only [hdi, hdx, hsi] at hb hso
  have hs : SameOutside st.data.dmem st'.data.dmem fun q ↦ InRange D n q ∨ scratch st.data Sr q := fun q hq ↦ (hsc q fun hx ↦ hq (.inr hx)).trans (hso q fun hx ↦ hq (.inl hx))
  refine cont st' hpc' (out_kept H h hSr hs hF hk hsp hdf fun q hq ↦ (hD q hq).1) hsv.1 (fun i hi ↦ ?_) hs (hr.trans hr')
  exact (hsc _ (off_scratch (hD _ (inRange_lt' hi)).2)).trans (copied hA hb hi)

/-- **A call of `memmove`**: the source may be anywhere. -/
theorem move_step (hspec : MemmoveSpec rt Sr) (hpc : st.pc = Kraken.label! "memmove") (hsi : reg st.data .rsi = A) (hA : Mapped st.data.dmem A n) (hwA : NoWrap A n)
    (cont : ∀ st', st'.pc = retOf st.data → CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ' lines' own st'.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) →
      (∀ i < n, st'.data.dmem.get? (D + BitVec.ofNat 64 i) = st.data.dmem.get? (A + BitVec.ofNat 64 i)) → (SameOutside st.data.dmem st'.data.dmem fun q ↦ InRange D n q ∨ scratch st.data Sr q) → Reaches s0 st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨hm, ho⟩ := mine_data H h (by omega) fun q hq ↦ (hD q hq).1
  have hrt := h.rtPre H (Sr := Sr) (by omega) hSr
  have hrun := hspec st.data ⟨by
    show StackOk st.data Sr ∧ Mapped st.data.dmem (reg st.data .rdi) (reg st.data .rdx).toNat ∧ Mapped st.data.dmem (reg st.data .rsi) (reg st.data .rdx).toNat ∧ NoWrap (reg st.data .rdi) (reg st.data .rdx).toNat ∧
      NoWrap (reg st.data .rsi) (reg st.data .rdx).toNat ∧ Apart (reg st.data .rdi) (reg st.data .rdx).toNat (rspOf st.data) 8
    rw [hdi, hdx, hsi]
    exact ⟨hrt.1, hm, hA, hw, hwA, dest_apart H h hF hSr hw hD h0⟩, .of_rt (h.rule H h16 (by omega)) hrt (by rw [hdi, hdx]; exact ho)⟩
  rw [← hpc] at hrun
  refine (eventually_reaches hrun).bind fun st' ⟨⟨hpc', hsp, ⟨⟨d, ⟨_, hb, hso, hsv⟩, hsc⟩, hk⟩, hdf⟩, hr'⟩ ↦ ?_
  simp only [hdi, hdx, hsi] at hb hso
  have hs : SameOutside st.data.dmem st'.data.dmem fun q ↦ InRange D n q ∨ scratch st.data Sr q := fun q hq ↦ (hsc q fun hx ↦ hq (.inr hx)).trans (hso q fun hx ↦ hq (.inl hx))
  refine cont st' hpc' (out_kept H h hSr hs hF hk hsp hdf fun q hq ↦ (hD q hq).1) hsv.1 (fun i hi ↦ ?_) hs (hr.trans hr')
  exact (hsc _ (off_scratch (hD _ (inRange_lt' hi)).2)).trans (copied hA hb hi)

/-- **A call of `memset` with zeros.** -/
theorem fill_step (hspec : MemsetSpec rt Sr) (hpc : st.pc = Kraken.label! "memset") (hsi : reg st.data .rsi = 0)
    (cont : ∀ st', st'.pc = retOf st.data → CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ' lines' own st'.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) →
      (∀ i < n, st'.data.dmem.get? (D + BitVec.ofNat 64 i) = some 0) → (SameOutside st.data.dmem st'.data.dmem fun q ↦ InRange D n q ∨ scratch st.data Sr q) → Reaches s0 st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨hm, ho⟩ := mine_data H h (by omega) fun q hq ↦ (hD q hq).1
  have hrt := h.rtPre H (Sr := Sr) (by omega) hSr
  have hrun := hspec st.data ⟨by
    show StackOk st.data 0 ∧ Mapped st.data.dmem (reg st.data .rdi) (reg st.data .rdx).toNat ∧ NoWrap (reg st.data .rdi) (reg st.data .rdx).toNat ∧
      Apart (reg st.data .rdi) (reg st.data .rdx).toNat (rspOf st.data) 8
    rw [hdi, hdx]
    exact ⟨LibcWitness.stackOk_zero hrt.1, hm, hw, dest_apart H h hF hSr hw hD h0⟩, hrt.1, .of_rt (h.rule H h16 (by omega)) hrt (by rw [hdi, hdx]; exact ho)⟩
  rw [← hpc] at hrun
  refine (eventually_reaches hrun).bind fun st' ⟨⟨hpc', hsp, ⟨⟨d, ⟨_, hb, hso, hsv⟩, hsc⟩, hk⟩, hdf⟩, hr'⟩ ↦ ?_
  simp only [hdi, hdx, hsi] at hb hso
  have hs : SameOutside st.data.dmem st'.data.dmem fun q ↦ InRange D n q ∨ scratch st.data Sr q := fun q hq ↦ (hsc q fun hx ↦ hq (.inr hx)).trans (hso q fun hx ↦ hq (.inl hx))
  refine cont st' hpc' (out_kept H h hSr hs hF hk hsp hdf fun q hq ↦ (hD q hq).1) hsv.1 (fun i hi ↦ ?_) hs (hr.trans hr')
  refine (hsc _ (off_scratch (hD _ (inRange_lt' hi)).2)).trans ((hb i (by rw [List.length_replicate]; exact hi)).trans ?_)
  rw [List.getElem_replicate]
  rfl

end

end

end

end ProverAsm.Whir.Open

#guard_axioms ProverAsm.Whir.Open.copy_step
#guard_axioms ProverAsm.Whir.Open.move_step
#guard_axioms ProverAsm.Whir.Open.fill_step
