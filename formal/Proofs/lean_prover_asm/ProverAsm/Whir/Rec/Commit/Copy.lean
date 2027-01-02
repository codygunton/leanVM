module

public import ProverAsm.Whir.Rec.Commit.Steps
public import ProverAsm.Whir.Rec.Kit.Heap
public import ProverAsm.Bus.X64.LayoutTables.Heap

/-!
# Calls that write a range of the frame or a held block, and no runtime memory

- `Mid.wrote`: such a call. `W`: the bytes that it may write beside its stack.
- `copy_step`: `memcpy` to a range of the frame.
- `copy_own`: `memcpy` to a new held block.
-/

namespace ProverAsm.Whir.Rec.Commit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit
open ProverAsm.Statement.Whir (proverStateBytes)

set_option linter.unusedSectionVars false

public section

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 m : MachineData} {d1 : DataMem} {own1 own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {L L' : List (Nat × Nat)} {k : Nat} {st s0 : MachineState}

/-- RSP after the return of a call of the body. -/
theorem rsp_back (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (h : CallKept rt S σ T pool wp tb cell sc (recFrame + 8) blocks ps m0 σ' lines' own m) (hS : recFrame + 8 ≤ S) {m' : MachineData}
    (hsp : rspOf m' = rspOf m + 8#64) : rspOf m' = rspOf m0 - BitVec.ofNat 64 recFrame := by
  have hr := H.rsp
  rw [hsp, h.rsp]
  apply BitVec.eq_of_toNat_eq
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, toNat_add_ofNat _ _ (by rw [H.sub hS]; omega), H.sub hS, H.sub (by omega)]
  omega

/-- **A call that wrote `W` and its stack.** `hW`: each byte of `W` is in a range `L'` of the frame or in no block of the cut and no byte of the frame. -/
theorem MidBase.wrote (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (h : MidBase rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 (recFrame + 8) σ' lines' own L m)
    (hn : Sr + (recFrame + 8) ≤ S) {m' : MachineData} (hsp : rspOf m' = rspOf m + 8#64) (hdf : m'.df = false) (hk : Kept m.dmem m'.dmem) {W : BitVec 64 → Prop}
    (hs : SameOutside m.dmem m'.dmem fun q ↦ W q ∨ scratch m Sr q) (hm : ∀ q, W q → Mine S ps own m0 q) (hf : ∀ o < frN, W (slot m0 recFrame o) → ∃ r ∈ L', r.1 ≤ o ∧ o < r.2)
    (ho : ∀ b ∈ own1, ∀ q, InRange b.1 b.2 q → ¬ W q) : MidBase rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ' lines' own (L ++ L') m' := by
  have hS : recFrame + 8 ≤ S := by omega
  refine ⟨h.kept.walk H (Nat.le_trans (by decide) hS) (rsp_back H h.kept hS hsp) (hdf.trans h.kept.df.symm) hk hs fun q hx ↦ hx.elim (hm q) fun hx ↦ h.kept.callee_mine H (by decide) hn hx,
    h.frame.trans fun o hlt hr ↦ hs _ fun hx ↦ hx.elim (fun hx ↦ ?_) (slot_scratch H hAr h.kept hn hlt), h.same.trans fun b hb q hx ↦ hs q fun hs ↦ hs.elim (ho b hb q hx) fun hs ↦ ?_, h.sub⟩
  · obtain ⟨r, hr', h1, h2⟩ := hf o hlt hx
    exact (hr r hr').elim (fun h ↦ absurd h (by omega)) fun h ↦ absurd h (by omega)
  · have := (h.kept.callee_stk H hn).mp hs
    exact h.kept.own_stk H (h.sub b hb) hx (H.stkR.mpr (by omega))

/-- So with a call that does not write the `ProverState`. -/
theorem Mid.wrote (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (h : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 (recFrame + 8) σ' lines' own L m)
    (hn : Sr + (recFrame + 8) ≤ S) {m' : MachineData} (hsp : rspOf m' = rspOf m + 8#64) (hdf : m'.df = false) (hk : Kept m.dmem m'.dmem) {W : BitVec 64 → Prop}
    (hs : SameOutside m.dmem m'.dmem fun q ↦ W q ∨ scratch m Sr q) (hm : ∀ q, W q → Mine S ps own m0 q) (hf : ∀ o < frN, W (slot m0 recFrame o) → ∃ r ∈ L', r.1 ≤ o ∧ o < r.2)
    (ho : ∀ b ∈ own1, ∀ q, InRange b.1 b.2 q → ¬ W q)
    (hq : ∀ q, InRange ps proverStateBytes q → ¬ W q) : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ' lines' own (L ++ L') m' :=
  ⟨h.toMidBase.wrote H hAr hn hsp hdf hk hs hm hf ho, fun q hx ↦ (hs q fun hs ↦ hs.elim (hq q hx) fun hs ↦ ps_stk H hx (H.stkR.mpr (by have := (h.kept.callee_stk H hn).mp hs; omega))).trans (h.state q hx)⟩

/-- The addresses of a range of the frame and of RSP at a call. -/
theorem frame_nat (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (h : CallKept rt S σ T pool wp tb cell sc (recFrame + 8) blocks ps m0 σ' lines' own m) (hS : recFrame + 8 ≤ S) {o : Nat} (ho : o ≤ recFrame) :
    (fr m0 o).toNat = (rspOf m0).toNat - recFrame + o ∧ (rspOf m).toNat = (rspOf m0).toNat - (recFrame + 8) := by
  have hr := H.rsp
  refine ⟨?_, by rw [h.rsp, H.sub (by omega)]⟩
  unfold fr
  rw [toNat_add_ofNat _ _ (by rw [H.sub (by omega)]; omega), H.sub (by omega)]

/-- A byte of a range of the frame is a slot of it. -/
theorem slot_of {o n : Nat} {q : BitVec 64} (hq : InRange (fr m0 o) n q) : ∃ i < n, q = slot m0 recFrame (o + i) := by
  refine ⟨(q - fr m0 o).toNat, hq, ?_⟩
  unfold slot
  rw [BitVec.ofNat_add, ← BitVec.add_assoc]
  show q = fr m0 o + _
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]

/-- **`memcpy` to a range of the frame** from memory that is apart from it. -/
theorem copy_step (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hspec : MemcpySpec rt Sr) (hSr : Sr + (recFrame + 8) ≤ S)
    (hM : Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 (recFrame + 8) σ' lines' own L st.data) (hpc : st.pc = Kraken.label! "memcpy") (hr : Reaches s0 st) {o n : Nat} {p : BitVec 64}
    (ho : o + n + 48 ≤ recFrame) (hdi : reg st.data .rdi = fr m0 o) (hsi : reg st.data .rsi = p) (hdx : (reg st.data .rdx).toNat = n) (hp : Mapped st.data.dmem p n) (hw : NoWrap p n) (ha : Apart (fr m0 o) n p n)
    {R : MachineState → Prop}
    (cont : ∀ st', Mid rt S σ T pool wp tb cell sc blocks ps m0 d1 own1 recFrame σ' lines' own (L ++ [(o, o + n)]) st'.data → st'.pc = retOf st.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) →
      (∀ i < n, st'.data.dmem.get? (fr m0 o + BitVec.ofNat 64 i) = st.data.dmem.get? (p + BitVec.ofNat 64 i)) → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hk := hM.kept
  have hS : recFrame + 8 ≤ S := by omega
  have h48 : 48 ≤ S := Nat.le_trans (by decide) hS
  obtain ⟨f1, f2, f3⟩ := frame_lent H hk hSr ho
  have hrt := hk.rtPre H (by omega) hSr
  have hnot : ∀ q, CopyMem Sr st.data q → ¬ σ'.own q := fun q hq ↦ by
    rcases hq with hq | hq
    · rw [hdi, hdx] at hq
      have hL : Lent S Sr ps own m0 st.data [(fr m0 o, n)] := fun r hr ↦ by
        obtain rfl := List.mem_singleton.mp hr
        exact ⟨f1, f3⟩
      exact (hL.now H hk h48 ⟨_, List.mem_singleton.mpr rfl, hq⟩).1
    · exact hrt.2.2.2.1 q hq
  have hpre : MemcpyPre st.data ∧ StackOk st.data Sr ∧ DataRule rt (CopyMem Sr st.data) st.data := by
    refine ⟨?_, hrt.1, .of_inv (hk.rule H (by decide) (by omega)) hrt.2.1 hnot⟩
    unfold MemcpyPre
    simp only
    rw [hdi, hsi, hdx]
    refine ⟨⟨by omega, hrt.1.2.1, fun i hi ↦ ?_⟩, f2, hp, f1, hw, ha, ?_⟩
    · have h1 := hrt.1.2.2 (Sr + i) (by omega)
      have e : rspOf st.data - BitVec.ofNat 64 Sr + BitVec.ofNat 64 (Sr + i) = rspOf st.data - BitVec.ofNat 64 0 + BitVec.ofNat 64 i := by
        rw [BitVec.ofNat_add, ← BitVec.add_assoc, BitVec.sub_add_cancel]
        simp
      rwa [e] at h1
    · obtain ⟨n1, n2⟩ := frame_nat H hk (by omega) (o := o) (by omega)
      have := H.rsp
      unfold Apart
      omega
  refine lib_step hspec hpc hpre hr fun st' hpc' hsp' hq _ hr' ↦ ?_
  obtain ⟨⟨⟨d, hq, hds⟩, hkept⟩, hdf⟩ := hq
  obtain ⟨-, hb, hso, hsv⟩ := hq
  rw [hdi, hsi, hdx] at hb
  rw [hdi, hdx] at hso
  refine cont st' (hM.wrote H hAr hSr hsp' hdf hkept (W := InRange (fr m0 o) n) (fun q hq ↦ ?_) (fun q hq ↦ (f3 q hq).1) (fun o' ho' hq ↦ ?_) (fun b hb q hq hx ↦ ?_) fun q hq hx ↦ ?_) hpc' hsv.1 (fun i hi ↦ ?_) hr'
  · have h1 := hso q fun h ↦ hq (.inl h)
    have h2 := hds q fun h ↦ hq (.inr h)
    exact h2.trans h1
  · obtain ⟨i, hi, he⟩ := slot_of hq
    have hr := H.rsp
    have e1 := H.slot_nat hAr.wrap (F := recFrame) (by omega) ho'
    have e2 := H.slot_nat hAr.wrap (F := recFrame) (by omega) (o := o + i) (by omega)
    rw [he, e2] at e1
    exact ⟨_, List.mem_singleton.mpr rfl, by simp only; omega, by simp only; omega⟩
  · obtain ⟨i, hi, rfl⟩ := slot_of hx
    have hs := slot_cases H hAr (F := recFrame) (by omega) (o := o + i) (by omega)
    exact (hk.own_src (hM.sub b hb) hq).elim hs.1.1 fun ⟨r, hr, hi⟩ ↦ hs.1.2.2 ⟨r, List.mem_cons_of_mem _ hr, hi⟩
  · obtain ⟨i, hi, rfl⟩ := slot_of hx
    exact (slot_cases H hAr (F := recFrame) (by omega) (o := o + i) (by omega)).1.2.2 ⟨_, List.mem_cons_self, hq⟩
  · have h1 := hds (fr m0 o + BitVec.ofNat 64 i) fun h ↦ (f3 _ (inRange_lt' hi)).2 (by unfold scratchRet; unfold scratch at h; unfold InRange at h ⊢; omega)
    have h2 := ProverAsm.Bus.X64.LayoutTables.same_of_bytesOf hb hp (o := 0) (m := n) (by omega) i hi
    have e0 : ∀ a : BitVec 64, off a 0 = a := fun a ↦ by unfold off; simp
    rw [e0, e0] at h2
    exact h1.trans h2

end

end

end ProverAsm.Whir.Rec.Commit
