module

public import ProverAsm.Bus.X64.BalanceCallees.PushTerms.Push.Const

/-!
# `leaf::push_terms`: what its calls share

A call leaf of a cut whose regions are the frame or bytes the function only reads (`RegOk`), RSP at the
callees' return slot, 112 bytes below the entry's: the callee's effect (`call_eff`) from its `RtPost`, the
terms' `Vec` and buffer and the constant (`G`) its gift; the constant untouched when it is not given
(`r8_out`); the terms and the runtime after it (`acc_after`).
-/

namespace ProverAsm.Bus.X64.BalanceCallees.PushTerms.Push

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Finish ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Bus.Leaves (Term Coord pushTerms)
open ProverAsm.Commit.X64 (toNat_sub_ofNat unm_of_kept)
open ProverAsm.Statement.TranscriptTier (NotOwned)

set_option Elab.async false
set_option linter.unusedSectionVars false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {SS : Nat} {σ0 : RtState} {c : Coord} {w : E} {pub : Nat}
  {ts : Array Term} {kc : E} {tp : BitVec 64} {cap : Nat} {inputs : BitVec 64 → Prop} {m0 : MachineData}

/-- The frame's base, 112 bytes below the entry's RSP. -/
abbrev frB (m0 : MachineData) : BitVec 64 := rspOf m0 - BitVec.ofNat 64 112

namespace Facts
variable (h : Facts rt SS σ0 c w pub ts kc tp cap inputs m0)
include h

/-- The buffer is off the entry's stack. -/
theorem buf_off0 {σ : RtState} {d : MachineData} (hσ : RtIn rt σ0 m0 (Xv m0 tp cap) σ d) {tp' : BitVec 64}
    {cap' : Nat} {ts' : Array Term} (hB : Buf σ0 m0 tp cap σ d tp' cap' ts') : OffStack m0 SS tp' (48 * cap') := by
  obtain ⟨hS0, hS1⟩ := h.stack
  rcases hB.2.2.2.1 with ⟨rfl, rfl⟩ | hpos
  · exact h.reg_parts.2.2.2.1.1
  have hnw := h.buf_nw hσ hB
  refine ⟨hnw, ProverAsm.Commit.X64.Standard.apart_of_not_inRange hnw
    (by rw [toNat_sub_ofNat hS0]; omega) (by omega) (by omega) fun i hi hin => ?_⟩
  obtain ⟨j, hj, he⟩ := ProverAsm.Commit.X64.InRange.exists hin
  refine h.src_off (he ▸ hB.2.2.2.2.1 j hj) ?_
  unfold scratchRet
  exact ProverAsm.Commit.X64.inRange_add _ hi

/-- A range of the frame is apart from a range off the stack. -/
theorem frame_apart {b : BitVec 64} {n : Nat} (ho : OffStack m0 SS b n) {o len : Nat} (hol : o + len ≤ 120)
    (hl : 0 < len) (hS : 112 ≤ SS) : Apart (frB m0 + BitVec.ofNat 64 o) len b n := by
  obtain ⟨hS0, hS1⟩ := h.stack
  obtain ⟨hnw, hap⟩ := ho
  unfold Apart at hap ⊢
  rw [toNat_sub_ofNat hS0] at hap
  rw [toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)]
  omega

/-- A byte of the frame is on the entry's stack. -/
theorem frame_ret {o len : Nat} (hol : o + len ≤ 120) (hl : 0 < len) (hS : 112 ≤ SS) {a : BitVec 64}
    (ha : InRange (frB m0 + BitVec.ofNat 64 o) len a) : scratchRet m0 SS a := by
  obtain ⟨hS0, hS1⟩ := h.stack
  have hb : (frB m0 + BitVec.ofNat 64 o).toNat = (rspOf m0).toNat - 112 + o := by
    rw [toNat_add_ofNat _ _ (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)]
  rw [inRange_iff (by rw [hb]; omega), hb] at ha
  exact frame_stack h.rt hS (by omega) (by omega)

/-- **A constant byte across a call**: the runtime's at no time, not on the callee's stack, not the `Vec`'s or
the buffer's, data memory. -/
theorem r8_out {σ : RtState} {d1 : MachineData}
    (hno : NotOwned σ [(reg m0 .rcx, 24), (reg m0 .r8, 24)]) (hk1 : Kept m0.dmem d1.dmem)
    (hrsp : rspOf d1 = frB m0) {Sr : Nat} (hSr : Sr + 112 ≤ SS) {tp' : BitVec 64} {cap' : Nat}
    (hsrc : ∀ i < 48 * cap', Src σ0 m0 tp cap (tp' + BitVec.ofNat 64 i))
    {a : BitVec 64} (ha : InRange (reg m0 .r8) 24 a) :
    ¬(σ.own a ∨ scratch d1 Sr a ∨ (InRange (reg m0 .rcx) 24 a ∨ InRange tp' (48 * cap') a) ∨
      (d1.dmem.get? a).isNone) := by
  have hM := h.r8_mine ha
  rintro (ho | hs | (hv | ht) | hn)
  · exact hno a ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ha⟩ ho
  · exact hM.not_out h.rt (callee_out (X := Xv m0 tp cap) h.rt hSr hrsp hs).1
  · exact hM.2.2.2 (.inl hv)
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists ht
    exact Facts.src_not_mine (hsrc i hi) hM
  · have := hk1 a hM.1
    rw [Option.isNone_iff_eq_none.mp hn] at this; cases this

/-- **A callee's effect**: its footprint `Rc` (the runtime's memory, its stack, the `Vec` and the buffer, bytes
not data memory) misses the cut's regions; its gift `G` lies in the `Vec`, the buffer and the ranges `clim`. -/
theorem call_eff {A B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP k m0 σ0 SS tp cap A P g st)
    (hreg : ∀ (r : Nat) (b : BitVec 64) (n : Nat), (A.envAt k g st.data).regions[r]? = some (b, n) → RegOk σ0 SS m0 (Xv m0 tp cap) 112 b n)
    {σ : RtState} {d1 d2 : MachineData} (hσ : RtIn rt σ0 m0 (Xv m0 tp cap) σ d1) {tp' : BitVec 64} {cap' : Nat}
    (hsrc : ∀ i < 48 * cap', Src σ0 m0 tp cap (tp' + BitVec.ofNat 64 i)) (hk1 : Kept m0.dmem d1.dmem)
    (hk01 : Kept st.data.dmem d1.dmem) (hrsp : rspOf d1 = frB m0) {Sr : Nat} (hSr : Sr + 112 ≤ SS)
    {clim : List (Nat × Nat × Nat)} {G : BitVec 64 → Prop}
    (hG : ∀ a, G a → InRange (reg m0 .rcx) 24 a ∨ InRange tp' (48 * cap') a ∨ InLim (A.envAt k g st.data) clim a)
    {σ2 : RtState} (hpost : RtPost rt Sr σ σ2 G d1 d2) {g' : Nat → BitVec 64} {p : Nat} :
    CallEff (A.envAt k g st.data) (OutF σ0 SS 112 m0 (Xv m0 tp cap)) m0 B g' p clim
      (fun a => σ.own a ∨ scratch d1 Sr a ∨ (InRange (reg m0 .rcx) 24 a ∨ InRange tp' (48 * cap') a) ∨
        (d1.dmem.get? a).isNone) d1 d2 := by
  have hS : 112 ≤ SS := by omega
  refine ⟨hpost.2.2.2.1.mono fun a ha => ?_, fun a ha => ?_, fun r b n hr i hi hRc => ?_, hpost.1.2,
    hpost.1.1⟩
  · rcases ha with ha | ha | ha | ha
    · exact .inr (.inl (.inl ha))
    · exact .inr (.inl (.inr (.inl ha)))
    · rcases hG a ha with h1 | h1 | h1
      · exact .inr (.inl (.inr (.inr (.inl (.inl h1)))))
      · exact .inr (.inl (.inr (.inr (.inl (.inr h1)))))
      · exact .inl h1
    · exact .inr (.inl (.inr (.inr (.inr ha))))
  · rcases ha with ha | ha | (ha | ha) | ha
    · rcases hσ.2.2.2 a ha with h1 | h1 | h1
      · exact .inl (.inl h1)
      · exact .inr h1
      · exact .inl (.inr (.inr h1))
    · exact .inl (callee_out h.rt hSr hrsp ha).1
    · exact .inl (.inr (.inr (.inl ha)))
    · obtain ⟨j, hj, rfl⟩ := ProverAsm.Commit.X64.InRange.exists ha
      rcases hsrc j hj with h1 | h1 | h1
      · exact .inl (.inl h1)
      · exact .inr h1
      · exact .inl (.inr (.inr (.inr h1)))
    · exact .inr (unm_of_kept hk1 ha)
  · have hR := hreg r b n hr
    obtain ⟨hmap, hout⟩ := hR.facts h.rt hS h.x_off hi
    rcases hRc with h1 | h1 | (h1 | h1) | h1
    · exact hR.not_own h.rt hS h.x_off hσ hi h1
    · exact hR.call_apart h.rt hSr h.x_off hσ hrsp (G := fun _ => False) (fun _ h => h.elim) hi (.inr (.inl h1))
    · exact hout (.inr (.inr (.inl h1)))
    · obtain ⟨j, hj, he⟩ := ProverAsm.Commit.X64.InRange.exists h1
      rcases he ▸ hsrc j hj with h2 | h2 | h2
      · exact hout (.inl h2)
      · unfold Unm at h2; rw [Option.isNone_iff_eq_none.mp h2] at hmap; cases hmap
      · exact hout (.inr (.inr (.inr h2)))
    · have := hk01 _ (hA.wf.mapped r b n hr i hi)
      rw [Option.isNone_iff_eq_none.mp h1] at this; cases this

/-- **The terms and the constant after a callee** that writes the terms and maybe the constant, from its
return. -/
theorem acc_after {σ σ2 : RtState} {d1 d2 : MachineData} (hσ : RtIn rt σ0 m0 (Xv m0 tp cap) σ d1)
    {tp' : BitVec 64} {cap' : Nat} {ts' : Array Term} (hB : Buf σ0 m0 tp cap σ d1 tp' cap' ts')
    (hno : NotOwned σ [(reg m0 .rcx, 24), (reg m0 .r8, 24)]) (hk1 : Kept m0.dmem d1.dmem)
    {Sr : Nat} {G : BitVec 64 → Prop}
    (hpost : RtPost rt Sr σ σ2 G d1 d2)
    (hG : ∀ a, G a → InRange (reg m0 .rcx) 24 a ∨ InRange tp' (48 * cap') a ∨ InRange (reg m0 .r8) 24 a)
    (hlive : ∀ b ∈ σ.live, b ≠ (tp', 48 * cap') → b ∈ σ2.live) (hnoV : NotOwned σ2 [(reg m0 .rcx, 24)])
    (hnoK : ∀ a, InRange (reg m0 .r8) 24 a → ¬G a)
    {tp2 : BitVec 64} {cap2 : Nat} {ts2 : Array Term} (hT : TermsAt d2.dmem (reg m0 .rcx) tp2 ts2)
    (hU : UsizeAt d2.dmem (reg m0 .rcx) cap2) (hl2 : cap2 = 0 ∨ (tp2, 48 * cap2) ∈ σ2.live)
    (hown : (tp2, cap2) = (tp', cap') ∨ 0 < cap2 ∧
      Statement.Bus.X64.Owned Sr σ σ2 (InRange tp' (48 * cap')) d1 d2 tp2 (48 * cap2))
    (hdf : d2.df = false) {x : E} (hx : BytesAt d2.dmem (reg m0 .r8) x.toBytes) :
    Acc rt σ0 m0 tp cap (ts2, x) d2 := by
  have hno2 : NotOwned σ2 [(reg m0 .rcx, 24), (reg m0 .r8, 24)] := by
    rintro a ⟨r, hr, hin⟩ ho
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact hnoV a ⟨_, List.mem_singleton_self _, hin⟩ ho
    · rcases hpost.2.2.2.2.1 a ho with h1 | h1 | h1
      · exact hno a ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, hin⟩ h1
      · have := hk1 a (h.r8_mine hin).1
        rw [Option.isNone_iff_eq_none.mp h1] at this; cases this
      · exact hnoK a hin h1
  obtain ⟨hσ2, hB2⟩ := h.buf_after hk1 hσ hB hno hpost hG hlive hno2 hT hU hl2 hown
  exact ⟨hdf, σ2, tp2, cap2, hσ2, hB2, hno2, hx⟩

/-! ## The arms' cuts -/

omit h in
/-- The arm's regions: the frame, `w`, the constant, the nibble table, the coordinate's bytes. -/
theorem arm_regions {i : Nat} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP k m0 σ0 SS tp cap (arm i (csize c)) P g st) :
    ((arm i (csize c)).envAt k g st.data).regions =
      [(frB m0, 120), (reg m0 .rsi, 24), (reg m0 .r8, 24), (nibA, 16), (reg m0 .rdi, csize c)] := by
  have h19 : g 19 = nibA := by
    have hb : ((arm i (csize c)).envAt k g st.data).regions[3]? = some (g 19, 16) := rfl
    rw [← Env.base_eq hb]
    exact hA.m.labels _ _ rfl
  show [(g 17, 120), (g Reg64.rsi.idx, 24), (g Reg64.r8.idx, 24), (g 19, 16), (g Reg64.rdi.idx, csize c)] = _
  rw [base17 hA, hA.fixed.regs .rsi, hA.fixed.regs .r8, hA.fixed.regs .rdi, h19]

/-- The arm's regions are the frame or bytes the function only reads. -/
theorem arm_regOk {i : Nat} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP k m0 σ0 SS tp cap (arm i (csize c)) P g st) :
    ∀ (r : Nat) (b : BitVec 64) (n : Nat), ((arm i (csize c)).envAt k g st.data).regions[r]? = some (b, n) →
      RegOk σ0 SS m0 (Xv m0 tp cap) 112 b n := fun r b n hr => by
  rw [arm_regions hA] at hr
  match r, hr with
  | 0, hr => cases hr; exact .inl ⟨rfl, rfl⟩
  | 1, hr => cases hr; exact .inr fun i hi => h.mine_w hi
  | 2, hr => cases hr; exact .inr fun i hi => h.mine_k hi
  | 3, hr => cases hr; exact .inr fun i hi => h.mine_nib hi
  | 4, hr => cases hr; exact .inr fun i hi => h.mine_coord hi

/-- The arm writes only its frame. -/
theorem arm_dirty (hS : 112 ≤ SS) {i : Nat} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP k m0 σ0 SS tp cap (arm i (csize c)) P g st) :
    ∀ a, InLim ((arm i (csize c)).envAt k g st.data) (arm i (csize c)).dirty a →
      scratch m0 SS a ∨ InRange (reg m0 .r8) 24 a :=
  fun a ha => .inl (inLim_scratch h.rt hS hA rfl (l := [(0, 0, 112)]) (by decide) ha)

/-- An arm's load of limb `l` of `w`. -/
theorem arm_w (hS : 112 ≤ SS) {i : Nat} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP k m0 σ0 SS tp cap (arm i (csize c)) P g st) {l : Nat} (hl : l < 3) :
    ((arm i (csize c)).envAt k g st.data).load 1 (8 * l) 8 = AddTerm.limbW w l := by
  obtain ⟨-, ⟨⟨hnW, -⟩, -⟩, ⟨⟨hnK, -⟩, -⟩, -, -, -, -, -, -, -, -, hWK, -⟩ := h.reg_parts
  refine (ProverAsm.Bus.X64.Coarsen.load_usize (reg_region hA (j := 1) (r := .rsi) rfl) ?_).trans (ofNat_toNat64 _)
  refine ProverAsm.Bus.X64.UsizeAt.of_eq (AddTerm.eBytes_usize h.hw hl) fun i hi => ?_
  rw [addr_add]
  exact h.keep_at hA (h.arm_dirty hS hA) (h.mine_w (by omega)) fun hr =>
    Apart.not_inRange hWK hnW hnK (show 8 * l + i < 24 by omega) hr

/-- An arm's load of a coordinate's `usize` field. -/
theorem arm_usize (hS : 112 ≤ SS) {i : Nat} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP k m0 σ0 SS tp cap (arm i (csize c)) P g st) {o v : Nat} (ho : o + 8 ≤ csize c)
    (hu : UsizeAt m0.dmem (off (reg m0 .rdi) o) v) :
    ((arm i (csize c)).envAt k g st.data).load 4 o 8 = BitVec.ofNat 64 v := by
  refine ProverAsm.Bus.X64.Coarsen.load_usize (reg_region hA (j := 4) (r := .rdi) rfl) ?_
  refine ProverAsm.Bus.X64.UsizeAt.of_eq (a := reg m0 .rdi + BitVec.ofNat 64 o) hu fun i hi => ?_
  rw [addr_add]
  exact h.keep_at hA (h.arm_dirty hS hA) (h.mine_coord (by omega)) (h.coord_not_k (by omega))

/-- An arm's load of a coordinate's `K` field. -/
theorem arm_k (hS : 112 ≤ SS) {i : Nat} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP k m0 σ0 SS tp cap (arm i (csize c)) P g st) {o : Nat} {x : K}
    (ho : o + 8 ≤ csize c) (hx : BytesAt m0.dmem (off (reg m0 .rdi) o) x.toBytes) :
    ((arm i (csize c)).envAt k g st.data).load 4 o 8 = x.lane.toBitVec :=
  (h.arm_usize hS hA ho (kBytes_usize hx)).trans (ofNat_toNat64 _)

end Facts

end

end

end ProverAsm.Bus.X64.BalanceCallees.PushTerms.Push
