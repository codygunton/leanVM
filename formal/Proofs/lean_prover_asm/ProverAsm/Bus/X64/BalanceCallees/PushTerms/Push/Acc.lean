module

public import ProverAsm.Bus.X64.BalanceCallees.PushTerms.Push.Facts
public import ProverAsm.Bus.X64.BalanceCallees.PushTerms.AddTerm.Facts
public import ProverAsm.Commit.X64.StandardBase

/-!
# `leaf::push_terms`: the terms and the constant between calls

`Acc r d`: in `d`, the terms and the constant are `r`; the runtime at some `σ` (`RtIn`), the terms in a buffer
(`Buf`) whose bytes are `Src`, the entry's live blocks but its buffer kept and none the current buffer; neither
the `Vec` nor the constant the runtime's. `acc0`: at the start, with only the frame written (`Same0`).
-/

namespace ProverAsm.Bus.X64.BalanceCallees.PushTerms.Push

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Commit.X64.Finish ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Callees
open ProverAsm.Model.Bus.Leaves (Term Coord pushTerms)
open ProverAsm.Commit.X64 (toNat_sub_ofNat Apart.symm)
open ProverAsm.Statement.TranscriptTier (NotOwned InRegions)
open ProverAsm.Statement.Bus.X64 (Owned)

set_option Elab.async false
set_option linter.unusedSectionVars false

@[expose] public section

/-- Only the frame (112 bytes below the return address, and it) written since the entry. -/
def Same0 (m0 d : MachineData) : Prop :=
  SameOutside m0.dmem d.dmem (InRange (rspOf m0 - BitVec.ofNat 64 112) 120)

/-- The terms `ts'` in the buffer `tp'` of `cap'` entries, for the runtime at `σ` in `d`. -/
def Buf [Kraken.Labels] (σ0 : RtState) (m0 : MachineData) (tp : BitVec 64) (cap : Nat) (σ : RtState)
    (d : MachineData) (tp' : BitVec 64) (cap' : Nat) (ts' : Array Term) : Prop :=
  TermsAt d.dmem (reg m0 .rcx) tp' ts' ∧ UsizeAt d.dmem (reg m0 .rcx) cap' ∧ (cap' = 0 ∨ (tp', 48 * cap') ∈ σ.live) ∧
    ((tp' = tp ∧ cap' = cap) ∨ 0 < cap') ∧ (∀ i < 48 * cap', Src σ0 m0 tp cap (tp' + BitVec.ofNat 64 i)) ∧
    ∀ b ∈ σ0.live, b ≠ (tp, 48 * cap) → b ∈ σ.live ∧ b ≠ (tp', 48 * cap')

/-- **Between calls**: the terms and the constant are `r`. -/
def Acc [Kraken.Labels] (rt : Runtime) (σ0 : RtState) (m0 : MachineData) (tp : BitVec 64) (cap : Nat)
    (r : Array Term × E) (d : MachineData) : Prop :=
  d.df = false ∧ ∃ σ tp' cap', RtIn rt σ0 m0 (Xv m0 tp cap) σ d ∧ Buf σ0 m0 tp cap σ d tp' cap' r.1 ∧
    NotOwned σ [(reg m0 .rcx, 24), (reg m0 .r8, 24)] ∧ BytesAt d.dmem (reg m0 .r8) r.2.toBytes

/-! ## Moving the terms -/

/-- The terms read only their `Vec`'s 24 bytes and their elements'. -/
theorem TermsAt.move' {d d' : DataMem} {a p : BitVec 64} {ts : Array Term} (h : TermsAt d a p ts)
    (hv : ∀ i < 24, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i))
    (he : ∀ i < 48 * ts.size, d'.get? (p + BitVec.ofNat 64 i) = d.get? (p + BitVec.ofNat 64 i)) :
    TermsAt d' a p ts := by
  obtain ⟨⟨cp, h0, h8, h16, hle⟩, hel⟩ := h
  have mv : ∀ {o v}, o + 8 ≤ 24 → UsizeAt d (off a o) v → UsizeAt d' (off a o) v := fun ho hu =>
    ProverAsm.Bus.X64.UsizeAt.of_eq hu fun i hi => by rw [off, addr_add]; exact hv _ (by omega)
  refine ⟨⟨cp, ?_, mv (by omega) h8, mv (by omega) h16, hle⟩, fun i hi => ?_⟩
  · have := mv (o := 0) (by omega) (by simpa [off] using h0)
    simpa [off] using this
  · refine PushTerms.AddTerm.TermAt.move (hel i hi) fun j hj => ?_
    rw [off, addr_add]
    exact he _ (by
      have : (i + 1) * 48 ≤ ts.size * 48 := Nat.mul_le_mul_right _ hi
      rw [Nat.add_mul] at this; omega)

/-! ## The start -/

namespace Facts
variable [Kraken.Labels] {rt : Runtime} {SS : Nat} {σ0 : RtState} {c : Coord} {w : E} {pub : Nat}
  {ts : Array Term} {kc : E} {tp : BitVec 64} {cap : Nat} {inputs : BitVec 64 → Prop} {m0 : MachineData}
  (h : Facts rt SS σ0 c w pub ts kc tp cap inputs m0)
include h

/-- A frame byte, by its offset below the return address. -/
theorem in_frame (hS : 112 ≤ SS) {a : BitVec 64} (ha : InRange (rspOf m0 - BitVec.ofNat 64 112) 120 a) :
    scratchRet m0 SS a := by
  obtain ⟨hS0, hS1⟩ := h.stack
  rw [inRange_iff (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)] at ha
  exact frame_stack h.rt hS (by omega) (by omega)

/-- A range off the stack has no frame byte. -/
theorem off_frame (hS : 112 ≤ SS) {b : BitVec 64} {n : Nat} (ho : OffStack m0 SS b n) {i : Nat} (hi : i < n) :
    ¬InRange (rspOf m0 - BitVec.ofNat 64 112) 120 (b + BitVec.ofNat 64 i) := fun hf => by
  obtain ⟨hS0, hS1⟩ := h.stack
  have := h.in_frame hS hf
  obtain ⟨hnw, hap⟩ := ho
  unfold scratchRet at this
  unfold NoWrap at hnw
  unfold Apart at hap
  rw [toNat_sub_ofNat hS0] at hap
  rw [inRange_iff (by rw [toNat_sub_ofNat hS0]; omega), toNat_sub_ofNat hS0, toNat_add_ofNat _ _ (by omega)] at this
  omega

/-- The runtime at the entry. -/
theorem rtIn0 : RtIn rt σ0 m0 (Xv m0 tp cap) σ0 m0 :=
  ⟨h.rt.2.1, h.rt.2.2.1, h.rt.2.2.2.2.1, fun _ ha => .inl ha⟩

/-- The terms' count is within the capacity. -/
theorem size_le : ts.size ≤ cap := by
  obtain ⟨⟨cp, h0, -, -, hle, -⟩, -⟩ := h.terms
  have := usize_unique' h0 h.hcap
  omega

/-- **At the start**: only the frame written, the terms and the constant the entry's. -/
theorem acc0 (hS : 112 ≤ SS) {d : MachineData} (hd : Same0 m0 d) (hk : Kept m0.dmem d.dmem) (hdf : d.df = false) :
    Acc rt σ0 m0 tp cap (ts, kc) d := by
  obtain ⟨⟨hoV, hnV⟩, -, ⟨hoK, hnK⟩, ⟨hoT, -⟩, -⟩ := h.reg_parts
  refine ⟨hdf, σ0, tp, cap, h.rtIn0.frame hd hk (fun a ha ho => (stack_ok h.rt (h.in_frame hS ha)).2 ho)
    (fun l hl i hi hf => h.rt.2.2.2.2.2 l hl i hi (h.in_frame hS hf)), ⟨?_, ?_, h.live, .inl ⟨rfl, rfl⟩,
      fun i _ => .inr (.inr (ProverAsm.Commit.X64.inRange_add tp (by omega))), fun b hb hne => ⟨hb, hne⟩⟩,
      fun p ⟨r, hr, hin⟩ => ?_, fun i hi => (hd _ (h.off_frame hS hoK (by rw [eBytes_length] at hi; exact hi))).trans
        (h.hk i hi)⟩
  · refine TermsAt.move' h.terms (fun i hi => hd _ (h.off_frame hS hoV hi)) fun i hi => hd _ ?_
    exact h.off_frame hS hoT (by have := h.size_le; simp only at hi; omega)
  · exact ProverAsm.Bus.X64.UsizeAt.of_eq h.hcap fun i hi => hd _ (h.off_frame hS hoV (by omega))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hin
    rcases hr with rfl | rfl
    · exact hnV i hi
    · exact hnK i hi

end Facts

/-! ## The buffer as a callee's region -/

/-- Two members of a pairwise apart list. -/
theorem pw_apart {l : List (BitVec 64 × Nat)} (h : l.Pairwise fun b b' => Apart b.1 b.2 b'.1 b'.2)
    {a b : BitVec 64 × Nat} (ha : a ∈ l) (hb : b ∈ l) (hne : a ≠ b) : Apart a.1 a.2 b.1 b.2 := by
  induction l with
  | nil => cases ha
  | cons x l ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact absurd rfl hne
    · exact h.1 _ hb'
    · exact Apart.symm (h.1 _ ha')
    · exact ih h.2 ha' hb'

namespace Facts
variable [Kraken.Labels] {rt : Runtime} {SS : Nat} {σ0 : RtState} {c : Coord} {w : E} {pub : Nat}
  {ts : Array Term} {kc : E} {tp : BitVec 64} {cap : Nat} {inputs : BitVec 64 → Prop} {m0 : MachineData}
  (h : Facts rt SS σ0 c w pub ts kc tp cap inputs m0)
include h

omit h in
/-- A live block: no wrap, positive, none of the runtime's, apart from the GOT slots. -/
theorem live_facts {σ : RtState} {d : MachineData} (hσ : RtIn rt σ0 m0 (Xv m0 tp cap) σ d) {b : BitVec 64 × Nat}
    (hb : b ∈ σ.live) : NoWrap b.1 b.2 ∧ 0 < b.2 ∧ (∀ i < b.2, ¬σ.own (b.1 + BitVec.ofNat 64 i)) ∧
      GotApart b.1 b.2 ∧ Mapped d.dmem b.1 b.2 :=
  ⟨(hσ.2.1.2.2 b hb).2.1, (hσ.2.1.2.2 b hb).2.2.2.2.1, hσ.2.1.1 b hb, hσ.2.2.1.2.1 b hb, (hσ.2.1.2.2 b hb).1⟩

/-- **The buffer is apart from a range none of whose bytes it may take**, apart from the entry's buffer. -/
theorem buf_apart {σ : RtState} {d : MachineData} (hσ : RtIn rt σ0 m0 (Xv m0 tp cap) σ d) {tp' : BitVec 64}
    {cap' : Nat} {ts' : Array Term} (hB : Buf σ0 m0 tp cap σ d tp' cap' ts') {b : BitVec 64} {n : Nat}
    (hnw : NoWrap b n) (hn : 0 < n) (hs : ∀ i < n, ¬Src σ0 m0 tp cap (b + BitVec.ofNat 64 i))
    (hbT : Apart b n tp (48 * cap)) : Apart b n tp' (48 * cap') := by
  obtain ⟨-, -, hl, hsame, hsrc, -⟩ := hB
  rcases hsame with ⟨rfl, rfl⟩ | hpos
  · exact hbT
  rcases hl with h0 | hl
  · omega
  obtain ⟨hnw', hp', -⟩ := live_facts hσ hl
  refine ProverAsm.Commit.X64.Standard.apart_of_not_inRange hnw hnw' hn hp' fun i hi hin => ?_
  obtain ⟨j, hj, he⟩ := ProverAsm.Commit.X64.InRange.exists hin
  exact hs j hj (he ▸ hsrc i hi)

/-- The buffer's bytes are none of the runtime's. -/
theorem buf_not_own {σ : RtState} {d : MachineData} (hσ : RtIn rt σ0 m0 (Xv m0 tp cap) σ d) {tp' : BitVec 64}
    {cap' : Nat} {ts' : Array Term} (hB : Buf σ0 m0 tp cap σ d tp' cap' ts') {i : Nat} (hi : i < 48 * cap') :
    ¬σ.own (off tp' i) := by
  rcases hB.2.2.1 with h0 | hl
  · omega
  exact (live_facts hσ hl).2.2.1 i hi

/-- The buffer is apart from the GOT slots. -/
theorem buf_got {σ : RtState} {d : MachineData} (hσ : RtIn rt σ0 m0 (Xv m0 tp cap) σ d) {tp' : BitVec 64}
    {cap' : Nat} {ts' : Array Term} (hB : Buf σ0 m0 tp cap σ d tp' cap' ts') : GotApart tp' (48 * cap') := by
  rcases hB.2.2.2.1 with ⟨rfl, rfl⟩ | hpos
  · exact (h.regs.1 (tp', 48 * cap') (by simp)).2.2
  rcases hB.2.2.1 with h0 | hl
  · omega
  exact (live_facts hσ hl).2.2.2.1

/-- The buffer does not wrap. -/
theorem buf_nw {σ : RtState} {d : MachineData} (hσ : RtIn rt σ0 m0 (Xv m0 tp cap) σ d) {tp' : BitVec 64}
    {cap' : Nat} {ts' : Array Term} (hB : Buf σ0 m0 tp cap σ d tp' cap' ts') : NoWrap tp' (48 * cap') := by
  rcases hB.2.2.2.1 with ⟨rfl, rfl⟩ | hpos
  · exact h.reg_parts.2.2.2.1.1.1
  rcases hB.2.2.1 with h0 | hl
  · omega
  exact (live_facts hσ hl).1

/-- **A callee's stack**, entered 112 bytes below the entry's RSP with `Sc` bytes, is in the entry's. -/
theorem callee_off (hSc : 112 ≤ SS) {Sc : Nat} (hS : Sc + 112 ≤ SS) {m1 : MachineData}
    (hd : rspOf m1 = rspOf m0 - BitVec.ofNat 64 112) {b : BitVec 64} {n : Nat} (ho : OffStack m0 SS b n) :
    OffStack m1 Sc b n := by
  obtain ⟨hS0, hS1⟩ := h.stack
  obtain ⟨hnw, hap⟩ := ho
  refine ⟨hnw, ?_⟩
  unfold Apart at hap ⊢
  rw [toNat_sub_ofNat hS0] at hap
  rw [hd, toNat_sub_ofNat (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)]
  omega

/-- The buffer is off a callee's stack. -/
theorem buf_off (hSc : 112 ≤ SS) {Sc : Nat} (hS : Sc + 112 ≤ SS) {m1 : MachineData}
    (hd : rspOf m1 = rspOf m0 - BitVec.ofNat 64 112) {σ : RtState} {d : MachineData}
    (hσ : RtIn rt σ0 m0 (Xv m0 tp cap) σ d) {tp' : BitVec 64} {cap' : Nat} {ts' : Array Term}
    (hB : Buf σ0 m0 tp cap σ d tp' cap' ts') : OffStack m1 Sc tp' (48 * cap') := by
  obtain ⟨hS0, hS1⟩ := h.stack
  rcases hB.2.2.2.1 with ⟨rfl, rfl⟩ | hpos
  · exact h.callee_off hSc hS hd h.reg_parts.2.2.2.1.1
  have hnw := h.buf_nw hσ hB
  have hst : NoWrap (rspOf m1 - BitVec.ofNat 64 Sc) (Sc + 8) := by
    unfold NoWrap
    rw [hd, toNat_sub_ofNat (by rw [toNat_sub_ofNat (by omega)]; omega), toNat_sub_ofNat (by omega)]
    omega
  refine ⟨hnw, ProverAsm.Commit.X64.Standard.apart_of_not_inRange hnw hst (by omega) (by omega) fun i hi hin => ?_⟩
  obtain ⟨j, hj, he⟩ := ProverAsm.Commit.X64.InRange.exists hin
  refine h.src_off (he ▸ hB.2.2.2.2.1 j hj) ?_
  have := (callee_stack h.rt hS hd (show scratchRet m1 Sc _ from by
    unfold scratchRet
    exact ProverAsm.Commit.X64.inRange_add _ hi)).1
  exact this

/-- **After a callee**: the runtime and the terms' buffer, from its contract's return; `G` its gift (the `Vec`,
the buffer, the constant). -/
theorem buf_after {σ σ2 : RtState} {d1 d2 : MachineData} (hk1 : Kept m0.dmem d1.dmem)
    (hσ : RtIn rt σ0 m0 (Xv m0 tp cap) σ d1) {tp' : BitVec 64} {cap' : Nat} {ts' : Array Term}
    (hB : Buf σ0 m0 tp cap σ d1 tp' cap' ts') (hno : NotOwned σ [(reg m0 .rcx, 24), (reg m0 .r8, 24)])
    {Sc : Nat} {G : BitVec 64 → Prop} (hpost : RtPost rt Sc σ σ2 G d1 d2)
    (hG : ∀ a, G a → InRange (reg m0 .rcx) 24 a ∨ InRange tp' (48 * cap') a ∨ InRange (reg m0 .r8) 24 a)
    (hlive : ∀ b ∈ σ.live, b ≠ (tp', 48 * cap') → b ∈ σ2.live)
    (hno2 : NotOwned σ2 [(reg m0 .rcx, 24), (reg m0 .r8, 24)])
    {tp2 : BitVec 64} {cap2 : Nat} {ts2 : Array Term} (hT : TermsAt d2.dmem (reg m0 .rcx) tp2 ts2)
    (hU : UsizeAt d2.dmem (reg m0 .rcx) cap2) (hl2 : cap2 = 0 ∨ (tp2, 48 * cap2) ∈ σ2.live)
    (hown : (tp2, cap2) = (tp', cap') ∨ 0 < cap2 ∧ Owned Sc σ σ2 (InRange tp' (48 * cap')) d1 d2 tp2 (48 * cap2)) :
    RtIn rt σ0 m0 (Xv m0 tp cap) σ2 d2 ∧ Buf σ0 m0 tp cap σ2 d2 tp2 cap2 ts2 := by
  have hunm : ∀ a, (d1.dmem.get? a).isNone → Unm m0 a := fun a ha => by
    unfold Unm
    cases e : m0.dmem.get? a with
    | none => rfl
    | some v =>
      have := hk1 a (by rw [e]; rfl)
      rw [Option.isNone_iff_eq_none.mp ha] at this; cases this
  obtain ⟨-, -, hl, hsame, hsrc, hkeep⟩ := hB
  have hsrcX : ∀ a, Src σ0 m0 tp cap a → σ0.own a ∨ Unm m0 a ∨ Xv m0 tp cap a := fun a ha =>
    ha.imp id fun h => h.imp id .inr
  -- a byte the call took
  have htook : ∀ a, (σ.own a ∨ (d1.dmem.get? a).isNone ∨ InRange tp' (48 * cap') a) → Src σ0 m0 tp cap a := by
    rintro a (ha | ha | ha)
    · rcases hσ.2.2.2 a ha with h1 | h1 | h1 | h1
      · exact .inl h1
      · exact .inr (.inl h1)
      · exact absurd ha (hno a ⟨_, List.mem_cons_self, h1⟩)
      · exact .inr (.inr h1)
    · exact .inr (.inl (hunm a ha))
    · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists ha
      exact hsrc i hi
  refine ⟨⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2, fun a ha => ?_⟩, hT, hU, hl2, ?_, ?_, fun b hb hne => ?_⟩
  · rcases hpost.2.2.2.2.1 a ha with h1 | h1 | h1
    · exact hσ.2.2.2 a h1
    · exact .inr (.inl (hunm a h1))
    · rcases hG a h1 with h2 | h2 | h2
      · exact .inr (.inr (.inl h2))
      · exact hsrcX a (htook a (.inr (.inr h2)))
      · exact absurd ha (hno2 a ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, h2⟩)
  · rcases hown with he | ⟨hpos, -⟩
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact hsame
    · exact .inr hpos
  · intro i hi
    rcases hown with he | ⟨hpos, ho | ⟨kk, hkk, hH, -⟩⟩
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      exact hsrc i hi
    · omega
    · exact htook _ (hH.2.2 i (by omega)).1
  · obtain ⟨hb1, hne1⟩ := hkeep b hb hne
    refine ⟨hlive b hb1 hne1, fun he => ?_⟩
    rcases hown with he' | ⟨hpos, ho | ⟨kk, hkk, hH, -⟩⟩
    · simp only [Prod.mk.injEq] at he'
      obtain ⟨rfl, rfl⟩ := he'
      exact hne1 he
    · omega
    · subst he
      have hb0 : 0 < 48 * cap2 := by omega
      have hsrc0 := (hH.2.2 0 (by omega)).1
      rcases hsrc0 with h1 | h1 | h1
      · exact hσ.2.1.1 _ hb1 0 hb0 h1
      · have := (hσ.2.1.2.2 _ hb1).1 0 hb0
        rw [Option.isNone_iff_eq_none.mp h1] at this; cases this
      · rcases hl with h0 | hl'
        · rw [h0] at h1; exact absurd h1 (by unfold InRange; omega)
        · have hap : Apart tp2 (48 * cap2) tp' (48 * cap') :=
            pw_apart hσ.2.1.2.1 hb1 hl' hne1
          exact Apart.not_inRange hap (hσ.2.1.2.2 _ hb1).2.1 (hσ.2.1.2.2 _ hl').2.1 hb0 h1

end Facts

end

end ProverAsm.Bus.X64.BalanceCallees.PushTerms.Push
