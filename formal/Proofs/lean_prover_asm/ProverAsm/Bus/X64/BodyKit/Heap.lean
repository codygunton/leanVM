module

public import ProverAsm.Bus.X64.BodyKit.Walk
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Transcript.X64Tier.Common
import ProverAsm.Heavy

/-!
# The heap calls of the body

- `own_live`, `own_eq`, `own_nodup`: the held blocks. `BodyKept.sub`: some of them, or another order.
- `own_seen`, `got_seen`: a held block and a GOT slot as regions of a template. `got_label`: what the slot holds.
- `callee_step`: a call from the body, for any callee that does not dispatch. `rt_step`: for the runtime's functions; `pure_step`: for a function that does not use the runtime.
- `malloc_step`, `free_step`, `realloc_step`, `memalign_step`: a call of the allocator from the body. The other held blocks, the frame and the written regions keep their bytes. `After` is what all of them give;
  a refused allocation has its cause (`After.answered`).
-/

namespace ProverAsm.Bus.X64.BodyKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut

set_option linter.unusedSectionVars false

@[expose] public section

/-- **After a call `l` from the body** at `st`: the return, the run, the registers that a callee saves, the frame outside the ranges `L`, the bytes of the held blocks `own`, and those of the regions `rw`
but `V`. -/
structure After [LocalArea] [Host] (m0 : MachineData) (rw : List (BitVec 64 × Nat)) (s0 st : MachineState) (l : Label) (L : List (Nat × Nat)) (own : List (BitVec 64 × Nat)) (st' : MachineState)
    (V : BitVec 64 → Prop := fun _ ↦ False) : Prop where
  pc : st'.pc = retOf st.data
  reach : Reaches s0 st'
  regs : ∀ r, calleeSaved r = true → reg st'.data r = reg st.data r
  frame : FrSame m0 L st.data.dmem st'.data.dmem
  blocks : OwnSame own st.data.dmem st'.data.dmem
  written : ∀ q, InRegions rw q → ¬ V q → st'.data.dmem.get? q = st.data.dmem.get? q
  answered : ∀ C : BitVec 64 → Prop, C (reg st'.data .rax) → ∀ st'', Reaches st' st'' → AnsweredVia s0 l (retOf st.data) C (fun _ _ ↦ True) st''

end

public section

section
variable [LocalArea] [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 m : MachineData} {lines' : Nat → BitVec 64 × Nat} {own own' : List (BitVec 64 × Nat)} {f : Nat} {q : BitVec 64}

theorem own_live (h : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines' own m) {b : BitVec 64 × Nat} (hb : b ∈ own) :
    Mapped m.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧ b.1 ≠ 0 ∧ b.2 < 2 ^ 56 ∧ 0 < b.2 ∧ b.1.toNat + b.2 < 2 ^ 64 :=
  have h := h.la.2.2 b (h.own.live b hb)
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, Nat.lt_of_le_of_lt h.2.2.2.2.2 (by norm_num)⟩

/-- The held blocks are each once in the list. -/
theorem own_nodup (h : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines' own m) : own.Nodup :=
  List.Pairwise.imp_of_mem (fun {b b'} hb _ hap e ↦ by
    subst e
    have := (own_live h hb).2.2.2.2.1
    unfold Apart at hap
    omega) h.own.apart

/-- Two held blocks with a common byte are one. -/
theorem own_eq (h : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines' own m) {b b' : BitVec 64 × Nat} (hb : b ∈ own) (hb' : b' ∈ own) (hq : InRange b.1 b.2 q) (hq' : InRange b'.1 b'.2 q) :
    b = b' := live_eq h.la (h.own.live b hb) (h.own.live b' hb') hq hq'

/-- Two held blocks at different places of the list are apart. -/
theorem own_apart (h : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines' own m) {b b' : BitVec 64 × Nat} (hb : b ∈ own) (hb' : b' ∈ own) (hne : b ≠ b') : Apart b.1 b.2 b'.1 b'.2 :=
  Fragment.apart_of_disjoint (own_live h hb).2.2.2.2.1 (own_live h hb').2.2.2.2.1 (own_live h hb).2.1 (own_live h hb').2.1 fun _ hq hq' ↦ hne (own_eq h hb hb' hq hq')

/-- **Some of the held blocks**, in any order, each once. -/
theorem _root_.ProverAsm.Contract.Prove.Cut.BodyKept.sub (h : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines' own m) (hs : ∀ b ∈ own', b ∈ own) (hn : own'.Nodup) :
    KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines' own' m :=
  ⟨h.rsp, h.df, h.saved, h.ret, h.run, h.inTask, h.hole, h.mem, h.kept, fun b hb ↦ h.old b (hs b hb), fun b hb ↦ h.offLines b (hs b hb),
    ⟨fun b hb ↦ h.own.live b (hs b hb), hn.imp_of_mem fun hb hb' hne ↦ own_apart h (hs _ hb) (hs _ hb') hne, fun b hb ↦ h.own.stack b (hs b hb)⟩⟩

theorem _root_.ProverAsm.Contract.Prove.Cut.BodyKept.perm (h : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines' own m) (hp : own'.Perm own) :
    KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines' own' m := h.sub (fun _ hb ↦ hp.mem_iff.mp hb) (hp.nodup_iff.mpr (own_nodup h))

variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

/-- **The `k` bytes at `o` of a held block**, as a region of a template. -/
theorem own_seen (h : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines' own m) {b : BitVec 64 × Nat} (hb : b ∈ own) : Seen S m0 m.dmem b := by
  obtain ⟨hm, hw, -, -, h0, -⟩ := own_live h hb
  exact ⟨h0, hw, hm, fun q hq ↦ h.own_stk H hb hq⟩

/-- **A region that the body writes**, as a region of a template. -/
theorem rw_seen (h : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines' own m) {r : BitVec 64 × Nat} (hr : r ∈ rw) (h0 : 0 < r.2) : Seen S m0 m.dmem r :=
  have hq : ∀ q, InRange r.1 r.2 q → InRegions rw q := fun _ hq ↦ ⟨r, hr, hq⟩
  ⟨h0, (H.regs r (List.mem_append_left _ hr)).1.1, fun _ hi ↦ h.mine_map H (.inr (.inl (hq _ (inRange_lt' hi)))), fun q hi hs ↦ H.stk_blocks hs (inl_reg (hq q hi))⟩

/-- A region that the body writes is apart from a held block. -/
theorem rw_own (h : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines' own m) {r : BitVec 64 × Nat} (hr : r ∈ rw) (h0 : 0 < r.2) {b : BitVec 64 × Nat} (hb : b ∈ own) : Apart r.1 r.2 b.1 b.2 :=
  Fragment.apart_of_disjoint h0 (own_live h hb).2.2.2.2.1 (H.regs r (List.mem_append_left _ hr)).1.1 (own_live h hb).2.1 fun _ hq hq' ↦ h.own_rw H hb hq' ⟨r, hr, hq⟩

/-- **A GOT slot**, as a region of a template. -/
theorem got_seen (h : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines' own m) {l : Label} (hl : l ∈ runtimeSyms) : Seen S m0 m.dmem (gotAddr l, 8) := by
  obtain ⟨hw, hn, -⟩ := h.run.1.2.2.1 l hl
  refine ⟨Nat.zero_lt_succ _, hn, hw.1, fun q hq hs ↦ ?_⟩
  have := H.rt.2.2.2.2.2 l hl _ hq
  rw [eq_add_off] at this
  exact this hs

/-- A GOT slot is apart from a region that the body writes. -/
theorem got_rw (h : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines' own m) {l : Label} (hl : l ∈ runtimeSyms) {r : BitVec 64 × Nat} (hr : r ∈ rw) (h0 : 0 < r.2) : Apart (gotAddr l) 8 r.1 r.2 :=
  Fragment.apart_of_disjoint (by decide) h0 (got_seen H h hl).noWrap (H.regs r (List.mem_append_left _ hr)).1.1 fun q hq hq' ↦ (H.regs r (List.mem_append_left _ hr)).2.2 l hl _ hq (by rw [eq_add_off]; exact hq')

omit H in
theorem got_own (h : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines' own m) {l : Label} (hl : l ∈ runtimeSyms) {b : BitVec 64 × Nat} (hb : b ∈ own) : Apart (gotAddr l) 8 b.1 b.2 :=
  Fragment.apart_of_disjoint (by decide) (own_live h hb).2.2.2.2.1 (h.run.1.2.2.1 l hl).2.1 (own_live h hb).2.1 fun q hq hq' ↦ by
    have := h.run.1.2.2.2.1 b (h.own.live b hb) l hl _ hq
    rw [eq_add_off] at this
    exact this hq'

omit H in
/-- **A GOT slot holds its function's address.** -/
theorem got_label (h : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines' own m) {l : Label} (hl : l ∈ runtimeSyms) : ByteWord m.dmem (gotAddr l) 8 (Kraken.Labels.label! l).toBitVec :=
  .of (h.run.1.2.2.1 l hl).1 rfl

end

section
variable [LocalArea] [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {n : Nat} {s0 st : MachineState} {R : MachineState → Prop} {G Gr : BitVec 64 → Prop} {L : List (Nat × Nat)}
  {old new own' kp : List (BitVec 64 × Nat)} {l : Label}
  (H : Home rt S σ T pool wp tb cell sc blocks rw W m0)
include H

/-- **A call from the body** of a function that returns or ends in `E`: the callee takes the runtime from `σ'` to `σ''`, takes back the held blocks `old` and hands out `new`. It writes `G`: bytes of `old`, the ranges
`L` of the frame, the bytes `V` of the regions `rw`, and held blocks that are not in `kp`. -/
theorem callee_step {Q : MachineData → Prop} {E : MachineState → Prop} (hSr : Sr + LocalArea.bytes + 112 ≤ S)
    (h : KeptAt rt S σ T pool wp tb cell sc (depth m0 + 8) blocks W m0 σ' lines' own st.data) (hpc : st.pc = Kraken.label! l)
    (hrun : RtPre rt Sr σ' st.data → CallRule st.data → Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = retOf st.data ∧ rspOf st'.data = rspOf st.data + 8#64 ∧ Q st'.data) ∨ E st') st) (hr : Reaches s0 st)
    (stop : ∀ st', Reaches st st' → E st' → Eventually (step1 Host.exe) R st')
    (hQ : ∀ m', Q m' → ∃ (σ'' : RtState) (G Gr V : BitVec 64 → Prop) (old new own' kp : List (BitVec 64 × Nat)) (L : List (Nat × Nat)), RtPostRel rt Sr σ' σ'' G Gr st.data m' ∧ HoleKept st.data m' ∧ m'.df = false ∧
      (∀ b, b ∈ σ''.live ↔ (b ∈ σ'.live ∧ b ∉ old) ∨ b ∈ new) ∧ (∀ b ∈ old, b ∈ own) ∧ (∀ b ∈ kp, b ∈ own ∧ b ∉ old) ∧
      (∀ q, G q → InRegions old q ∨ (∃ o < LocalArea.bytes, q = gf m0 o ∧ ∃ r ∈ L, r.1 ≤ o ∧ o < r.2) ∨ (InRegions rw q ∧ V q) ∨ ∃ b ∈ own, b ∉ kp ∧ InRange b.1 b.2 q) ∧
      (∀ q, G q → σ''.own q → InRegions old q) ∧ (∀ q, Gr q → InRegions old q) ∧ (∀ b ∈ new, ∀ q, InRange b.1 b.2 q → σ'.own q ∨ (st.data.dmem.get? q).isNone ∨ InRegions old q) ∧
      (∀ b ∈ own', b ∈ own ∧ b ∉ old ∨ b ∈ new) ∧ own'.Nodup ∧
      ∀ st' : MachineState, st'.data = m' → KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ'' lines' own' m' → After m0 rw s0 st l L kp st' V →
        (∀ b ∈ own, ∀ q, InRange b.1 b.2 q → ¬ G q → m'.dmem.get? q = st.data.dmem.get? q) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have h1 := H.rsp
  have h2 := H.room
  have h3 := H.depth
  refine (eventually_reaches (hrun (h.rtPre H (by omega) (by omega)) (h.rule H (by omega) (by omega)))).bind fun st' ⟨hst, hre⟩ ↦ ?_
  rcases hst with ⟨hpc', hsp, hq⟩ | hst
  swap
  · exact stop st' hre hst
  obtain ⟨σ'', G, Gr, V, old, new, own', kp, L, hp, hh, hdf, hlive, hold, hkp, hG, hGo, hGr, hnew, how, hn, cont⟩ := hQ st'.data hq
  have hsp' : rspOf st'.data = rspOf m0 - BitVec.ofNat 64 (depth m0) := by
    rw [hsp, h.rsp, BitVec.ofNat_add, ← BitVec.sub_sub]
    exact BitVec.sub_add_cancel _ _
  have frm : ∀ o < LocalArea.bytes, Mine S rw own m0 (gf m0 o) := fun o ho ↦ by
    have h4 := H.gf_nat (o := o) (by omega)
    exact .inl ⟨H.stk.mpr (by omega), fun hx ↦ by have := (H.pushes (by omega)).mp hx; omega⟩
  have hk := h.rtCall H (by omega) (by omega) hp hsp' hdf hh (old := old) (new := new) (own' := own') hlive (fun b hb ↦ .inl (hold b hb))
    (fun q hq ↦ by
      rcases hG q hq with ⟨b, hb, hin⟩ | ⟨o, ho, e, -⟩ | ⟨hx, -⟩ | ⟨b, hb, -, hin⟩
      · exact .inr (.inr ⟨b, hold b hb, hin⟩)
      · exact e ▸ frm o ho
      · exact .inr (.inl hx)
      · exact .inr (.inr ⟨b, hb, hin⟩)) hGo hGr (fun b hb ↦ .inr (hnew b hb)) how hn
  have offRt : ∀ q, InRegions rw q → ¬ RtMem σ' T lines' st.data.dmem q := fun q hq hx ↦ (h.back hx).elim (H.rw_rt hq).2 (H.rw_blocks hq)
  refine cont st' rfl hk ⟨hpc', hr.trans hre, hp.1.1, frSame_rt H h hSr hp fun o ho hg ↦ ?_, ownSame_rt H h (by omega) (by omega) hp (fun b hb ↦ (hkp b hb).1) fun b hb q hq hg ↦ ?_,
    fun q hq hv ↦ hp.2.2.2.1 q fun hx ↦ ?_, fun C hC st'' hr' ↦ ?_⟩ fun b hb q hq hg ↦ h.own_keep_rt H (by omega) (by omega) hp hb hq hg
  · rcases hG _ hg with ⟨b, hb, hin⟩ | ⟨o', ho', e, hL⟩ | ⟨hx, -⟩ | ⟨b, hb, -, hin⟩
    · exact absurd (H.slot_stk (by omega)) (h.own_stk H (hold b hb) hin)
    · have e1 := H.gf_nat (o := o) (by omega)
      have e2 := H.gf_nat (o := o') (by omega)
      rw [e] at e1
      obtain rfl : o = o' := by omega
      exact hL
    · exact absurd (inl_reg hx) (H.stk_blocks (H.slot_stk (by omega)))
    · exact absurd (H.slot_stk (by omega)) (h.own_stk H hb hin)
  · obtain ⟨h4, h5⟩ := hkp b hb
    rcases hG q hg with ⟨b', hb', hin⟩ | ⟨o, ho', e, _⟩ | ⟨hx, -⟩ | ⟨b', hb', hn', hin⟩
    · exact h5 (own_eq h h4 (hold b' hb') hq hin ▸ hb')
    · exact h.own_stk H h4 hq (e ▸ H.slot_stk (by omega))
    · exact h.own_rw H h4 hq hx
    · exact hn' (own_eq h h4 hb' hq hin ▸ hb)
  · rcases hx with hx | hx | hx | hx
    · exact offRt q hq (.inl hx)
    · exact H.stk_blocks (H.stkR.mpr (by have := (h.callee_stk H (by omega)).mp hx; omega)) (inl_reg hq)
    · rcases hG q hx with ⟨b, hb, hin⟩ | ⟨o, ho, e, _⟩ | ⟨-, hx⟩ | ⟨b, hb, -, hin⟩
      · exact h.own_rw H (hold b hb) hin hq
      · exact H.stk_blocks (e ▸ H.slot_stk (o := o) (by omega)) (inl_reg hq)
      · exact hv hx
      · exact h.own_rw H hb hin hq
    · exact offRt q hq (.inr (.inl hx))
  · exact ⟨st, st', ⟨hr, hpc, rfl⟩, hre, hpc', hsp, hC, trivial, hr'⟩

/-- **A call of a function of the runtime from the body**: it takes back the held blocks `old` and hands out `new`. It gets to write `G`: bytes of `old`, and the ranges `L` of the frame. -/
theorem rt_step {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (hspec : Spec (Kraken.label! l) P Q) (hSr : Sr + LocalArea.bytes + 112 ≤ S)
    (h : KeptAt rt S σ T pool wp tb cell sc (depth m0 + 8) blocks W m0 σ' lines' own st.data) (hpc : st.pc = Kraken.label! l) (hP : RtPre rt Sr σ' st.data → CallRule st.data → P st.data)
    (hr : Reaches s0 st)
    (hQ : ∀ m', Q st.data m' → ∃ (σ'' : RtState) (G Gr : BitVec 64 → Prop) (old new own' : List (BitVec 64 × Nat)) (L : List (Nat × Nat)), RtPostRel rt Sr σ' σ'' G Gr st.data m' ∧ HoleKept st.data m' ∧ m'.df = false ∧
      (∀ b, b ∈ σ''.live ↔ (b ∈ σ'.live ∧ b ∉ old) ∨ b ∈ new) ∧ (∀ b ∈ old, b ∈ own) ∧ (∀ q, G q → InRegions old q ∨ ∃ o < LocalArea.bytes, q = gf m0 o ∧ ∃ r ∈ L, r.1 ≤ o ∧ o < r.2) ∧
      (∀ q, G q → σ''.own q → InRegions old q) ∧ (∀ q, Gr q → InRegions old q) ∧ (∀ b ∈ new, ∀ q, InRange b.1 b.2 q → σ'.own q ∨ (st.data.dmem.get? q).isNone ∨ InRegions old q) ∧
      (∀ b ∈ own', b ∈ own ∧ b ∉ old ∨ b ∈ new) ∧ own'.Nodup ∧
      ∀ st' : MachineState, st'.data = m' → KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ'' lines' own' m' → After m0 rw s0 st l L (own.filter (· ∉ old)) st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  refine callee_step H (E := fun _ ↦ False) (Q := Q st.data) hSr h hpc (fun h1 h2 ↦ ?_) hr (fun _ _ hx ↦ hx.elim) fun m' hq ↦ ?_
  · have := hspec st.data (hP h1 h2)
    rw [← hpc] at this
    exact this.mono fun _ h ↦ .inl h
  · obtain ⟨σ'', G, Gr, old, new, own', L, hp, hh, hdf, hlive, hold, hG, hGo, hGr, hnew, how, hn, cont⟩ := hQ m' hq
    exact ⟨σ'', G, Gr, fun _ ↦ False, old, new, own', own.filter (· ∉ old), L, hp, hh, hdf, hlive, hold, fun b hb ↦ by simpa using hb, fun q hq ↦ (hG q hq).imp_right .inl, hGo, hGr, hnew, how, hn,
      fun st' e hk ha _ ↦ cont st' e hk ha⟩

/-- **A call of a function that does not use the runtime**: it writes `X`, bytes of the ranges `L` of the frame, the bytes `V` of the regions `rw`, and held blocks that are not in `kp`. -/
theorem pure_step {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (hspec : Spec (Kraken.label! l) P Q) (hSr : Sr + LocalArea.bytes + 112 ≤ S)
    (h : KeptAt rt S σ T pool wp tb cell sc (depth m0 + 8) blocks W m0 σ' lines' own st.data) (hpc : st.pc = Kraken.label! l) (hP : RtPre rt Sr σ' st.data → CallRule st.data → P st.data)
    (hr : Reaches s0 st) {X V : BitVec 64 → Prop} {kp : List (BitVec 64 × Nat)} (hkp : ∀ b ∈ kp, b ∈ own)
    (hQ : ∀ m', Q st.data m' → Saved st.data m' ∧ SameOutside st.data.dmem m'.dmem (fun q ↦ scratch st.data Sr q ∨ X q) ∧ m'.df = false)
    (hX : ∀ q, X q → (∃ o < LocalArea.bytes, q = gf m0 o ∧ ∃ r ∈ L, r.1 ≤ o ∧ o < r.2) ∨ (InRegions rw q ∧ V q) ∨ ∃ b ∈ own, b ∉ kp ∧ InRange b.1 b.2 q)
    (cont : ∀ st' : MachineState, Q st.data st'.data → KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ' lines' own st'.data → After m0 rw s0 st l L kp st' V →
      (∀ b ∈ own, ∀ q, InRange b.1 b.2 q → ¬ X q → st'.data.dmem.get? q = st.data.dmem.get? q) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have h1 := H.rsp
  have h2 := H.room
  have h3 := H.depth
  refine callee_step H (E := fun _ ↦ False) (Q := Q st.data) hSr h hpc (fun h1 h2 ↦ ?_) hr (fun _ _ hx ↦ hx.elim) fun m' hq ↦ ?_
  · have := hspec st.data (hP h1 h2)
    rw [← hpc] at this
    exact this.mono fun _ h ↦ .inl h
  · obtain ⟨hsv, hs, hdf⟩ := hQ m' hq
    have hM : ∀ q, scratch st.data Sr q ∨ X q → Mine S rw own m0 q := fun q hq ↦ by
      rcases hq with hq | hq
      · exact h.callee_mine H (by omega) (by omega) hq
      rcases hX q hq with ⟨o, ho, rfl, -⟩ | ⟨hq, -⟩ | ⟨b, hb, -, hq⟩
      · have h4 := H.gf_nat (o := o) (by omega)
        exact .inl ⟨H.stk.mpr (by omega), fun hx ↦ by have := (H.pushes (by omega)).mp hx; omega⟩
      · exact .inr (.inl hq)
      · exact .inr (.inr ⟨b, hb, hq⟩)
    have hm := fun q hq ↦ h.mine H (by omega) (hM q hq)
    have hrt : ProverAsm.Runtime.RtAt rt σ' m'.dmem := ProverX64V3Clmul.Runtime.RtAt.of_same h.run.1 hsv.2 hs (fun q hq hx ↦ (hm q hq).2.1 (.inl hx)) fun l hl i hi hq ↦ (hm _ hq).2.2.1 l hl i hi rfl
    refine ⟨σ', X, fun _ ↦ False, V, [], [], own, kp, L, ⟨⟨hsv.1, fun q _ hx ↦ hsv.2 q hx⟩, hrt.1, hrt.2.1, fun q hq ↦ hs q fun hx ↦ hq ?_, fun q hq ↦ .inl hq, hrt.2.2, rfl, rfl⟩,
      HoleKept.of_sameOutside hs fun q hq ↦ h.mine_map H (hM q hq), hdf, fun b ↦ by simp, fun _ hb ↦ absurd hb List.not_mem_nil, fun b hb ↦ ⟨hkp b hb, List.not_mem_nil⟩, fun q hq ↦ .inr (hX q hq),
      fun q hq hx ↦ absurd (.inl hx) (hm q (.inr hq)).2.1, fun _ hx ↦ hx.elim, fun _ hb ↦ absurd hb List.not_mem_nil, fun b hb ↦ .inl ⟨hb, List.not_mem_nil⟩, own_nodup h, fun st' e hk ha hb ↦ ?_⟩
    · exact hx.elim (fun hx ↦ .inr (.inl hx)) fun hx ↦ .inr (.inr (.inl hx))
    · subst e
      exact cont st' hq hk ha hb

omit [Host] H in
theorem cons_nodup {b : BitVec 64 × Nat} {σ'' : RtState} {d : DataMem} {l : List (BitVec 64 × Nat)}
    (hla : LiveApart σ'' d) (hlv : σ''.live = b :: l) (hs : ∀ c ∈ kp, c ∈ l) (hn : kp.Nodup) : (b :: kp).Nodup := by
  refine List.nodup_cons.mpr ⟨fun hb ↦ ?_, hn⟩
  have h1 := hla.2.1
  unfold LiveDisjoint at h1
  rw [hlv] at h1
  have h2 := (List.pairwise_cons.mp h1).1 b (hs b hb)
  have h3 := (hla.2.2 b (by rw [hlv]; exact List.mem_cons_self)).2.2.2.2.1
  unfold Apart at h2
  omega

/-- **`malloc(n)`**: RAX is null and nothing changed, or a new held block. -/
theorem malloc_step (hmal : MallocSpec rt Sr) (hSr : Sr + LocalArea.bytes + 112 ≤ S) (h : KeptAt rt S σ T pool wp tb cell sc (depth m0 + 8) blocks W m0 σ' lines' own st.data) (hpc : st.pc = Kraken.label! "malloc")
    (hdi : (reg st.data .rdi).toNat = n) (h0 : 0 < n) (hr : Reaches s0 st)
    (cont : ∀ st' σ'' own', (reg st'.data .rax = 0 ∧ own' = own ∧ Host.refuses ∨ reg st'.data .rax ≠ 0 ∧ MallocAligned n (reg st'.data .rax) ∧ own' = (reg st'.data .rax, n) :: own) →
      KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ'' lines' own' st'.data → After m0 rw s0 st "malloc" [] own st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  refine rt_step H (hmal σ') hSr h hpc (fun h1 h2 ↦ ⟨h1, by omega, h2⟩) hr fun m' ⟨⟨σ'', hp, hc, hh⟩, hdf⟩ ↦ ?_
  rw [hdi] at hc
  have hf : own.filter (· ∉ ([] : List (BitVec 64 × Nat))) = own := List.filter_eq_self.mpr fun _ _ ↦ by simp
  rcases hc with ⟨hx, hlv, why⟩ | ⟨hx, hha, hal, hlv⟩
  · refine ⟨σ'', fun _ ↦ False, fun _ ↦ False, [], [], own, [], hp, hh, hdf, fun b ↦ by rw [hlv]; simp, fun _ hb ↦ absurd hb List.not_mem_nil, fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim,
      fun _ hb ↦ absurd hb List.not_mem_nil, fun b hb ↦ .inl ⟨hb, List.not_mem_nil⟩, own_nodup h, fun st' e hk ha ↦ ?_⟩
    subst e
    exact cont st' σ'' own (.inl ⟨hx, rfl, why⟩) hk (hf ▸ ha)
  · refine ⟨σ'', fun _ ↦ False, fun _ ↦ False, [], [(reg m' .rax, n)], (reg m' .rax, n) :: own, [], hp, hh, hdf, fun b ↦ by rw [hlv]; simp [or_comm], fun _ hb ↦ absurd hb List.not_mem_nil, fun _ hx ↦ hx.elim,
      fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim, fun b hb q hq ↦ ?_, fun b hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ .inr (List.mem_singleton.mpr e)) fun hb ↦ .inl ⟨hb, List.not_mem_nil⟩,
      cons_nodup hp.2.2.1 hlv (fun c hc ↦ h.own.live c hc) (own_nodup h), fun st' e hk ha ↦ ?_⟩
    · obtain rfl := List.mem_singleton.mp hb
      have := (hha.2.2 _ hq).1
      rw [eq_add_off] at this
      exact this.imp_right fun hx ↦ .inl (hx.resolve_right id)
    · subst e
      exact cont st' σ'' _ (.inr ⟨hx, hal, rfl⟩) hk (hf ▸ ha)

/-- **`free`** of the held block `b`. -/
theorem free_step (hfree : FreeSpec rt Sr) (hSr : Sr + LocalArea.bytes + 112 ≤ S) (h : KeptAt rt S σ T pool wp tb cell sc (depth m0 + 8) blocks W m0 σ' lines' own st.data) {b : BitVec 64 × Nat} (hb : b ∈ own)
    (hpc : st.pc = Kraken.label! "free") (hdi : reg st.data .rdi = b.1) (hr : Reaches s0 st)
    (cont : ∀ st' σ'', KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ'' lines' (own.filter (· ∉ [b])) st'.data → After m0 rw s0 st "free" [] (own.filter (· ∉ [b])) st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have h1 := H.rsp
  have h2 := H.room
  have h3 := H.depth
  obtain ⟨hm, hw, hne, -, hpos, -⟩ := own_live h hb
  have hl := h.own.live b hb
  have hoff : ∀ i < b.2, ¬ scratchRet st.data Sr (b.1 + BitVec.ofNat 64 i) := fun i hi hx ↦ h.own_stk H hb (inRange_lt' hi) (stk_ret H (h.callee_ret H (by omega) (by omega) hx))
  have inb : ∀ q, InRange b.1 b.2 q → InRegions [b] q := fun q hq ↦ ⟨b, List.mem_cons_self, hq⟩
  refine rt_step H (hfree σ' b.2) hSr h hpc (fun h1 h2 ↦ ⟨⟨h1, .inr (by rw [hdi]; exact ⟨hl, hm, hw, hoff⟩)⟩, h2⟩) hr fun m' ⟨⟨σ'', hc, hh⟩, hdf⟩ ↦ ?_
  rw [hdi] at hc
  obtain ⟨-, hp, hlv⟩ := hc.resolve_left fun hx ↦ hne hx.1
  refine ⟨σ'', _, _, [b], [], own.filter (· ∉ [b]), [], hp, hh, hdf, fun b' ↦ ?_, fun b' hb' ↦ List.mem_singleton.mp hb' ▸ hb, fun q hq ↦ .inl (inb q hq), fun q hq _ ↦ inb q hq, inb,
    fun _ hb ↦ absurd hb List.not_mem_nil, fun b' hb' ↦ .inl (by simpa using hb'), (own_nodup h).filter _, fun st' e hk ha ↦ ?_⟩
  · rw [hlv, ProverAsm.Transcript.X64Tier.mem_erase_iff_of_apart h.la.2.1 hpos]
    simp
  · subst e
    exact cont st' σ'' hk ha

/-- **`realloc`** of the held block `b` to `n` bytes: RAX is null and nothing changed, or a held block in the place of `b`, with its first bytes. -/
theorem realloc_step (hre : ReallocSpec rt Sr) (hSr : Sr + LocalArea.bytes + 112 ≤ S) (h : KeptAt rt S σ T pool wp tb cell sc (depth m0 + 8) blocks W m0 σ' lines' own st.data) {b : BitVec 64 × Nat} (hb : b ∈ own)
    (hpc : st.pc = Kraken.label! "realloc") (hdi : reg st.data .rdi = b.1) (hsi : (reg st.data .rsi).toNat = n) (h0 : 0 < n) (hr : Reaches s0 st)
    (null : ∀ st' σ'', reg st'.data .rax = 0 → Host.refuses → KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ'' lines' own st'.data → After m0 rw s0 st "realloc" [] own st' → Eventually (step1 Host.exe) R st')
    (cont : ∀ st' σ'', reg st'.data .rax ≠ 0 → MallocAligned n (reg st'.data .rax) → BytesAt st'.data.dmem (reg st'.data .rax) (bytesOf st.data.dmem b.1 (min b.2 n)) →
      KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ'' lines' ((reg st'.data .rax, n) :: own.filter (· ∉ [b])) st'.data → After m0 rw s0 st "realloc" [] (own.filter (· ∉ [b])) st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have h1 := H.rsp
  have h2 := H.room
  have h3 := H.depth
  obtain ⟨hm, hw, hne, -, hpos, -⟩ := own_live h hb
  have hl := h.own.live b hb
  have hoff : ∀ i < b.2, ¬ scratchRet st.data Sr (b.1 + BitVec.ofNat 64 i) := fun i hi hx ↦ h.own_stk H hb (inRange_lt' hi) (stk_ret H (h.callee_ret H (by omega) (by omega) hx))
  have inb : ∀ q, InRange b.1 b.2 q → InRegions [b] q := fun q hq ↦ ⟨b, List.mem_cons_self, hq⟩
  have hf : own.filter (· ∉ ([] : List (BitVec 64 × Nat))) = own := List.filter_eq_self.mpr fun _ _ ↦ by simp
  refine rt_step H (hre σ' b.2) hSr h hpc (fun h1 h2 ↦ ⟨h1, by rw [hdi]; exact hl, by rw [hdi]; exact hm, by rw [hdi]; exact hw, by rw [hdi]; exact hoff, by omega, h2⟩) hr fun m' ⟨⟨σ'', hc, hh⟩, hdf⟩ ↦ ?_
  rw [hdi, hsi] at hc
  rcases hc with ⟨hx, hp, hlv, why⟩ | ⟨hx, hp, hha, hal, hby, hlv⟩
  · refine ⟨σ'', fun _ ↦ False, fun _ ↦ False, [], [], own, [], hp, hh, hdf, fun b ↦ by rw [hlv]; simp, fun _ hb ↦ absurd hb List.not_mem_nil, fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim,
      fun _ hb ↦ absurd hb List.not_mem_nil, fun b hb ↦ .inl ⟨hb, List.not_mem_nil⟩, own_nodup h, fun st' e hk ha ↦ ?_⟩
    subst e
    exact null st' σ'' hx why hk (hf ▸ ha)
  · have he : ∀ c, c ∈ σ'.live.erase b ↔ c ∈ σ'.live ∧ c ≠ b := fun c ↦ ProverAsm.Transcript.X64Tier.mem_erase_iff_of_apart h.la.2.1 hpos
    refine ⟨σ'', _, _, [b], [(reg m' .rax, n)], (reg m' .rax, n) :: own.filter (· ∉ [b]), [], hp, hh, hdf, fun c ↦ ?_, fun b' hb' ↦ List.mem_singleton.mp hb' ▸ hb, fun q hq ↦ .inl (inb q hq),
      fun q hq _ ↦ inb q hq, inb, fun c hc q hq ↦ ?_, fun c hc ↦ (List.mem_cons.mp hc).elim (fun e ↦ .inr (List.mem_singleton.mpr e)) fun hc ↦ .inl (by simpa using hc),
      cons_nodup hp.2.2.1 hlv (fun c hc ↦ ?_) ((own_nodup h).filter _), fun st' e hk ha ↦ ?_⟩
    · rw [hlv, List.mem_cons, he]
      simp [or_comm]
    · obtain rfl := List.mem_singleton.mp hc
      have := (hha.2.2 _ hq).1
      rw [eq_add_off] at this
      exact this.imp_right fun hx ↦ hx.imp_right (inb q)
    · obtain ⟨h4, h5⟩ := List.mem_filter.mp hc
      exact (he c).mpr ⟨h.own.live c h4, by simpa using h5⟩
    · subst e
      exact cont st' σ'' hx hal hby hk ha

/-- **`posix_memalign(out, 2 ^ k, n)`**, its result's word at `o` of the frame. -/
theorem memalign_step (hpm : PosixMemalignSpec rt Sr) (hSr : Sr + LocalArea.bytes + 112 ≤ S) (h : KeptAt rt S σ T pool wp tb cell sc (depth m0 + 8) blocks W m0 σ' lines' own st.data)
    (hpc : st.pc = Kraken.label! "posix_memalign") {o k : Nat} (hdi : reg st.data .rdi = gf m0 o) (ho : o + 8 ≤ LocalArea.bytes) (hsi : (reg st.data .rsi).toNat = 2 ^ k) (hk : 3 ≤ k)
    (hdx : (reg st.data .rdx).toNat = n) (h0 : 0 < n) (hr : Reaches s0 st)
    (null : ∀ st' σ'', (reg st'.data .rax).setWidth 32 ≠ 0 → Host.refuses → KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ'' lines' own st'.data → After m0 rw s0 st "posix_memalign" [] own st' →
      Eventually (step1 Host.exe) R st')
    (cont : ∀ st' σ'' (q : BitVec 64), (reg st'.data .rax).setWidth 32 = 0 → q.toNat % 2 ^ k = 0 → WordAt st'.data.dmem (gf m0 o) 8 q.toNat →
      KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ'' lines' ((q, n) :: own) st'.data → After m0 rw s0 st "posix_memalign" [(o, o + 8)] own st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have h1 := H.rsp
  have h2 := H.room
  have h3 := H.depth
  have h4 := H.gf_nat (o := o) (by omega)
  have hf : own.filter (· ∉ ([] : List (BitVec 64 × Nat))) = own := List.filter_eq_self.mpr fun _ _ ↦ by simp
  have hs : ∀ i < 8, scratchRet m0 S (gf m0 o + BitVec.ofNat 64 i) := fun i hi ↦ by rw [← gf_add]; exact H.slot_stk (by omega)
  refine rt_step H (hpm σ') hSr h hpc (fun h5 h6 ↦ ⟨⟨h5, ⟨k, hk, hsi⟩, ?_, ?_, ?_, ?_, by omega⟩, h6⟩) hr fun m' ⟨⟨σ'', hc, hh⟩, hdf⟩ ↦ ?_
  · rw [hdi]; exact fun i hi ↦ h.stk_map H (hs i hi)
  · rw [hdi]; unfold NoWrap; omega
  · rw [hdi]
    refine fun i hi ↦ ⟨fun hx ↦ h.stk_rt H (hs i hi) (.inl hx), fun hx ↦ ?_⟩
    have hx : scratch st.data Sr (gf m0 (o + i)) ∨ (rspOf st.data).toNat ≤ (gf m0 (o + i)).toNat ∧ (gf m0 (o + i)).toNat < (rspOf st.data).toNat + 8 := by
      rw [gf_add]
      have e : (rspOf st.data - BitVec.ofNat 64 Sr).toNat = (rspOf st.data).toNat - Sr := by
        have : (rspOf st.data).toNat = (rspOf m0).toNat - (depth m0 + 8) := by rw [h.rsp, H.sub (by omega)]
        rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hl := (rspOf m0).isLt
      have : (rspOf st.data).toNat = (rspOf m0).toNat - (depth m0 + 8) := by rw [h.rsp, H.sub (by omega)]
      unfold scratchRet at hx
      unfold scratch
      rw [inRange_iff (by rw [e]; omega), e] at hx ⊢
      omega
    rcases hx with hx | ⟨h5, h6⟩
    · exact slot_scratch H h hSr (by omega) hx
    · have h7 := H.gf_nat (o := o + i) (by omega)
      have : (rspOf st.data).toNat = (rspOf m0).toNat - (depth m0 + 8) := by rw [h.rsp, H.sub (by omega)]
      omega
  · rw [hdi]
    intro l hl i hi hx
    have hq := inRange_lt' (a := gotAddr l) hi
    obtain ⟨j, hj, e⟩ : ∃ j < 8, gotAddr l + BitVec.ofNat 64 i = gf m0 o + BitVec.ofNat 64 j := ⟨_, hx, (eq_add_off).symm⟩
    exact H.rt.2.2.2.2.2 l hl i hi (e ▸ hs j hj)
  · rw [hdi, hdx, hsi] at hc
    rcases hc with ⟨hx, q, hp, hng, hwd, hha, hal, hlv⟩ | ⟨hx, hp, hlv, why⟩
    · refine ⟨σ'', _, fun _ ↦ False, [], [(q, n)], (q, n) :: own, [(o, o + 8)], hp, hh, hdf, fun b ↦ by rw [hlv]; simp [or_comm], fun _ hb ↦ absurd hb List.not_mem_nil, fun q hq ↦ .inr ?_, fun q hq ho' ↦ ?_,
        fun _ hx ↦ hx.elim, fun b hb q hq ↦ ?_, fun b hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ .inr (List.mem_singleton.mpr e)) fun hb ↦ .inl ⟨hb, List.not_mem_nil⟩,
        cons_nodup hp.2.2.1 hlv (fun c hc ↦ h.own.live c hc) (own_nodup h), fun st' e hk ha ↦ ?_⟩
      · have hi : (q - gf m0 o).toNat < 8 := hq
        exact ⟨o + (q - gf m0 o).toNat, by omega, by rw [gf_add]; exact eq_add_off.symm, _, List.mem_singleton.mpr rfl, by simp only; omega, by simp only; omega⟩
      · exfalso
        have hi : (q - gf m0 o).toNat < 8 := hq
        have hsq : scratchRet m0 S q := by have := hs _ hi; rwa [eq_add_off] at this
        exact h.stk_rt H hsq ((hng q ho').imp_right .inl)
      · obtain rfl := List.mem_singleton.mp hb
        have := (hha.2.2 _ hq).1
        rw [eq_add_off] at this
        exact this.imp_right fun hx ↦ .inl (hx.resolve_right id)
      · subst e
        exact cont st' σ'' q hx hal hwd hk (hf ▸ ha)
    · refine ⟨σ'', fun _ ↦ False, fun _ ↦ False, [], [], own, [], hp, hh, hdf, fun b ↦ by rw [hlv]; simp, fun _ hb ↦ absurd hb List.not_mem_nil, fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim,
        fun _ hb ↦ absurd hb List.not_mem_nil, fun b hb ↦ .inl ⟨hb, List.not_mem_nil⟩, own_nodup h, fun st' e hk ha ↦ ?_⟩
      subst e
      exact null st' σ'' hx why hk (hf ▸ ha)

end

#guard_axioms callee_step
#guard_axioms pure_step
#guard_axioms malloc_step
#guard_axioms free_step
#guard_axioms realloc_step
#guard_axioms memalign_step

end

end ProverAsm.Bus.X64.BodyKit

