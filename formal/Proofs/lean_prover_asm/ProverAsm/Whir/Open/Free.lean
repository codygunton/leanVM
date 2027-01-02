module

public import ProverAsm.Whir.Open.Walk
public import ProverAsm.Whir.Rec.Kit.Callee
import ProverAsm.Transcript.X64Tier.Grown
import ProverAsm.Heavy

/-!
# A `free` of the body, and the regions of a template that calls through the GOT

- `got_seen`, `own_seen`, `got_own_apart`: the GOT slot of a function of the runtime, and a part of a held block, as regions of a template.
- `free_step`: `free` of a held block. The other held blocks, the frame and the `ProverState` keep their bytes.
-/

namespace ProverAsm.Whir.Open

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverAsm.Whir.Rec.Kit

public section

section
variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 m : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {f n : Nat} {q : BitVec 64}

theorem own_live (h : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines' own m) {b : BitVec 64 × Nat} (hb : b ∈ own) :
    Mapped m.dmem b.1 b.2 ∧ NoWrap b.1 b.2 ∧ b.1 ≠ 0 ∧ b.2 < 2 ^ 63 ∧ 0 < b.2 ∧ b.1.toNat + b.2 < 2 ^ 64 :=
  have ⟨h1, h2, h3, h4, h5⟩ := h.la.2.2 b (h.own.live b hb)
  ⟨h1, h2, h3, Nat.lt_trans h4 (by decide), h5⟩

/-- The held blocks are each once in the list. -/
theorem own_nodup (h : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines' own m) : own.Nodup :=
  List.Pairwise.imp_of_mem (fun {b b'} hb _ hap e ↦ by
    subst e
    have := (own_live h hb).2.2.2.2.1
    unfold Apart at hap
    omega) h.own.apart

/-- Two held blocks with a common byte are one. -/
theorem own_eq (h : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines' own m) {b b' : BitVec 64 × Nat} (hb : b ∈ own) (hb' : b' ∈ own) (hq : InRange b.1 b.2 q) (hq' : InRange b'.1 b'.2 q) :
    b = b' := live_eq h.la (h.own.live b hb) (h.own.live b' hb') hq hq'

variable (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 n)
include H hAr

/-- **The first `k` bytes of a held block**, as a region of a template. -/
theorem own_seen (h : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines' own m) {b : BitVec 64 × Nat} (hb : b ∈ own) {k : Nat} (hk : k ≤ b.2) (h0 : 0 < k) : Seen S m0 n m.dmem (b.1, k) := by
  obtain ⟨hm, hw, -⟩ := own_live h hb
  have hsub : ∀ q, InRange b.1 k q → InRange b.1 b.2 q := fun q hq ↦ Nat.lt_of_lt_of_le hq hk
  refine ⟨h0, by unfold NoWrap at *; simp only; omega, fun i hi ↦ hm i (by simp only at hi; omega), fun q hq ↦ h.own_stk H hb (hsub q hq), fun i hi hq ↦ ?_⟩
  have hst := hAr.still i hi
  exact (h.own_src hb (hsub _ hq)).elim hst.1 fun ⟨r, hr, hin⟩ ↦ hst.2.2 ⟨r, List.mem_cons_of_mem _ hr, hin⟩

omit H hAr in
theorem got_at (h : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines' own m) : GotSlots σ' m.dmem := let ⟨_, _, hD, _⟩ := h.run; hD.1.2.2

omit hAr in
/-- **A GOT slot**, as a region of a template. -/
theorem got_seen (hg : ∀ i < n, GotApart (off (off (rspOf m0) 8) i) 1) (h : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines' own m) {l : Label} (hl : l ∈ runtimeSyms) :
    Seen S m0 n m.dmem (gotAddr l, 8) := by
  obtain ⟨hw, hn, -⟩ := (got_at h).1 l hl
  refine ⟨Nat.zero_lt_succ _, hn, hw.1, fun q hq hs ↦ ?_, fun i hi hq ↦ hg i hi l hl _ hq ?_⟩
  · have := H.rt.2.2.2.2.2 l hl _ hq
    rw [eq_add_off] at this
    exact this hs
  · rw [eq_add_off]
    exact inRange_self (by decide)

omit H hAr in
theorem got_own_apart (h : CallKept rt S σ T pool wp tb cell sc f blocks ps m0 σ' lines' own m) {l : Label} (hl : l ∈ runtimeSyms) {b : BitVec 64 × Nat} (hb : b ∈ own) {k : Nat} (hk : k ≤ b.2)
    (h0 : 0 < k) : Apart (gotAddr l) 8 b.1 k := by
  have hw := (own_live h hb).2.1
  refine Fragment.apart_of_disjoint (by decide) h0 ((got_at h).1 l hl).2.1 (by unfold NoWrap at *; omega) fun q hq hq' ↦ ?_
  have := (got_at h).2.1 b (h.own.live b hb) l hl _ hq
  rw [eq_add_off] at this
  exact this (Nat.lt_of_lt_of_le hq' hk)

end

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {F n : Nat} {st : MachineState}
  (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 n)
include H hAr

/-- **`free` of the held block `b`**, called from the body, with the bytes that no part of the call uses and the hole left alone too. -/
theorem free_step_all (hfree : FreeSpec rt Sr) (hSr : Sr + (F + 8) ≤ S) (hF : 48 ≤ F) (h16 : (F + 8) % 16 = 0)
    (h : CallKept rt S σ T pool wp tb cell sc (F + 8) blocks ps m0 σ' lines' own st.data) {b : BitVec 64 × Nat} (hb : b ∈ own) (hpc : st.pc = Kraken.label! "free") (hdi : reg st.data .rdi = b.1)
    {R : MachineState → Prop}
    (cont : ∀ st' σ'', st'.pc = retOf st.data → CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ'' lines' (own.filter (· ≠ b)) st'.data →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → FrSame m0 F (F + 8 + n) [] st.data.dmem st'.data.dmem → OwnSame (own.filter (· ≠ b)) st.data.dmem st'.data.dmem →
      (∀ q, InRange ps proverStateBytes q → st'.data.dmem.get? q = st.data.dmem.get? q) →
      (∀ q, Still σ T pool wp cell sc blocks ps m0 q → ¬ scratchRet m0 S q → st'.data.dmem.get? q = st.data.dmem.get? q) → HoleKept st.data st'.data → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have h1 := H.rsp
  have hrt := h.rtPre H (Sr := Sr) (by omega) hSr
  obtain ⟨hm, hw, hne, -, hpos, -⟩ := own_live h hb
  have hl := h.own.live b hb
  have hoff : ∀ i < b.2, ¬ scratchRet st.data Sr (b.1 + BitVec.ofNat 64 i) := fun i hi hx ↦ h.own_stk H hb (inRange_lt' hi) (stk_ret H (h.callee_ret H (by omega) hSr hx))
  have hP : FreePre rt Sr σ' b.2 st.data ∧ CallRule st.data := ⟨⟨hrt, .inr (by rw [hdi]; exact ⟨hl, hm, hw, hoff⟩)⟩, h.rule H h16 (by omega)⟩
  have hrun := hfree σ' b.2 st.data hP
  rw [← hpc] at hrun
  refine hrun.bind fun st' ⟨hpc', hsp, ⟨σ'', hpost, hhole⟩, hdf⟩ ↦ ?_
  rcases hpost with ⟨h0, -⟩ | ⟨-, hp, hlv⟩
  · exact absurd (hdi.symm.trans h0) hne
  rw [hdi] at hp hlv
  have hmem : ∀ b', b' ∈ own.filter (· ≠ b) ↔ b' ∈ own ∧ b' ≠ b := fun b' ↦ by simp [List.mem_filter]
  have hsp' : rspOf st'.data = rspOf m0 - BitVec.ofNat 64 F := by
    rw [hsp, h.rsp, BitVec.ofNat_add, ← BitVec.sub_sub]
    exact BitVec.sub_add_cancel _ _
  have inb : ∀ q, InRange b.1 b.2 q → InRegions [b] q := fun q hq ↦ ⟨b, List.mem_cons_self, hq⟩
  have hk := h.rtCall H (by omega) hSr hp hsp' hdf (old := [b]) (new := []) (own' := own.filter (· ≠ b))
    (fun b' ↦ by
      rw [hlv, ProverAsm.Transcript.X64Tier.mem_erase_iff_of_apart h.la.2.1 hpos]
      simp)
    (fun b' hb' ↦ .inl (List.mem_singleton.mp hb' ▸ hb)) (fun q hq ↦ .inr (.inr ⟨b, hb, hq⟩)) (fun q hq _ ↦ inb q hq) inb (fun _ hx ↦ absurd hx List.not_mem_nil)
    (fun b' hb' ↦ .inl ⟨((hmem b').mp hb').1, fun hx ↦ ((hmem b').mp hb').2 (List.mem_singleton.mp hx)⟩) ((own_nodup h).filter _)
  refine cont st' σ'' hpc' hk hp.1.1 (frSame_rt H hAr h hSr hp fun o ho hq ↦ ?_) (ownSame_rt H h (by omega) hSr hp (fun b' hb' ↦ ((hmem b').mp hb').1) fun b' hb' q hq hq' ↦
    ((hmem b').mp hb').2 (own_eq h ((hmem b').mp hb').1 hb hq hq')) (fun q hq ↦ hp.2.2.2.1 q fun hx ↦ ?_) (fun q hq hs ↦ h.still_keep_rt hp hq (fun hx ↦ hs (stk_ret H (H.stk.mpr (by have := (h.callee_stk H hSr).mp hx; omega)))) fun hx ↦ ?_) hhole
  · have hst := (slot_cases H hAr (F := F) (by omega) ho).1
    exact ((h.own_src hb hq).elim hst.1 fun ⟨r, hr, hin⟩ ↦ hst.2.2 ⟨r, List.mem_cons_of_mem _ hr, hin⟩).elim
  · have back : RtMem σ' T lines' st.data.dmem q → False := fun hx ↦ (h.back hx).elim (H.ps_rt hq).2 (H.ps_blocks hq)
    rcases hx with hx | hx | hx | hx
    · exact back (.inl hx)
    · exact H.stk_blocks (H.stkR.mpr (by have := (h.callee_stk H hSr).mp hx; omega)) ⟨_, List.mem_cons_self, hq⟩
    · exact h.own_ps H hb hx hq
    · exact back (.inr (.inl hx))
  · exact (h.own_src hb hx).elim hq.1 fun ⟨r, hr, hin⟩ ↦ hq.2.2 ⟨r, List.mem_cons_of_mem _ hr, hin⟩

/-- **`free` of the held block `b`**, called from the body. -/
theorem free_step (hfree : FreeSpec rt Sr) (hSr : Sr + (F + 8) ≤ S) (hF : 48 ≤ F) (h16 : (F + 8) % 16 = 0)
    (h : CallKept rt S σ T pool wp tb cell sc (F + 8) blocks ps m0 σ' lines' own st.data) {b : BitVec 64 × Nat} (hb : b ∈ own) (hpc : st.pc = Kraken.label! "free") (hdi : reg st.data .rdi = b.1)
    {R : MachineState → Prop}
    (cont : ∀ st' σ'', st'.pc = retOf st.data → CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ'' lines' (own.filter (· ≠ b)) st'.data →
      (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → FrSame m0 F (F + 8 + n) [] st.data.dmem st'.data.dmem → OwnSame (own.filter (· ≠ b)) st.data.dmem st'.data.dmem →
      (∀ q, InRange ps proverStateBytes q → st'.data.dmem.get? q = st.data.dmem.get? q) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st :=
  free_step_all H hAr hfree hSr hF h16 h hb hpc hdi fun st' σ'' h1 h2 h3 h4 h5 h6 _ _ ↦ cont st' σ'' h1 h2 h3 h4 h5 h6

end

#guard_axioms free_step

end

end ProverAsm.Whir.Open
