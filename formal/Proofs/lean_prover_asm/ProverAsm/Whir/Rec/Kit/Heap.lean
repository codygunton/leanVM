module

public import ProverAsm.Whir.Rec.Kit.WideWalk
public import ProverAsm.Whir.Rec.Kit.Cuts
import ProverAsm.Heavy

/-!
# The allocator's calls in the recursive prover's body

- `lib_step`: a call of a library function, which returns.
- `alloc_back`: the cut after `malloc` or `__rust_alloc`: refused, or a new held block.
- `free_back`: the cut after `free` of a held block.
- `rec_lib`: a refused allocation of the body's own, at the exit that it leads to, is a named stop.
-/

namespace ProverAsm.Whir.Rec.Kit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverAsm.Statement.TranscriptTier (LiveSwap)

set_option linter.unusedSectionVars false

public section

section
variable [Host] {k : Nat} {s0 st : MachineState} {R : MachineState → Prop}

/-- **A call of a library function.** -/
theorem lib_step {l : Label} {P : MachineData → Prop} {Q : MachineData → MachineData → Prop} (h : Spec (Kraken.label! l) P Q) (hpc : st.pc = Kraken.label! l) (hP : P st.data) (hr : Reaches s0 st)
    (cont : ∀ st', st'.pc = retOf st.data → rspOf st'.data = rspOf st.data + 8#64 → Q st.data st'.data → Reaches st st' → Reaches s0 st' → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have h := h _ hP
  rw [← hpc] at h
  exact (eventually_reaches h).bind fun st' ⟨h, hr'⟩ ↦ cont st' h.1 h.2.1 h.2.2 hr' (hr.trans hr')

/-- **The exits of a refused allocation by their place alone**: `RefusedExit` without its cause. -/
@[expose] def RefusedAt (st : MachineState) : Prop :=
  (st.pc = Kraken.label! rawVecHandleErrorLabel ∧ reg st.data .rdi ≠ 0) ∨ st.pc = Kraken.label! ProverAsm.Runtime.handleAllocErrorLabel

omit [Host] in
theorem RefusedAt.exit [Host] {st : MachineState} (h : RefusedAt st) (why : Host.refuses) : RefusedExit st :=
  h.imp (fun h ↦ ⟨h.1, h.2, why⟩) fun h ↦ ⟨h, why⟩

/-- The call at directive `i` of an allocation is one of the stage's library calls. -/
theorem stageOf_lib {F : List Directive} {lo hi i : Nat} {l f : Label} {fails : BitVec 64 → Prop} (hi' : (i, some l) ∈ callsIn F lo hi) (hl : allocOf.lookup l = some (f, fails)) :
    (⟨f, Host.addrOf (k + (i + 1)), fails, RefusedExit, fun _ _ ↦ True⟩ : LibSite) ∈ (stageOf F k lo hi).libs := by
  refine List.mem_filterMap.mpr ⟨(i, l), List.mem_map.mpr ⟨(i, some l), hi', rfl⟩, ?_⟩
  simp only [hl, Option.map_some]

/-- **A refused allocation of the body's own**: the call at directive `i` of `l` answered a failure at `r`, and the run is at the exit that it leads to. -/
theorem rec_lib {i : Nat} {l f : Label} {fails : BitVec 64 → Prop} {c r : MachineState} (hi : (i, some l) ∈ callsIn recCode 0 recCode.length) (hl : allocOf.lookup l = some (f, fails)) (hr : Reaches s0 c)
    (hc : c.pc = Kraken.label! f) (hret : retOf c.data = Host.addrOf (k + (i + 1))) (hcr : Reaches c r) (hpc : r.pc = retOf c.data) (hsp : rspOf r.data = rspOf c.data + 8#64) (hf : fails (reg r.data .rax))
    (hrs : Reaches r st) (hx : RefusedExit st) : StageStop (recStage k) s0 st := by
  exact .lib (stageOf_lib hi hl) hx ⟨c, r, ⟨hr, hc, hret⟩, hcr, hpc.trans hret, hsp, hf, trivial, hrs⟩

end

variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 m m' : MachineData} {lines : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {f' F n N : Nat} {p : BitVec 64}
  (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hA : Args σ T pool wp tb cell sc blocks ps m0 N) (hk : CallKept rt S σ T pool wp tb cell sc (F + 8) blocks ps m0 σ' lines own m)
include H hA hk

omit hA in
/-- **The `ProverState` across a call into the runtime** that does not take it. -/
theorem ps_same_rt (hS : 48 ≤ F) (hn : Sr + (F + 8) ≤ S) {G Gr : BitVec 64 → Prop} (hp : RtPostRel rt Sr σ' σ'' G Gr m m') (hG : ∀ q, InRange ps proverStateBytes q → ¬ G q) :
    OwnSame [(ps, proverStateBytes)] m.dmem m'.dmem := fun b hb q hq ↦ by
  obtain rfl := List.mem_singleton.mp hb
  obtain ⟨-, h2, -⟩ := hk.mine H (by omega) (.inr (.inl hq))
  refine hp.2.2.2.1 q fun hx ↦ ?_
  rcases hx with hx | hx | hx | hx
  · exact h2 (.inl hx)
  · exact H.stk_blocks (stk_ret H (hk.callee_ret H (by omega) hn (by unfold scratch scratchRet InRange at *; omega))) ⟨_, List.mem_cons_self, hq⟩
  · exact hG q hq hx
  · exact h2 (.inr (.inl hx))

omit [Kraken.Labels] H hA hk in
theorem ownSame_cons {b : BitVec 64 × Nat} {d d' : DataMem} (h : OwnSame [b] d d') (h' : OwnSame own d d') : OwnSame (b :: own) d d' := fun x hx ↦
  (List.mem_cons.mp hx).elim (fun e ↦ e ▸ h b (List.mem_singleton_self _)) (h' x)

/-- **The cut after an allocation**: refused and the held blocks as they were, or a new one held. -/
theorem alloc_back (hS : 48 ≤ F) (hn : Sr + (F + 8) ≤ S) {al : BitVec 64 → Prop} {why : Prop} (h : Allocated rt Sr σ' σ'' m m' p n al why) (hdf : m'.df = false) (hrsp : rspOf m' = rspOf m0 - BitVec.ofNat 64 f') :
    FrSame m0 F (F + 8 + N) [] m.dmem m'.dmem ∧ OwnSame ((ps, proverStateBytes) :: own) m.dmem m'.dmem ∧ (∀ r, calleeSaved r = true → reg m' r = reg m r) ∧
      ((p = 0 ∧ why ∧ CallKept rt S σ T pool wp tb cell sc f' blocks ps m0 σ'' lines own m') ∨
        (p ≠ 0 ∧ al p ∧ (p, n) ∉ own ∧ CallKept rt S σ T pool wp tb cell sc f' blocks ps m0 σ'' lines ((p, n) :: own) m')) := by
  obtain ⟨hR, hx, -⟩ := h
  have hlk := hk.la
  refine ⟨frSame_rt H hA hk hn hR fun _ _ hw ↦ hw.elim,
    ownSame_cons (ps_same_rt H hk hS hn hR fun _ _ hw ↦ hw) (ownSame_rt H hk (by omega) hn hR (fun _ h ↦ h) fun _ _ _ _ hw ↦ hw), hR.1.1, hx.imp (fun ⟨h0, hl, w⟩ ↦ ⟨h0, w, ?_⟩) fun ⟨h0, hh, ha, hl⟩ ↦ ?_⟩
  · exact hk.rtCall (old := []) (new := []) H (by omega) hn hR hrsp hdf (fun b ↦ by rw [hl]; simp) (fun _ hb ↦ absurd hb List.not_mem_nil) (fun _ h ↦ h.elim) (fun _ h ↦ h.elim) (fun _ h ↦ h.elim)
      (fun _ hb ↦ absurd hb List.not_mem_nil) (fun b hb ↦ .inl ⟨hb, List.not_mem_nil⟩) (own_nodup hk.own hlk)
  · have hsrc : ∀ q, InRange p n q → σ'.own q ∨ (m.dmem.get? q).isNone := fun q hq ↦ by
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
      exact (hh.2.2 i hi).1.imp_right fun h ↦ h.elim id False.elim
    have hnew : (p, n) ∉ own := fun hb ↦ by
      have hq := inRange_self (a := p) (hlk.2.2 _ (hk.own.live _ hb)).2.2.2.2.1
      exact hk.own_rt hb hq ((hsrc p hq).imp id .inl)
    exact ⟨h0, ha, hnew, hk.rtCall (old := []) (new := [(p, n)]) H (by omega) hn hR hrsp hdf (fun b ↦ by rw [hl]; simp [or_comm]) (fun _ hb ↦ absurd hb List.not_mem_nil) (fun _ h ↦ h.elim) (fun _ h ↦ h.elim)
      (fun _ h ↦ h.elim) (fun b hb ↦ .inr fun q hq ↦ by rw [List.mem_singleton] at hb; subst hb; exact (hsrc q hq).imp_right .inl)
      (fun b hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ .inr (e ▸ List.mem_singleton_self _)) fun hb ↦ .inl ⟨hb, List.not_mem_nil⟩) (List.nodup_cons.mpr ⟨hnew, own_nodup hk.own hlk⟩)⟩

/-- `free`'s precondition at a cut. -/
theorem free_pre (hS : 48 ≤ F) (h16 : (F + 8) % 16 = 0) (hn : Sr + (F + 8) ≤ S) (hb : (p, n) ∈ own) (hdi : reg m .rdi = p) : FreePre rt Sr σ' n m ∧ CallRule m := by
  have hl := hk.la.2.2 _ (hk.own.live _ hb)
  refine ⟨⟨hk.rtPre H (by omega) hn, .inr ?_⟩, hk.rule H h16 (by omega)⟩
  rw [hdi]
  exact ⟨hk.own.live _ hb, hl.1, hl.2.1, fun i hi hx ↦ hk.own_stk H hb (inRange_lt' hi) (stk_ret H (hk.callee_ret H (by omega) hn hx))⟩

/-- **The cut after a `free`** of a held block: the others stay. -/
theorem free_back (hS : 48 ≤ F) (hn : Sr + (F + 8) ≤ S) (hb : (p, n) ∈ own) (hdi : reg m .rdi = p) (h : FreePost rt Sr σ' n m m') (hdf : m'.df = false)
    (hrsp : rspOf m' = rspOf m0 - BitVec.ofNat 64 f') {own' : List (BitVec 64 × Nat)} (how : ∀ b ∈ own', b ∈ own ∧ b ≠ (p, n)) (hnd : own'.Nodup) :
    ∃ σ'', CallKept rt S σ T pool wp tb cell sc f' blocks ps m0 σ'' lines own' m' ∧ FrSame m0 F (F + 8 + N) [] m.dmem m'.dmem ∧ OwnSame ((ps, proverStateBytes) :: own') m.dmem m'.dmem ∧
      ∀ r, calleeSaved r = true → reg m' r = reg m r := by
  obtain ⟨σ'', hx, -⟩ := h
  rw [hdi] at hx
  have hlk := hk.la
  have hl := hlk.2.2 _ (hk.own.live _ hb)
  rcases hx with ⟨h0, -⟩ | ⟨-, hR, hlive⟩
  · exact absurd h0 hl.2.2.1
  classical
  refine ⟨σ'', hk.rtCall (old := [(p, n)]) (new := if (p, n) ∈ σ''.live then [(p, n)] else []) H (by omega) hn hR hrsp hdf (fun b ↦ ?_) (fun b hb' ↦ .inl (List.mem_singleton.mp hb' ▸ hb))
    (fun q hq ↦ .inr (.inr ⟨_, hb, hq⟩)) (fun q hq _ ↦ ⟨_, List.mem_singleton_self _, hq⟩) (fun q hq ↦ ⟨_, List.mem_singleton_self _, hq⟩) (fun b hb' ↦ .inl ?_)
    (fun b hb' ↦ .inl ⟨(how b hb').1, fun hx ↦ (how b hb').2 (List.mem_singleton.mp hx)⟩) hnd, frSame_rt H hA hk hn hR fun o ho hw ↦ ?_,
    ownSame_cons (ps_same_rt H hk hS hn hR fun q hq hw ↦ hk.own_ps H hb hw hq)
      (ownSame_rt H hk (by omega) hn hR (fun b hb' ↦ (how b hb').1) fun b hb' q hq hw ↦ (how b hb').2 (live_eq hlk (hk.own.live b (how b hb').1) (hk.own.live _ hb) hq hw)), hR.1.1⟩
  · by_cases he : b = (p, n)
    · subst he
      split <;> rename_i h <;> simp [h]
    · have e : b ∈ σ''.live ↔ b ∈ σ'.live := by rw [hlive]; exact List.mem_erase_of_ne he
      rw [e]
      split <;> simp [he]
  · split at hb'
    · exact List.mem_singleton.mp hb' ▸ hb
    · exact absurd hb' List.not_mem_nil
  · have hst := (slot_cases H hA (F := F) (by omega) ho).1
    exact ((hk.own_src hb hw).elim hst.1 fun ⟨b, hb, h⟩ ↦ hst.2.2 ⟨b, List.mem_cons_of_mem _ hb, h⟩).elim

end

public section

variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {own own' : List (BitVec 64 × Nat)} {F n N : Nat} {p : BitVec 64} {s0 st : MachineState} {R : MachineState → Prop}

/-- **A call of `free`** with a held block: the others stay. -/
theorem free_step (hfree : FreeSpec rt Sr) (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hA : Args σ T pool wp tb cell sc blocks ps m0 N)
    (hk : CallKept rt S σ T pool wp tb cell sc (F + 8) blocks ps m0 σ' lines own st.data) (hS : 48 ≤ F) (h16 : (F + 8) % 16 = 0) (hn : Sr + (F + 8) ≤ S) (hb : (p, n) ∈ own) (hdi : reg st.data .rdi = p)
    (hpc : st.pc = Kraken.label! "free") (hr : Reaches s0 st) (how : ∀ b ∈ own', b ∈ own ∧ b ≠ (p, n)) (hnd : own'.Nodup)
    (cont : ∀ st' σ'', st'.pc = retOf st.data → CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ'' lines own' st'.data → FrSame m0 F (F + 8 + N) [] st.data.dmem st'.data.dmem →
      OwnSame ((ps, proverStateBytes) :: own') st.data.dmem st'.data.dmem → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  lib_step (hfree σ' n) hpc (free_pre H hA hk hS h16 hn hb hdi) hr fun st' h1 h2 h3 _ h5 ↦ by
    have hsp : rspOf st'.data = rspOf m0 - BitVec.ofNat 64 F := by
      rw [h2, hk.rsp, BitVec.ofNat_add]
      generalize BitVec.ofNat 64 F = x
      rw [show BitVec.ofNat 64 8 = 8#64 from rfl]
      bv_omega
    obtain ⟨σ'', g1, g2, g3, g4⟩ := free_back H hA hk hS hn hb hdi h3.1 h3.2 hsp how hnd
    exact cont st' σ'' h1 g1 g2 g3 g4 h5

end

end ProverAsm.Whir.Rec.Kit
