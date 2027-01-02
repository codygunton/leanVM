module

public import ProverAsm.Whir.Open.Free
public import ProverAsm.Whir.Open.Stage
import ProverAsm.Transcript.X64Tier.Grown
import ProverAsm.Heavy

/-!
# A `malloc` of the opening's body

- `malloc_step`: a call of `malloc` from a cut. It returns `0` and the held blocks are as they were, or a new held block. The frame, the other held blocks and the `ProverState` keep their bytes.
- `malloc_refused`: where a call of the opening's code returned `0`, the exit that the code then comes to is a named stop.
-/

namespace ProverAsm.Whir.Open

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.Whir.StackOpenOpenBatchMixedWhirStacked (code)

set_option linter.unusedSectionVars false

public section

section
variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ σ' σ'' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 m m' : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {F n : Nat} {G Gr : BitVec 64 → Prop}

/-- **The `ProverState` across a call into the runtime** that was not given it. -/
theorem ps_rt_same (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (h : CallKept rt S σ T pool wp tb cell sc (F + 8) blocks ps m0 σ' lines' own m) (hSr : Sr + (F + 8) ≤ S)
    (hp : RtPostRel rt Sr σ' σ'' G Gr m m') (hG : ∀ q, InRange ps proverStateBytes q → ¬ G q) : ∀ q, InRange ps proverStateBytes q → m'.dmem.get? q = m.dmem.get? q := fun q hq ↦
  hp.2.2.2.1 q fun hx ↦ by
    have h1 := H.rsp
    have back : RtMem σ' T lines' m.dmem q → False := fun hx ↦ (h.back hx).elim (H.ps_rt hq).2 (H.ps_blocks hq)
    rcases hx with hx | hx | hx | hx
    · exact back (.inl hx)
    · exact H.stk_blocks (H.stkR.mpr (by have := (h.callee_stk H hSr).mp hx; omega)) ⟨_, List.mem_cons_self, hq⟩
    · exact hG q hq hx
    · exact back (.inr (.inl hx))

end

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {F n N : Nat} {s0 st : MachineState} {R : MachineState → Prop}

/-- What a callee of the body keeps, with the blocks `own`: the saved registers, the frame outside `L`, the blocks' bytes, the `ProverState`. -/
@[expose] def Stay (ps : BitVec 64) (m0 : MachineData) (F n : Nat) (L : List (Nat × Nat)) (own : List (BitVec 64 × Nat)) (m m' : MachineData) : Prop :=
  (∀ r, calleeSaved r = true → reg m' r = reg m r) ∧ FrSame m0 F (F + 8 + n) L m.dmem m'.dmem ∧ OwnSame own m.dmem m'.dmem ∧ ∀ q, InRange ps proverStateBytes q → m'.dmem.get? q = m.dmem.get? q

/-- **`malloc` of `N` bytes**, called from the body. -/
theorem malloc_step (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 n) (hmal : MallocSpec rt Sr) (hSr : Sr + (F + 8) ≤ S) (hF : 48 ≤ F)
    (h16 : (F + 8) % 16 = 0) (h : CallKept rt S σ T pool wp tb cell sc (F + 8) blocks ps m0 σ' lines' own st.data) (hpc : st.pc = Kraken.label! "malloc") (hdi : (reg st.data .rdi).toNat = N) (h0 : 0 < N)
    (hr : Reaches s0 st)
    (cont : ∀ st' σ'', st'.pc = retOf st.data → rspOf st'.data = rspOf st.data + 8#64 → Stay ps m0 F n [] own st.data st'.data → Reaches st st' → Reaches s0 st' →
      (reg st'.data .rax = 0 ∧ Host.refuses ∧ CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ'' lines' own st'.data) ∨
        (reg st'.data .rax ≠ 0 ∧ MallocAligned N (reg st'.data .rax) ∧ (reg st'.data .rax, N) ∉ own ∧
          CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ'' lines' ((reg st'.data .rax, N) :: own) st'.data) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have h1 := H.rsp
  have hrun := hmal σ' st.data ⟨h.rtPre H (Sr := Sr) (by omega) hSr, hdi ▸ h0, h.rule H h16 (by omega)⟩
  rw [← hpc] at hrun
  refine (eventually_reaches hrun).bind fun st' ⟨⟨hpc', hsp, ⟨σ'', hR, hx, _⟩, hdf⟩, hr'⟩ ↦ ?_
  simp only [hdi] at hx
  have hla := h.la
  have hsp' : rspOf st'.data = rspOf m0 - BitVec.ofNat 64 F := by
    rw [hsp, h.rsp, BitVec.ofNat_add, ← BitVec.sub_sub]
    exact BitVec.sub_add_cancel _ _
  obtain ⟨p, hpe⟩ : ∃ p, reg st'.data .rax = p := ⟨_, rfl⟩
  rw [hpe] at hx
  refine cont st' σ'' hpc' hsp ⟨hR.1.1, frSame_rt H hAr h hSr hR fun _ _ hw ↦ hw.elim, ownSame_rt H h (by omega) hSr hR (fun _ h ↦ h) fun _ _ _ _ hw ↦ hw, ps_rt_same H h hSr hR fun _ _ hw ↦ hw⟩ hr' (hr.trans hr') ?_
  rw [hpe]
  refine hx.imp (fun ⟨h0, hl, why⟩ ↦ ⟨h0, why, ?_⟩) fun ⟨h0, hh, ha, hl⟩ ↦ ?_
  · exact h.rtCall (old := []) (new := []) H (by omega) hSr hR hsp' hdf (fun b ↦ by rw [hl]; simp) (fun _ hb ↦ absurd hb List.not_mem_nil) (fun _ h ↦ h.elim) (fun _ h ↦ h.elim) (fun _ h ↦ h.elim)
      (fun _ hb ↦ absurd hb List.not_mem_nil) (fun b hb ↦ .inl ⟨hb, List.not_mem_nil⟩) (own_nodup h)
  · have hsrc : ∀ q, InRange p N q → σ'.own q ∨ (st.data.dmem.get? q).isNone := fun q hq ↦ by
      have e : q = p + BitVec.ofNat 64 (q - p).toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel]
      rw [e]
      exact (hh.2.2 _ hq).1.imp_right fun h ↦ h.elim id False.elim
    have hnew : (p, N) ∉ own := fun hb ↦ by
      have hq := inRange_self (a := p) (own_live h hb).2.2.2.2.1
      exact h.own_rt hb hq ((hsrc p hq).imp id .inl)
    exact ⟨h0, ha, hnew, h.rtCall (old := []) (new := [(p, N)]) H (by omega) hSr hR hsp' hdf (fun b ↦ by rw [hl]; simp [or_comm]) (fun _ hb ↦ absurd hb List.not_mem_nil) (fun _ h ↦ h.elim)
      (fun _ h ↦ h.elim) (fun _ h ↦ h.elim) (fun b hb ↦ .inr fun q hq ↦ by rw [List.mem_singleton] at hb; subst hb; exact (hsrc q hq).imp_right .inl)
      (fun b hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ .inr (e ▸ List.mem_singleton_self _)) fun hb ↦ .inl ⟨hb, List.not_mem_nil⟩) (List.nodup_cons.mpr ⟨hnew, own_nodup h⟩)⟩

/-- **A refused `malloc`** of the opening's code: the call at directive `i` returned `0`, and the run comes to the exit `st`. -/
theorem malloc_refused {k i : Nat} {calls : List LibSite} {c r : MachineState} (hi : (i, some "malloc@GOTPCREL") ∈ callsIn code 0 code.length) (hr : Reaches s0 c) (hc : c.pc = Kraken.label! "malloc")
    (hret : retOf c.data = Host.addrOf (k + (i + 1))) (hcr : Reaches c r) (hpc : r.pc = retOf c.data) (hsp : rspOf r.data = rspOf c.data + 8#64) (h0 : reg r.data .rax = 0) (hrs : Reaches r st)
    (hx : FailStop st) : StageStop (openStage k calls) s0 st :=
  .lib (malloc_site hi) (.inl hx) ⟨c, r, ⟨hr, hc, hret⟩, hcr, hpc.trans hret, hsp, h0, trivial, hrs⟩

end

#guard_axioms malloc_step
#guard_axioms malloc_refused

end

end ProverAsm.Whir.Open
