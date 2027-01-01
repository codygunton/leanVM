module

public import ProverAsm.Bus.X64.BodyKit.Callee
public import ProverAsm.Runtime.X64.DispSite.Rt
import ProverAsm.Heavy

/-!
# A dispatch inlined in the body

`ProverAsm.Runtime.X64.DispSite` runs a dispatch that is inlined in a function, from what the state before its publication says of the runtime, the pool and the stack (`Pt`). Here a cut of the body gives
that, and the site's end gives the next cut.

The body sets `IN_TASK` before the dispatch and clears it after it. `BodyKept` has it clear, so the step goes from the cut before the store to the one after the clear (`TaskStep` is each of these stores).

- `BodyKept.pt`: a cut, with `IN_TASK` set since, is a state before a publication.
- `BodyKept.mine_byte`, `RoAt.job_byte`: bytes that a job's claims may use.
- `BodyKept.site`: the cut after the dispatch.
-/

namespace ProverAsm.Bus.X64.BodyKit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Runtime.X64.DispSite

set_option linter.unusedSectionVars false

@[expose] public section

/-- **A store to the byte at `it`**, from `m` to `s`. -/
structure TaskStep (it : BitVec 64) (m s : MachineData) : Prop where
  same : SameOutside m.dmem s.dmem (· = it)
  kept : Kept m.dmem s.dmem

/-- **What a site asks of the entry** besides `Home`: `IN_TASK` is none of the bytes that a dispatch or a worker's start reads, `GLOBAL_PANIC_COUNT` does not wrap around, and the job's vtable is read-only data
off what the pool and its threads use. -/
structure SiteHome [Kraken.Labels] (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks rw : List (BitVec 64 × Nat)) (m0 : MachineData) (vt : Label) : Prop where
  reads : ¬ DispatchReads pool wp T cell m0.dmem (tb + addrOf inTaskDtpoffLabel)
  thread : 2 ≤ T → ¬ ThreadRo (tb + addrOf inTaskDtpoffLabel)
  gpc : NoWrap (addrOf globalPanicCountLabel) 8
  vt : RoAt S σ T pool wp tb cell sc blocks rw m0 [(addrOf vt, vtableCall + 8)]
  vtPool : OffPool σ T pool wp cell sc m0 [(addrOf vt, vtableCall + 8)]

end

public section

section
variable [LocalArea] [Kraken.Labels] {rt : Runtime} {S Sd : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 m s : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {q : BitVec 64} {C : SiteC}

local notation "Kept'" => KeptAt rt S σ T pool wp tb cell sc
local notation "Home'" => Home rt S σ T pool wp tb cell sc blocks rw W m0
local notation "it" => tb + addrOf inTaskDtpoffLabel

/-- The state `m` with RSP at the top of the local area: the entry of the site's function, for the pool's contract. -/
@[expose] def topOf (m0 m : MachineData) : MachineData := { m with regs := m.regs.set64 .rsp (rspOf m0 - BitVec.ofNat 64 (depth m0 - LocalArea.bytes)) }

theorem kept_top (h : Kept' (depth m0) blocks W m0 σ' lines' own m) : Kept' (depth m0 - LocalArea.bytes) blocks W m0 σ' lines' own (topOf m0 m) :=
  { h with rsp := get64_set64_self _ _ _ }

/-- The stack of the site. -/
theorem top_stk (H : Home') (hS : Sd + drainFrame + 8 + depth m0 ≤ S) :
    scratchRet (topOf m0 m) (LocalArea.bytes + (Sd + drainFrame + 8)) q ↔ (gf m0 0).toNat - (Sd + drainFrame + 8) ≤ q.toNat ∧ q.toNat < (gf m0 0).toNat + LocalArea.bytes + 8 := by
  have h1 := H.rsp
  have h3 := H.depth
  have hg : (gf m0 0).toNat = (rspOf m0).toNat - depth m0 := by rw [H.gf_nat (by omega), Nat.add_zero]
  have h2 : (rspOf (topOf m0 m)).toNat = (rspOf m0).toNat - (depth m0 - LocalArea.bytes) := by
    rw [show rspOf (topOf m0 m) = _ from get64_set64_self _ _ _, H.sub (by omega)]
  have h4 : (rspOf (topOf m0 m) - BitVec.ofNat 64 (LocalArea.bytes + (Sd + drainFrame + 8))).toNat = (rspOf m0).toNat - depth m0 - (Sd + drainFrame + 8) := by
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), h2]
    omega
  unfold scratchRet
  rw [inRange_iff (by rw [h4]; omega), h4, hg]
  omega

section
variable (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (h : KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ' lines' own m)
include H h

/-- **`IN_TASK` at a cut** is none of the pool's bytes, of its threads', of the scratches, of the runtime's. -/
theorem task_off {vt : Label} (V : SiteHome S σ T pool wp tb cell sc blocks rw m0 vt) (hS : depth m0 ≤ S) :
    (m.dmem.get? it).isSome ∧ ¬ σ'.own it ∧ ¬ InRegions (Scratches.regions { sc with lines := lines' } T) it ∧ ¬ PoolBytes σ' T pool wp cell sc.tbs m.dmem it := by
  have hd := H.depth
  obtain ⟨h1, h2, -, h4, h5⟩ := h.task_now (Sr := 0) H V.reads (by omega) (by omega)
  exact ⟨h1, h2, h4, h5⟩

/-- **A cut, with `IN_TASK` changed since, is a state before a publication** of the site `C`, whose frame is the local area. -/
theorem _root_.ProverAsm.Contract.Prove.Cut.BodyKept.pt (V : SiteHome S σ T pool wp tb cell sc blocks rw m0 C.vt) (hT : 2 ≤ T) (hS : Sd + drainFrame + 8 + depth m0 ≤ S)
    (hN : C.N = LocalArea.bytes) (hkn : C.kn = []) (hs : TaskStep it m s) :
    Pt C rt (LocalArea.bytes + (Sd + drainFrame + 8)) σ' T pool wp cell { sc with lines := lines' } (topOf m0 m) (gf m0 0) Sd lines' σ' s := by
  have h1 := H.rsp
  have h3 := H.depth
  have hg : (gf m0 0).toNat = (rspOf m0).toNat - depth m0 := by rw [H.gf_nat (by omega), Nat.add_zero]
  have hE := kept_top h
  have hf8 : 48 ≤ depth m0 - LocalArea.bytes := by omega
  have hr : LocalArea.bytes + (Sd + drainFrame + 8) + (depth m0 - LocalArea.bytes) ≤ S := by omega
  have hready := h.ready
  have PP := hready.1.2.1 hT
  obtain ⟨t1, t2, t3, t4⟩ := task_off H h V (by omega)
  have nt : ∀ q, PoolBytes σ' T pool wp cell sc.tbs m.dmem q → s.dmem.get? q = m.dmem.get? q := fun q hq ↦ hs.same q fun e ↦ t4 (e ▸ hq)
  have hL : Lent S (LocalArea.bytes + (Sd + drainFrame + 8)) rw own m0 (topOf m0 m) [] := fun _ hx ↦ nomatch hx
  have hsub : ∀ q, InRange (addrOf C.vt + BitVec.ofNat 64 vtableCall) 8 q → InRegions [(addrOf C.vt, vtableCall + 8)] q := fun q hq ↦
    ⟨_, List.mem_singleton.mpr rfl, BarFix.sub hq (Nat.le_refl _) (by decide)⟩
  have pin : ∀ q, InRange pool poolBytes q → PoolBytes σ' T pool wp cell sc.tbs m.dmem q := fun q hq ↦ .inl (.inl ⟨hT, .inl hq⟩)
  refine
    { two := hT
      entry := ⟨rt, hE.rtPre H (by omega) hr, hready, ?_, fun q hq ↦ hE.scr_stack H (by omega) hr hq, fun _ ⟨_, hx, _⟩ ↦ (nomatch hx), fun _ _ _ ⟨_, hx, _⟩ ↦ (nomatch hx), fun q hq ↦ ?_⟩
      top := by rw [hN, hg]; omega
      low := by rw [hg]; omega
      align := by rw [hg]; have := H.align; omega
      stk := fun q h1 h2 ↦ (top_stk H hS).mpr ⟨h1, by rw [hN] at h2; omega⟩
      since := CallSince.write hs.kept PP.pool.2.2.2.2.2.2.2.2.2.2.1 (fun q hq ↦ nt q ?_) fun q hq ↦ nt q ?_
      live := fun _ hb _ _ ↦ hb
      rt := ProverX64V3Clmul.Runtime.RtAt.of_same h.run.1 hs.kept hs.same (fun q hq ↦ hq ▸ t2) fun l hl i hi e ↦ ?_
      tls := ProverX64V3Clmul.Mle.FillTab.TlsScratch.of_sameOutside hready.1.2.2.2.1 hs.kept hs.same fun i hi q hq e ↦ t3 (e ▸ cell_region (sc := { sc with lines := lines' }) hi hq)
      idle := (PoolIdle.of_pre PP).of_agree fun i hi ↦ nt _ (pin _ (inRange_lt' hi))
      ro := fun q hq ↦ ?_
      vt := fun q hq hx ↦ V.vtPool q (hsub q hq) (h.shared_back hx)
      gpc := V.gpc
      kn := fun _ hx ↦ by rw [hkn] at hx; exact (nomatch hx) }
  · exact hL.sharedApart H hE (by omega) (by omega) hr (ts := []) fun _ ⟨_, hx, _⟩ ↦ (nomatch hx)
  · obtain ⟨-, a2, a3, a4, -, a6⟩ := V.vt.now H hE (hsub q hq)
    refine ⟨a2, a3, fun hx ↦ a6 (stk_ret H (hE.callee_ret H (by omega) hr hx)), fun ⟨r, hr, hin⟩ ↦ a4 ⟨r, ?_, hin⟩⟩
    rwa [List.append_nil] at hr
  · rcases hq with hq | hq
    · exact pin q (BarFix.sub hq (by decide) (by decide))
    · exact .inl (.inl ⟨hT, .inr (.inl hq)⟩)
  · obtain ⟨i, h0, hi, hq⟩ := hq
    rw [(hready.1.2.2.2.1 i hi).2.2.2.2.1] at hq
    exact .inr (.inl ⟨i, hi, .inr hq⟩)
  · exact H.taskGot l hl i hi e.symm
  · refine hs.same q fun e ↦ ?_
    subst e
    rcases hq with hq | hq | hq | hq
    · exact t4 (.inl (.inr (hq.imp_right (.imp_right .inl))))
    · exact V.thread hT hq
    · obtain ⟨-, -, -, h4⟩ := V.vt.free _ (hsub _ hq)
      exact h4 rfl
    · exact t4 (.inl (.inr (.inr (.inr (.inr hq)))))

end

end

end

end ProverAsm.Bus.X64.BodyKit
