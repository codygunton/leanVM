module

public import ProverAsm.Whir.Open.Calls.DispBlocks
public import ProverAsm.Whir.Open.Calls.Body
public import ProverAsm.Runtime.X64.AllocLone
import ProverAsm.Whir.Open.Free
import ProverAsm.Whir.Open.Calls.Malloc
import ProverAsm.Heavy

/-!
# A function that allocates, called by the body itself (x86-64)

Where a job has one task, or the pool one thread, the compiler's code calls the job's function on the body's own thread, with `IN_TASK` set. The function's walk (`AllocGo`) is the one that a claim has; alone it is a run of
the program (`AllocGo.lone`).

- `clr_pre`: the runtime's precondition, with `IN_TASK` set. `lone_post`: the runtime's postcondition at the function's return.
- `lone_call`: **the call**: the body holds the function's blocks besides its own, and its other bytes are as they were.
-/

namespace ProverAsm.Whir.Open

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverAsm.Whir.Rec.Kit
open ProverX64V3Clmul.KeccakGkr (not_isNone_of_isSome)

set_option linter.unusedSectionVars false

public section

/-- **The postcondition of the runtime at the return of a function that holds `bs`**; the word of its return address is among the bytes that it may have written. -/
theorem lone_post [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 σ : RtState} {W : BitVec 64 → Prop} {K bs : List (BitVec 64 × Nat)} {m0 m : MachineData} (h : LoneAt rt S σ0 W [] K m0 σ bs m)
    (hr : ∀ r, calleeSaved r = true → m.regs.get64 r = m0.regs.get64 r) : RtPostRel rt S σ0 σ (fun p ↦ W p ∨ scratchRet m0 S p) (fun _ ↦ False) m0 m := by
  refine ⟨⟨hr, fun p hp hm ↦ h.body.kept p (fun hz ↦ ?_) hm⟩, h.body.at_.1, h.body.at_.2.1, fun p hp ↦ h.body.same p fun hx ↦ hp ?_, fun p hp ↦ ?_, h.body.at_.2.2, h.body.thr⟩
  · rcases hz with h' | h' | ⟨_, h', _⟩
    · exact hp (.inl h')
    · exact not_isNone_of_isSome hm h'
    · cases h'
  · rcases hx with (hx | hx | ⟨_, hx, _⟩) | hx
    · exact .inl hx
    · exact .inr (.inr (.inr hx))
    · cases hx
    · exact .inr (.inr (.inl hx))
  · rcases h.body.own p hp with hx | hx | ⟨_, hx, _⟩
    · exact .inl hx
    · exact .inr (.inl hx)
    · cases hx

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {F n N : Nat} {vt : Label} {entry : Int64} {c : MachineState} {Rd W : BitVec 64 → Prop}
  {Mid : List (BitVec 64 × Nat) → DataMem → Prop} {stop : MachineState → Prop} {End : List (BitVec 64 × Nat) → MachineState → Prop} {L : List (Nat × Nat)}

/-- **The runtime's precondition with `IN_TASK` set**, from that with it clear. -/
theorem clr_pre {m : MachineData} (h : RtPre rt Sr σ' (Clr tb m)) (hm : (m.dmem.get? (itAt tb)).isSome) (ho : ¬ σ'.own (itAt tb)) (hg : GotApart (itAt tb) 1) : RtPre rt Sr σ' m := by
  obtain ⟨⟨h1, h2, h3⟩, h4, h5, h6, h7, h8⟩ := h
  have kp : Kept (Clr tb m).dmem m.dmem := fun q hq ↦ by
    by_cases e : q = itAt tb
    · rw [e]; exact hm
    · rwa [clr_ne e] at hq
  have A : RtAt rt σ' m.dmem := ProverX64V3Clmul.Runtime.RtAt.of_same ⟨h4, h5, h7⟩ kp (W := fun q ↦ q = itAt tb) (fun q hq ↦ (clr_ne hq).symm) (fun q hq ↦ hq ▸ ho) fun l hl i hi e ↦
    hg l hl i hi (by rw [e]; exact inRange_self (by decide))
  exact ⟨⟨h1, h2, fun i hi ↦ kp _ (h3 i hi)⟩, A.1, A.2.1, h6, A.2.2, h8⟩

/-- **The body calls a function that allocates**, from its entry `c`, with `IN_TASK` set: to a stop of the function, or to its return. It reads `Rd`, and writes `W` in the body's frame, the offsets `L`. -/
theorem lone_call (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 n) (Ro : SiteRo S σ T pool wp tb cell sc blocks ps m0 vt entry)
    (h : CallKept rt S σ T pool wp tb cell sc (F + 8) blocks ps m0 σ' lines' own (Clr tb c.data)) (hm : (c.data.dmem.get? (itAt tb)).isSome) (Lb : LoneLib rt tb) (hhole : HoleOff rt) (hF : 48 ≤ F) (hSr : Sr + (F + 8) ≤ S)
    (hR : ∀ q, Rd q → (c.data.dmem.get? q).isSome ∧ ¬ σ'.own q) (hW : ∀ q, W q → ∃ o, q = slot m0 F o ∧ o + 48 < F ∧ ∃ r ∈ L, r.1 ≤ o ∧ o < r.2) (hgo : AllocGo rt Sr tb Rd W c.data Mid stop End N [] c)
    (hend : ∀ bs e, End bs e → rspOf e.data = rspOf c.data + 8#64 ∧ e.data.df = false ∧ ∀ r, calleeSaved r = true → e.data.regs.get64 r = c.data.regs.get64 r) :
    Eventually (step1 Host.exe) (fun e ↦ stop e ∨ ∃ σ'' bs, End bs e ∧ CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ'' lines' (bs ++ own) (Clr tb e.data) ∧ (e.data.dmem.get? (itAt tb)).isSome ∧
      FrSame m0 F (F + 8 + n) L c.data.dmem e.data.dmem ∧ OwnSame own c.data.dmem e.data.dmem ∧ ∀ q, InRange ps proverStateBytes q → e.data.dmem.get? q = c.data.dmem.get? q) c := by
  have h1 := H.rsp
  have hS48 : 48 ≤ S := by omega
  have t := lead_off (F' := F) H h Ro (by omega) hS48 (q := itAt tb) (.inr rfl)
  have P := clr_pre (h.rtPre H (by omega) hSr) hm (fun hx ↦ t.2.1 (.inl hx)) t.2.2
  have hcr : rspOf (Clr tb c.data) = rspOf c.data := rfl
  have ecr : (rspOf c.data).toNat = (rspOf m0).toNat - (F + 8) := by rw [← hcr, h.rsp, H.sub (by omega)]
  have hst : ∀ q, scratchRet c.data Sr q → FrLow m0 (F + 8 + Sr) q := fun q hq ↦ by
    have e : (rspOf c.data - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - (F + 8) - Sr := by
      rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ecr]; omega), ecr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    unfold scratchRet at hq
    rw [inRange_iff (by rw [e]; omega), e] at hq
    unfold FrLow
    omega
  have hWl : ∀ q, W q → FrLow m0 F q := fun q hq ↦ by
    obtain ⟨o, rfl, h3, -⟩ := hW q hq
    have := H.slot_nat hAr.wrap (F := F) (by omega) (o := o) (by omega)
    unfold FrLow
    omega
  have hWlow : ∀ q, W q ∨ scratchRet c.data Sr q → FrLow m0 (F + 8 + Sr) q := fun q hq ↦ hq.elim (fun hq ↦ by have := hWl q hq; unfold FrLow at this ⊢; omega) (hst q)
  have hoff := fun q hq ↦ lead_off (F' := F + 8 + Sr) H h Ro (by omega) hS48 (q := q) (.inl (hWlow q hq))
  have mapd : ∀ q, W q ∨ scratchRet c.data Sr q → (c.data.dmem.get? q).isSome := fun q hq ↦ by
    have hl := hWlow q hq
    unfold FrLow at hl
    have := h.stk_map H (q := q) (H.stkR.mpr (by omega))
    by_cases e : q = itAt tb
    · rw [e]; exact hm
    · rwa [clr_ne e] at this
  have LP : LonePre rt Sr σ' Rd W [] σ'.live c.data :=
    { rt := P
      live := .refl _
      off := fun _ ⟨_, hx, _⟩ ↦ absurd hx List.not_mem_nil
      use := fun p hp ↦ by
        have hx : (c.data.dmem.get? p).isSome ∧ ¬ σ'.own p := hp.elim (hR p) fun hp ↦ ⟨mapd p (.inl hp), fun ho ↦ (hoff p (.inl hp)).2.1 (.inl ho)⟩
        exact ⟨hx.1, fun hz ↦ hz.elim hx.2 fun hz ↦ hz.elim (not_isNone_of_isSome hx.1) fun ⟨_, hx, _⟩ ↦ absurd hx List.not_mem_nil⟩
      got := fun l hl i hi hw ↦ got_ne H h (hoff _ (.inl hw)).2.2 hl hi rfl
      hole := hhole _ _ P.2.1 }
  refine (AllocGo.lone Lb LP N [] σ' c LP.start (AllocGo.nodup N [] c List.nodup_nil hgo)).mono fun e hx ↦ hx.imp_right fun ⟨σ'', bs, A, hE, hn⟩ ↦ ?_
  obtain ⟨e1, e2, e3⟩ := hend bs e hE
  have hp := lone_post A e3
  have hit : (e.data.dmem.get? (itAt tb)).isSome := hp.1.2 _ (fun hx ↦ hx.elim (fun hx ↦ t.2.1 (.inl hx)) id) hm
  have hp' : RtPostRel rt Sr σ' σ'' (fun p ↦ W p ∨ scratchRet c.data Sr p) (fun _ ↦ False) (Clr tb c.data) (Clr tb e.data) := by
    obtain ⟨⟨a1, a2⟩, a3, a4, a5, a6, a7, a8⟩ := hp
    have no : ¬ σ''.own (itAt tb) := fun hx ↦ (a6 _ hx).elim (fun hx ↦ t.2.1 (.inl hx)) fun hx ↦ hx.elim (not_isNone_of_isSome hm) fun hx ↦ by
      have h2 := hWlow _ hx
      exact H.taskOff.1 (show scratchRet m0 S (itAt tb) from H.stkR.mpr (by unfold FrLow at h2; omega))
    have kp : Kept e.data.dmem (Clr tb e.data).dmem := fun q hq ↦ by
      rw [clr_get]
      split
      · rfl
      · exact hq
    have B : RtAt rt σ'' (Clr tb e.data).dmem := ProverX64V3Clmul.Runtime.RtAt.of_same ⟨a3, a4, a7⟩ kp (W := fun q ↦ q = itAt tb) (fun q hq ↦ clr_ne hq) (fun q hq ↦ hq ▸ no) fun l hl i hi e ↦
      t.2.2 l hl i hi (by rw [e]; exact inRange_self (by decide))
    refine ⟨⟨a1, fun q hq hm' ↦ ?_⟩, B.1, B.2.1, fun q hq ↦ ?_, fun q hq ↦ (a6 q hq).imp_right (Or.imp_left fun hx ↦ ?_), B.2.2, a8⟩
    · rw [clr_get] at hm' ⊢
      split
      · rfl
      · rename_i hne
        rw [ite_eq_right hne] at hm'
        exact a2 q hq hm'
    · by_cases hi : q = itAt tb
      · rw [hi, clr_get, clr_get, ite_eq_left rfl, ite_eq_left rfl]
      · rw [clr_ne hi, clr_ne hi]
        refine a5 q fun hx ↦ hq (hx.imp_right (Or.imp_right (Or.imp_right fun hx ↦ ?_)))
        rw [clr_ne hi]; exact hx
    · have hi : q ≠ itAt tb := fun e ↦ by rw [e] at hx; exact not_isNone_of_isSome hm hx
      rw [clr_ne hi]; exact hx
  have zn : ∀ b ∈ bs, ∀ q, InRange b.1 b.2 q → σ'.own q ∨ ((Clr tb c.data).dmem.get? q).isNone := fun b hb q hq ↦ by
    rcases A.body.zone q ⟨b, hb, hq⟩ with hx | hx | ⟨_, hx, _⟩
    · exact .inl hx
    · have hi : q ≠ itAt tb := fun e ↦ by rw [e] at hx; exact not_isNone_of_isSome hm hx
      exact .inr (by rw [clr_ne hi]; exact hx)
    · cases hx
  have rsp : rspOf (Clr tb e.data) = rspOf m0 - BitVec.ofNat 64 F := by
    show rspOf e.data = _
    rw [e1, show rspOf c.data = _ from h.rsp, BitVec.ofNat_add, ← BitVec.sub_sub]
    exact BitVec.sub_add_cancel _ _
  have K : CallKept rt S σ T pool wp tb cell sc F blocks ps m0 σ'' lines' (bs ++ own) (Clr tb e.data) := by
    refine h.rtCall (old := []) (new := bs) H (by omega) hSr hp' rsp e2 (fun b ↦ ?_) (fun _ hx ↦ absurd hx List.not_mem_nil) (fun q hq ↦ (hWlow q hq).mine H (by omega) hS48) (fun q hq ho ↦ ?_) (fun _ hx ↦ hx.elim)
      (fun b hb ↦ .inr fun q hq ↦ (zn b hb q hq).imp_right .inl) (fun b hb ↦ (List.mem_append.mp hb).elim .inr fun hb ↦ .inl ⟨hb, List.not_mem_nil⟩) ?_
    · rw [A.live.mem_iff, List.mem_append]
      exact ⟨fun hx ↦ hx.elim .inr fun hx ↦ .inl ⟨hx, List.not_mem_nil⟩, fun hx ↦ hx.elim (fun hx ↦ .inr hx.1) .inl⟩
    · rcases A.body.own q ho with hx | hx | ⟨_, hx, _⟩
      · exact ((hoff q hq).2.1 (.inl hx)).elim
      · exact (not_isNone_of_isSome (mapd q hq) hx).elim
      · cases hx
    · refine List.nodup_append.mpr ⟨hn, own_nodup h, fun b hb b' hb' e ↦ ?_⟩
      subst e
      have hl := own_live h hb'
      have hq := inRange_self (a := b.1) hl.2.2.2.2.1
      exact (zn b hb _ hq).elim (fun hx ↦ h.own_rt hb' hq (.inl hx)) fun hx ↦ h.own_rt hb' hq (.inr (.inl hx))
  refine ⟨σ'', bs, hE, K, hit, fun o ho hr ↦ ?_, fun b hb q hq ↦ ?_, fun q hq ↦ ?_⟩
  · have hf := frSame_rt (L := L) H hAr h hSr hp' (fun o ho hx ↦ ?_)
    · have := hf o ho hr
      have hne := (slot_cases H hAr (F := F) (by omega) ho).2.1
      rwa [clr_ne hne, clr_ne hne] at this
    · have e0 := H.slot_nat hAr.wrap (F := F) (by omega) ho
      rcases hx with hx | hx
      · obtain ⟨o', e', h3, h4⟩ := hW _ hx
        have e5 := H.slot_nat hAr.wrap (F := F) (by omega) (o := o') (by omega)
        rw [e'] at e0
        obtain rfl : o = o' := by omega
        exact h4
      · unfold scratchRet at hx
        have e : (rspOf c.data - BitVec.ofNat 64 Sr).toNat = (rspOf m0).toNat - (F + 8) - Sr := by
          rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), ecr]; omega), ecr, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        rw [inRange_iff (by rw [e]; omega), e] at hx
        omega
  · have hne : q ≠ itAt tb := fun e ↦ h.own_task H hb (by rw [e] at hq; exact hq)
    have := h.own_keep_rt H (by omega) hSr hp' hb hq fun hx ↦ h.own_stk H hb hq (H.stkR.mpr (by have := hWlow q hx; unfold FrLow at this; omega))
    rwa [clr_ne hne, clr_ne hne] at this
  · have hne : q ≠ itAt tb := fun e ↦ H.task_blocks ⟨_, List.mem_cons_self, by rw [e] at hq; exact hq⟩
    have := ps_rt_same H h hSr hp' (fun q hq hx ↦ H.stk_blocks (H.stkR.mpr (by have := hWlow q hx; unfold FrLow at this; omega)) ⟨_, List.mem_cons_self, hq⟩) q hq
    rwa [clr_ne hne, clr_ne hne] at this

end

#guard_axioms lone_call

end

end ProverAsm.Whir.Open
