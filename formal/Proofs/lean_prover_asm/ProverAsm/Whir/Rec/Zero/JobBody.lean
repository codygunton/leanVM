module

public import ProverAsm.Whir.Rec.Zero.JobKit
public import ProverAsm.Whir.Rec.Zero.States
import ProverAsm.Whir.Open.Free
import ProverAsm.Heavy

/-!
# The data of a chunk job of the recursive prover (x86-64)

- `body_of`: a job whose chain of pointers is in the frame at the cut before it, and that reads words of the frame, held blocks other than its buffer's and read-only data, is one of the body's (`ChunkBody`) in each state that
  the code reaches from the cut with writes to its frame off these words and to `IN_TASK`.
- `site_ro`: what a site asks of the read-only data, from the entry. `table_at`: a constant table at a cut.
-/

namespace ProverAsm.Whir.Rec.Zero

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.Commit ProverAsm.Whir.Rec.Weights ProverAsm.Statement.Whir ProverAsm.Statement.Whir.X64
open ProverAsm.Whir.Open (FrLow itAt Lead ChunkBody SiteRo own_live own_eq)
open ProverAsm.Runtime.X64.DispSite
open ProverX64V3Clmul.Whir.Chunks (ChunkJob TabAt)
open ProverX64V3Clmul.Whir.FnDisp (tasks)
open LeanVM.Parameters

set_option linter.unusedSectionVars false

@[expose] public section

/-- The ranges `Fr` of the frame (offset, length) are below the saved registers, and apart from the words `L` and from those that the publication writes. -/
def frOk (C : SiteC) (L : List (Nat × Nat)) (Fr : List (Nat × Nat)) : Bool :=
  Fr.all fun x ↦ Nat.blt (x.1 + x.2 + 48) recFrame && clear L x.1 x.2 && C.frW.all fun w ↦ Nat.ble (w.1 + w.2) recFrame && (Nat.ble (w.1 + w.2) x.1 || Nat.ble (x.1 + x.2) w.1)

/-- **Where a job reads**: ranges `Fr` of the frame, held blocks `old` that are not its buffer's, read-only data `ts`. -/
def ReadsIn (m0 : MachineData) (Fr : List (Nat × Nat)) (old ts : List (BitVec 64 × Nat)) (q : BitVec 64) : Prop := (∃ x ∈ Fr, InRange (fr m0 x.1) x.2 q) ∨ InRegions old q ∨ InRegions ts q

end

public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 m1 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own old ts : List (BitVec 64 × Nat)} {C : SiteC} {J : ChunkJob} {L Fr : List (Nat × Nat)} {o1 o2 o3 o4 : Nat} {bb : BitVec 64 × Nat}

/-- **The job is one of the body's.** -/
theorem body_of (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hk : CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ' lines' own m1) (hro : RoAt S σ T pool wp tb cell sc blocks ps m0 ts)
    (hS : recFrame + 8 ≤ S) (hbb : bb ∈ own) (henv : J.toChunkEnv = ⟨fr m0 o1, fr m0 o2, fr m0 o3, fr m0 o4, bb.1⟩) (hC : C.env = o1) (w1 : FrWord m0 o1 (fr m0 o2).toNat m1) (w2 : FrWords m0 o2 [(fr m0 o3).toNat, (fr m0 o4).toNat] m1)
    (w3 : FrWords m0 o4 [bb.1.toNat, J.w, J.n] m1) (ok : J.Ok) (hw0 : 0 < J.w) (hn0 : 0 < J.n) (hsmall : tasks J < 2 ^ 62) (hsz : J.sz * J.n ≤ bb.2) (hsrc : J.Src m1.dmem) (hrd : ∀ q, J.Rd q → ReadsIn m0 Fr old ts q)
    (hold : ∀ b ∈ old, b ∈ own ∧ b.1 ≠ bb.1) (hFr : frOk C L ((o1, 8) :: (o2, 16) :: (o4, 24) :: Fr) = true) {m : MachineData} {F' : Nat} (hF : F' ≤ S) (hL : Lead m0 F' tb m1 m)
    (hf : FrSame m0 recFrame frN L m1.dmem m.dmem) : ChunkBody C m0 recFrame own ts J m := by
  have hrf : recFrame = 7816 := rfl
  have hfrN : frN = 7832 := rfl
  have hr := H.rsp
  obtain ⟨e1, e2, e3, e4, e5⟩ : J.data = fr m0 o1 ∧ J.e = fr m0 o2 ∧ J.cl = fr m0 o3 ∧ J.v = fr m0 o4 ∧ J.base = bb.1 := by rw [henv]; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hfo := List.all_eq_true.mp hFr
  have fo : ∀ x ∈ (o1, 8) :: (o2, 16) :: (o4, 24) :: Fr, x.1 + x.2 + 48 < recFrame ∧ clear L x.1 x.2 = true ∧ ∀ w ∈ C.frW, w.1 + w.2 ≤ recFrame ∧ (w.1 + w.2 ≤ x.1 ∨ x.1 + x.2 ≤ w.1) := fun x hx ↦ by
    have := hfo x hx
    simp only [Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, Bool.or_eq_true, Nat.ble_eq] at this
    exact ⟨this.1.1, this.1.2, this.2⟩
  have fn : ∀ o, o ≤ recFrame → (fr m0 o).toNat = (rspOf m0).toNat - recFrame + o := fun o ho ↦ by
    unfold fr
    rw [toNat_add_ofNat _ _ (by rw [H.sub (by omega)]; omega), H.sub (by omega)]
  have nw : ∀ x ∈ (o1, 8) :: (o2, 16) :: (o4, 24) :: Fr, NoWrap (fr m0 x.1) x.2 := fun x hx ↦ by unfold NoWrap; rw [fn _ (by have := (fo x hx).1; omega)]; have := (fo x hx).1; omega
  have reads : ∀ q, J.Reads q → ReadsIn m0 ((o1, 8) :: (o2, 16) :: (o4, 24) :: Fr) old ts q := fun q hq ↦ by
    rcases hq with (hq | hq | hq) | hq
    · exact .inl ⟨(o1, 8), by simp, by rw [e1] at hq; exact hq⟩
    · exact .inl ⟨(o2, 16), by simp, by rw [e2] at hq; exact hq⟩
    · exact .inl ⟨(o4, 24), by simp, by rw [e4] at hq; exact hq⟩
    · exact (hrd q hq).imp_left fun ⟨x, hx, h⟩ ↦ ⟨x, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx)), h⟩
  obtain ⟨hbm, hbw, -, -, -, hbF⟩ := own_live hk hbb
  have outO : ∀ q, J.Out q → InRange bb.1 bb.2 q := fun q hq ↦ by
    have hq : InRange J.base (J.sz * J.n) q := hq
    rw [e5] at hq
    exact Nat.lt_of_lt_of_le hq hsz
  have low : ∀ x ∈ (o1, 8) :: (o2, 16) :: (o4, 24) :: Fr, ∀ q, InRange (fr m0 x.1) x.2 q → FrLow m0 recFrame q ∧ ¬ FrW C (rspOf m0 - BitVec.ofNat 64 recFrame) q := fun x hx q hq ↦ by
    have h1 := (fo x hx).1
    rw [inRange_iff (nw x hx), fn _ (by omega)] at hq
    refine ⟨by unfold FrLow; omega, fun ⟨w, hw, hqw⟩ ↦ ?_⟩
    obtain ⟨h3, h2⟩ := (fo x hx).2.2 w hw
    have e : rspOf m0 - BitVec.ofNat 64 recFrame + BitVec.ofNat 64 w.1 = fr m0 w.1 := rfl
    rw [e, inRange_iff (by rw [fn _ (by omega)]; omega), fn _ (by omega)] at hqw
    omega
  have apart : ∀ q, J.Out q → ¬ J.Reads q := fun q ho hq ↦ by
    have ho := outO q ho
    rcases reads q hq with ⟨x, hx, hq⟩ | ⟨b, hb, hq⟩ | hq
    · have := (low x hx q hq).1
      exact hk.own_stk H hbb ho (H.stkR.mpr (by unfold FrLow at this; omega))
    · obtain ⟨h1, h2⟩ := hold b hb
      exact h2 (by rw [own_eq hk h1 hbb hq ho])
    · obtain ⟨z1, z2, -, -, -, -⟩ := hro.now H hk hq
      obtain ⟨c1, c2, -, -⟩ := hro.free _ hq
      rcases hk.own_src hbb ho with (hy | hy | ⟨i, hi, hy⟩) | ⟨r, hr', hy⟩
      · exact c1 hy
      · rw [← z1] at hy
        exact not_none_of_some z2 hy
      · obtain ⟨r, hr', hy⟩ := line_region hi hy
        exact c2 ⟨r, List.mem_append_left _ hr', hy⟩
      · exact c2 ⟨r, List.mem_append_right _ (List.mem_cons_of_mem _ hr'), hy⟩
  have e8 : ∀ o, fr m0 o + 8#64 = fr m0 (o + 8) := fun o ↦ (fr_off (m0 := m0) o 8).symm
  have e16 : ∀ o, fr m0 o + 16#64 = fr m0 (o + 16) := fun o ↦ (fr_off (m0 := m0) o 16).symm
  have hinv : J.ChunkInv m1.dmem := by
    refine ⟨by rw [e1, e2]; exact w1, by rw [e2, e3]; exact w2 0 (Nat.succ_pos _), by rw [e2, e4, e8]; exact w2 1 (Nat.succ_lt_succ (Nat.succ_pos _)), by rw [e4, e5]; exact w3 0 (Nat.succ_pos _), by rw [e4, e8]; exact w3 1 (Nat.succ_lt_succ (Nat.succ_pos _)), by rw [e4, e16]; exact w3 2 (Nat.succ_lt_succ (Nat.succ_lt_succ (Nat.succ_pos _))), hw0, ?_, ?_, ?_, apart, hsrc⟩
    · rw [e1, e2, e4]
      exact ⟨nw (o1, 8) (by simp), nw (o2, 16) (by simp), nw (o4, 24) (by simp)⟩
    · rw [e5]
      exact fun i hi ↦ hbm i (by omega)
    · rw [e5]; omega
  have same : ∀ q, InRegions own q → m.dmem.get? q = m1.dmem.get? q := fun q ⟨b, hb, hq⟩ ↦ hL.same q fun hx ↦ hx.elim (fun hx ↦ hk.own_stk H hb hq (H.stkR.mpr (by unfold FrLow at hx; omega))) fun hx ↦ by
    subst hx
    exact (hk.own_src hb hq).elim H.task_rt fun ⟨b', hb', hx⟩ ↦ H.task_blocks ⟨b', List.mem_cons_of_mem _ hb', hx⟩
  have agree : ∀ q, J.Reads q → m.dmem.get? q = m1.dmem.get? q := fun q hq ↦ by
    rcases reads q hq with ⟨x, hx, hq⟩ | ⟨b, hb, hq⟩ | hq
    · obtain ⟨h1, h2, -⟩ := fo x hx
      obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists hq
      exact hf.byte (o := x.1) h2 (by omega) hi
    · exact same q ⟨b, (hold b hb).1, hq⟩
    · obtain ⟨-, -, -, -, -, a6⟩ := hro.now H hk hq
      exact hL.same q fun hx ↦ hx.elim (fun hx ↦ a6 (H.stkR.mpr (by unfold FrLow at hx; omega))) fun hx ↦ (hro.free _ hq).2.2.2 hx
  refine ⟨by rw [e1, hC]; rfl, fun q hq ↦ ?_, fun q hq ↦ ⟨bb, hbb, outO q hq⟩, ok, hinv.of_agree ok agree fun q hq ↦ ?_, hn0, hsmall⟩
  · rcases hq with hq | hq
    · rcases reads q hq with ⟨x, hx, hq⟩ | ⟨b, hb, hq⟩ | hq
      · exact .inl (low x hx q hq)
      · exact .inr (.inl ⟨b, (hold b hb).1, hq⟩)
      · exact .inr (.inr hq)
    · exact .inr (.inl ⟨bb, hbb, outO q hq⟩)
  · obtain ⟨i, hi, rfl⟩ := ProverAsm.Commit.X64.InRange.exists (outO q hq)
    exact hL.kept _ (hbm i hi)

end

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {a : RecArgs} {W : Array E}
  {m0 m1 : MachineData} {own : List (BitVec 64 × Nat)} {lines' : Nat → BitVec 64 × Nat} {f : Nat}

local notation "taken" => a.owned ++ a.psBufs.blocks

/-- **The read-only data of a site and `IN_TASK`**, from the entry. -/
theorem site_ro (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) {vt lab : Label} (hm : (vt, lab) ∈ whirVtables) :
    SiteRo S σ T pool wp tb cell sc taken a.ps m0 vt (Kraken.label! lab) := by
  have hc := hE.pre.2.2.2.2.1
  have hv : VtableSlotAt m0.dmem (addrOf vt) vtableCall (Kraken.label! lab) := hc.2.2.2.2.2.2.1 (vt, lab) (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hm)))
  have hsub : ∀ r ∈ [(addrOf vt, vtableCall + 8)], r ∈ readOnly := fun r hr ↦ by
    rw [List.mem_singleton.mp hr]
    exact List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _
      (List.mem_map.mpr ⟨(vt, vtableCall + 8), List.mem_map.mpr ⟨_, List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hm)), rfl⟩, rfl⟩)))
  exact ⟨hI.inTaskOff, hI.inTaskGot, hI.inTaskRo, (ro_of hE hI).sub hsub, hv, hc.1.1.1⟩

/-- A table of the constants is read-only data. -/
theorem table_ro {t : Label × List UInt8} (ht : t ∈ recTables) : (addrOf t.1, t.2.length) ∈ readOnly :=
  List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, List.mem_append_left _ ht, rfl⟩))

/-- **A constant table at a cut.** -/
theorem table_at (hE : RecEntry rt S σ T pool wp tb cell sc a W m0) (hI : RecImage S σ T pool wp tb cell sc a m0) (htb : sc.tbs 0 = tb) (hk : CallKept rt S σ T pool wp tb cell sc f taken a.ps m0 σ' lines' own m1)
    {t : Label × List UInt8} (ht : t ∈ recTables) (hal : tableAlign t.1 = t.2.length) : TabAt m1.dmem t.1 t.2 := by
  obtain ⟨⟨h1, h2⟩, -⟩ : TableAt m0 S t := hE.pre.2.2.2.2.1.2.2.1 t (List.mem_append_left _ ht)
  refine ⟨fun i hi ↦ ?_, by rw [← hal]; exact h2⟩
  exact ((ro_of hE hI).now (home_of hE hI htb) hk ⟨_, table_ro ht, inRange_lt' hi⟩).1.trans (h1 i hi)

end

#guard_axioms body_of
#guard_axioms site_ro
#guard_axioms table_at

end

end ProverAsm.Whir.Rec.Zero
