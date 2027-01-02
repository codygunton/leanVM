module

public import ProverAsm.Whir.Rec.OpenFirst.Packet
public import ProverAsm.Whir.Rec.OpenLater.Back
public import ProverAsm.Commit.X64.Rows.SelectedTarget
import ProverAsm.Whir.Rec.Kit.Slot
import ProverAsm.Whir.Rec.Kit.Heap
import ProverAsm.Whir.Rec.OpenLater.Pre
import ProverAsm.Commit.X64.Rows.L0Groups
import ProverAsm.Heavy

/-!
# The two calls that read the stack's rows

- `fr_lent`, `buf_lent`, `fr_buf`, `fr_fr`: a part of the frame and a held buffer, lent to a callee.
- `positions_pre`, `list_back`: the call of `group_positions`, and the cut after a call that returns a new list of numbers (`groups` too).
- `RowsZeroSpec`: what C4.08 proves of `rows` at this call. `rows_zero` takes it from there.
- `rows_back`: the cut after `rows`.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Rec.OpenLater
open ProverAsm.Commit.X64.Rows (RowsMore RowsPostOff RowsByte rowsOut)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol LeanVM.Protocol.Compile LeanVM.Prover
open ProverX64V3Clmul.Whir.Open (PositionsPre ListPost)
open ProverX64V3Clmul.Runtime (SpecOrAbort)
open Deployment.C4.Target (L0RowsBacking L0RowsMsg l0Positions RowsCalls)

set_option linter.unusedSectionVars false

@[expose] public section

/-- **`rows` at level 0's call**: from the committed stack `w`, each run returns with the rows at the positions in a new block that is no line of a scratch, or the process ends for want of memory (`MemoryAbort`). -/
def RowsZeroSpec [Host] (rt : Runtime) (S : Nat) (cell tb : BitVec 64) (o : Nat) : Prop :=
  ∀ σ T pool wp (sc : Scratches) b packet logN ρ (w msg : List K) ps, sc.tbs 0 = tb → sc.off = o →
    SpecOr ProverX64V3Clmul.Runtime.MemoryAbort (Kraken.label! rowsLabel)
      (fun m ↦ ProverDataAt m.dmem packet b logN ρ w ∧ L0RowsBacking m.dmem packet T (logN - 6 + ρ) ρ (rowWordsOf (w.length / 2 ^ (logN - 6))) (w.length / 2 ^ (logN - 6)) ∧
        0 < w.length / 2 ^ (logN - 6) ∧ w.length / 2 ^ (logN - 6) ≤ rowWordsOf (w.length / 2 ^ (logN - 6)) ∧ w.length = w.length / 2 ^ (logN - 6) * 2 ^ (logN - 6) ∧ L0RowsMsg m.dmem packet w msg ∧
        reg m .rdx = packet ∧ reg m .rsi = off packet 72 ∧
        RowsPre rt S σ T pool wp cell sc (logN - 6 + ρ) ρ (rowWordsOf (w.length / 2 ^ (logN - 6))) (laneMsg w (w.length / 2 ^ (logN - 6)) (rowWordsOf (w.length / 2 ^ (logN - 6))) (2 ^ (logN - 6))) msg ps m ∧
        RowsMore S σ T pool wp sc (logN - 6 + ρ) (rowWordsOf (w.length / 2 ^ (logN - 6))) ps m)
      (RowsPostOff rt S σ T pool wp cell sc (logN - 6 + ρ) ρ (rowWordsOf (w.length / 2 ^ (logN - 6))) (laneMsg w (w.length / 2 ^ (logN - 6)) (rowWordsOf (w.length / 2 ^ (logN - 6))) (2 ^ (logN - 6))) ps)

end

public section

/-- `RowsZeroSpec` from the placed code and the runtime. -/
theorem rows_zero [Host] {rt : Runtime} {S S0 Sw kr o : Nat} {cell tb : BitVec 64} (hp : Placed ProverX64V3Clmul.Ntt.AdditiveNttF64Rows.code kr) (hC : RowsCalls rt S0 Sw tb cell o) (hS : S0 + 3560 ≤ S)
    (hSw : S0 + 2192 ≤ Sw) : RowsZeroSpec rt S cell tb o := by
  rintro σ T pool wp sc b packet logN ρ w msg ps rfl rfl
  exact Deployment.C4.Target.selectedRowsBody_off rt S S0 Sw σ T pool wp cell sc kr logN ρ b packet w msg ps hp hC hS hSw

section
variable [Kraken.Labels] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 m m' : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)}
variable (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hA : Args σ T pool wp tb cell sc blocks ps m0 8)
  (h : CallKept rt S σ T pool wp tb cell sc (recFrame + 8) blocks ps m0 σ' lines' own m) (hSr : Sr + (recFrame + 8) ≤ S)
include H hA h hSr

/-- A part of the frame below the pushed registers. -/
theorem fr_lent {o n : Nat} (ho : o + n + 48 ≤ recFrame) : NoWrap (fr m0 o) n ∧ Mapped m.dmem (fr m0 o) n ∧ ∀ q, InRange (fr m0 o) n q → Mine S ps own m0 q ∧ ¬ scratchRet m Sr q ∧ scratchRet m0 S q := by
  obtain ⟨s1, s2, -, s4⟩ := slot_region H hA h (by decide) hSr ho
  exact ⟨s1, s2, fun q hq ↦ ⟨(s4 q hq).2.2.2.2.1, (s4 q hq).1, (s4 q hq).2.2.2.2.2⟩⟩

omit hA in
/-- A buffer in a held block. -/
theorem buf_lent {r : BitVec 64 × Nat} (hr : BufOk own r) : NoWrap r.1 r.2 ∧ (∀ q, InRange r.1 r.2 q → Mine S ps own m0 q ∧ ¬ scratchRet m Sr q) ∧ Apart r.1 r.2 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧ 8 ≤ r.1.toNat := by
  obtain ⟨⟨n, h1, h2⟩, h3, h4⟩ := hr
  have hl := h.la.2.2 _ (h.own.live _ h2)
  have hin : ∀ x, InRange r.1 r.2 x → InRange r.1 n x := fun x hx ↦ Nat.lt_of_lt_of_le hx h1
  refine ⟨by have := hl.2.1; unfold NoWrap at this ⊢; simp only at this; omega, fun x hx ↦ ⟨.inr (.inr ⟨_, h2, hin x hx⟩), fun hx' ↦ h.own_stk H h2 (hin x hx) (stk_ret H (h.callee_ret H (by omega) hSr hx'))⟩,
    ProverAsm.Whir.Rec.OpenLater.Apart.sub (h.own.stack _ h2).2 h1 (Nat.le_refl _), ?_⟩
  have : r.1.toNat ≠ 0 := fun he ↦ hl.2.2.1 (BitVec.eq_of_toNat_eq he)
  omega

theorem fr_nat {o : Nat} (ho : o < recFrame) : (fr m0 o).toNat = (rspOf m0).toNat - recFrame + o := H.slot_nat hA.wrap (F := recFrame) (by omega) (by omega)

theorem fr_fr {o n o' n' : Nat} (h1 : o + n ≤ o') (h2 : o' < recFrame) : Apart (fr m0 o) n (fr m0 o') n' := by
  unfold Apart
  rw [fr_nat H hA h hSr (o := o) (by omega), fr_nat H hA h hSr h2]
  omega

theorem fr_buf {o n : Nat} {r : BitVec 64 × Nat} (ho : o + n ≤ recFrame) (h0 : o < recFrame) (hr : BufOk own r) : Apart (fr m0 o) n r.1 r.2 := by
  have h1 := (buf_lent H h hSr hr).2.2.1
  have hb := H.sub (n := S) (Nat.le_refl _)
  have hr1 := H.rsp
  unfold Apart at h1 ⊢
  rw [hb] at h1
  rw [fr_nat H hA h hSr h0]
  omega

/-- **The entry of `group_positions` and of `groups`**: the result at the code offset `o`, the queries in a held buffer. -/
theorem positions_pre {o cut : Nat} {q : BitVec 64} {qs : List Nat} (ho : o + 24 + 48 ≤ recFrame) (hdi : reg m .rdi = fr m0 o) (hsi : (reg m .rsi).toNat = cut) (hc : cut < 64) (hdx : reg m .rdx = q)
    (hcx : (reg m .rcx).toNat = qs.length) (hq : UsizesAt m.dmem q qs) (hqb : BufOk own (q, 8 * qs.length)) : PositionsPre rt Sr σ' cut qs m := by
  obtain ⟨f1, f2, f3⟩ := fr_lent H hA h hSr ho
  obtain ⟨b1, b2, -, -⟩ := buf_lent H h hSr hqb
  have hl : Lent S Sr ps own m0 m [(fr m0 o, 24), (q, 8 * qs.length)] := fun r hr ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨f1, fun x hx ↦ ⟨(f3 x hx).1, (f3 x hx).2.1⟩⟩
    · exact ⟨b1, b2⟩
  refine ⟨h.rtPre H (by omega) hSr, h.rule H (by decide) (by omega), hc, hsi, hcx, fun he ↦ ?_, hdx ▸ hq, hdi ▸ f2, ?_⟩
  · subst he
    exact absurd hqb.2.2 (by simp)
  · rw [hdi, hdx]
    refine hl.regions H h (by omega) (by omega) hSr (fun r hr h0 ↦ ?_) (List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl
      · exact absurd h0 (Nat.succ_ne_zero 23)
      · exact absurd h0 (Nat.ne_of_gt hqb.2.2)
    · rw [List.mem_singleton] at hr
      subst hr
      exact fr_buf H hA h hSr (by omega) (by omega) hqb

/-- **The cut after a call that returns a new list of numbers** at the code offset `o`. -/
theorem list_back {o : Nat} {ns : List Nat} (ho : o + 24 + 48 ≤ recFrame) (hdi : reg m .rdi = fr m0 o) (hsp : rspOf m' = rspOf m + 8#64) (hp : ListPost rt Sr σ' ns m m') :
    ∃ (σ'' : RtState) (ptr : BitVec 64) (cap : Nat), CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ'' lines' ((ptr, 8 * cap) :: own) m' ∧
      FrSame m0 recFrame (recFrame + 8 + 8) [(o, o + 24)] m.dmem m'.dmem ∧ OwnSame ((ps, proverStateBytes) :: own) m.dmem m'.dmem ∧ VecUsizesAt m'.dmem (fr m0 o) ptr ns ∧ UsizeAt m'.dmem (fr m0 o) cap ∧
      (ptr, 8 * cap) ∉ own ∧ ∀ r, calleeSaved r = true → reg m' r = reg m r := by
  obtain ⟨f1, f2, f3⟩ := fr_lent H hA h hSr ho
  obtain ⟨σ'', ptr, cap, hR, hno, hsw, hfr, hv, hcap, hdf⟩ := hp
  rw [hdi] at hR hv hcap
  have hfr0 : recFrame = 7816 := rfl
  have hS : 48 ≤ S := by omega
  have hnr : ∀ {q}, InRange (fr m0 o) 24 q → ¬ RtMem σ' T lines' m.dmem q := fun hq ↦ (h.mine H hS (f3 _ hq).1).2.1
  have hnew : (ptr, 8 * cap) ∉ own := fun hx ↦ hfr.2.2 (h.own.live _ hx)
  refine ⟨σ'', ptr, cap, ?_, frSame_rt H hA h hSr hR fun i hi hx ↦ ⟨_, List.mem_singleton.mpr rfl, ?_⟩, ?_, hv, hcap, hnew, hR.1.1⟩
  · refine h.rtCall (old := []) (new := [(ptr, 8 * cap)]) H (by omega) hSr hR (rsp_ret h.rsp hsp) hdf hsw (fun _ hb ↦ absurd hb List.not_mem_nil) (fun q hq ↦ (f3 q hq).1) (fun q hq hx ↦ ?_) (fun _ hx ↦ hx.elim)
      (fun b hb ↦ .inr fun q hq ↦ ?_) (fun b hb ↦ (List.mem_cons.mp hb).elim (fun e ↦ .inr (e ▸ List.mem_singleton_self _)) fun hb ↦ .inl ⟨hb, List.not_mem_nil⟩) (List.nodup_cons.mpr ⟨hnew, own_nodup h.own h.la⟩)
    · exact absurd ((hno q hx).elim .inl fun hx ↦ .inr (.inl hx)) (hnr hq)
    · rw [List.mem_singleton] at hb
      subst hb
      have := (hfr.1.2.2 _ hq).1
      rw [eq_add_off] at this
      exact this.imp_right fun h ↦ h.imp_right False.elim
  · have e := fr_nat H hA h hSr (o := o) (by omega)
    have ei := H.slot_nat hA.wrap (F := recFrame) (by omega) hi
    rw [inRange_iff f1, e, ei] at hx
    simp only
    omega
  · refine ownSame_cons (fun b hb q hq ↦ ?_) (ownSame_rt H h (by omega) hSr hR (fun _ h ↦ h) fun b hb q hq hx ↦ h.own_stk H hb hq (f3 q hx).2.2)
    obtain rfl := List.mem_singleton.mp hb
    have hm : Mine S ps own m0 q := .inr (.inl hq)
    have hns : ¬ scratchRet m0 S q := fun hx ↦ H.stk_blocks hx ⟨_, List.mem_cons_self, hq⟩
    refine hR.2.2.2.1 q fun hx ↦ ?_
    rcases hx with hx | hx | hx | hx
    · exact (h.mine H hS hm).2.1 (.inl hx)
    · exact hns (stk_ret H (h.callee_ret H (by omega) hSr (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _))))
    · exact hns (f3 q hx).2.2
    · exact (h.mine H hS hm).2.1 (.inr (.inl hx))

/-- **The cut after `rows`**, its result at the code offset `256`. -/
theorem rows_back {N start n : Nat} {lane : Nat → Array K} {gs : List Nat} (hdi : reg m .rdi = fr m0 256) (hsp : rspOf m' = rspOf m + 8#64)
    (hp : RowsPostOff rt Sr σ' T pool wp cell { sc with lines := lines' } N start n lane gs m m') :
    ∃ (σ'' : RtState) (lines'' : Nat → BitVec 64 × Nat) (ptr : BitVec 64) (cap : Nat), CallKept rt S σ T pool wp tb cell sc recFrame blocks ps m0 σ'' lines'' ((ptr, 8 * cap) :: own) m' ∧
      FrSame m0 recFrame (recFrame + 8 + 8) [(256, 280)] m.dmem m'.dmem ∧ OwnSame ((ps, proverStateBytes) :: own) m.dmem m'.dmem ∧ VecKAt m'.dmem (fr m0 256) ptr (rowsOut N start n lane gs) ∧
      UsizeAt m'.dmem (fr m0 256) cap ∧ (ptr, 8 * cap) ∉ own ∧ ∀ r, calleeSaved r = true → reg m' r = reg m r := by
  obtain ⟨f1, f2, f3⟩ := fr_lent H hA h hSr (o := 256) (n := 24) (by decide)
  have hfr0 : recFrame = 7816 := rfl
  have hS : 48 ≤ S := by omega
  obtain ⟨σ'', lines'', ptr, cap, ⟨hD, hSv, hdf, hso⟩, hv, hcap, hfr, hoff⟩ := hp
  rw [hdi] at hso hv hcap
  have src : ∀ q, InRange ptr (8 * cap) q → RtMem σ' T lines' m.dmem q := fun q hq ↦ by
    have := (hfr.1.2.2 _ hq).1
    rw [eq_add_off] at this
    rcases this with hx | hx | hx
    · exact .inl hx
    · exact .inr (.inl hx)
    · exact hx
  have hso : SameOutside m.dmem m'.dmem fun q ↦ DispatchMem Sr σ' pool wp T { sc with lines := lines' } m q ∨ InRange (fr m0 256) 24 q := fun q hq ↦ hso q fun hx ↦ hq (by
    rcases hx with ⟨hx, -⟩ | hx | hx
    · exact .inl hx
    · exact .inr hx
    · exact .inl (rtMem_disp (src q hx)))
  have hnew : (ptr, 8 * cap) ∉ own := fun hb ↦ by
    rcases hfr.2.2 with hx | ⟨i, hi, hx⟩
    · exact hx (h.own.live _ hb)
    · exact h.offLines _ hb (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, hx.symm⟩)
  refine ⟨σ'', lines'', ptr, cap, ?_, frSame_disp H hA h hSr hso fun i hi hx ↦ ⟨_, List.mem_singleton.mpr rfl, ?_⟩, fun b hb q hq ↦ ?_, hv, hcap, hnew, hSv.1⟩
  · refine h.dispatch (old := []) (W := InRange (fr m0 256) 24) H (by omega) hSr hD (fun q hq hm ↦ hSv.2 q (fun hx ↦ hq (.inl hx)) hm) (fun _ hb ↦ absurd hb List.not_mem_nil) hso (fun q hq ↦ (f3 q hq).1)
      (rsp_ret h.rsp hsp) hdf (fun b hb ↦ ?_) (List.nodup_cons.mpr ⟨hnew, own_nodup h.own h.la⟩)
    rcases List.mem_cons.mp hb with rfl | hb
    · refine .inr ⟨hfr.2.1, fun q hq ↦ .inl (src q hq), fun hx ↦ ?_⟩
      obtain ⟨i, hi, he⟩ := List.mem_map.mp hx
      exact hoff i (List.mem_range.mp hi) he.symm
    · exact .inl ⟨hb, List.not_mem_nil⟩
  · have e := fr_nat H hA h hSr (o := 256) (by decide)
    have ei := H.slot_nat hA.wrap (F := recFrame) (by omega) hi
    rw [inRange_iff f1, e, ei] at hx
    simp only
    omega
  · have hm : Mine S ps own m0 q ∧ ¬ scratchRet m0 S q := by
      rcases List.mem_cons.mp hb with rfl | hb
      · exact ⟨.inr (.inl hq), fun hx ↦ H.stk_blocks hx ⟨_, List.mem_cons_self, hq⟩⟩
      · exact ⟨.inr (.inr ⟨b, hb, hq⟩), h.own_stk H hb hq⟩
    refine hso q fun hx ↦ hx.elim (mine_disp H h hS hm.1 fun hx ↦ hm.2 (H.stkR.mpr ?_)) fun hx ↦ hm.2 (f3 q hx).2.2
    have := (h.callee_stk H hSr).mp hx
    have := H.rsp
    omega

end

end

end ProverAsm.Whir.Rec.OpenFirst
