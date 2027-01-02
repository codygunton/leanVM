module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.FoldEnd
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.LastWalk
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Coefs
import ProverAsm.Model.KeccakGkr.Callees.Equiv
import ProverX64V3Clmul.Pool.FillEq.Task
import ProverAsm.Heavy

/-!
# The last row, in the standard basis (x86-64)

- `SpanSpec`: the drop of a `tracing` span that no subscriber took, as a premise; `LRun.span`: its call;
- `LastI`: the first `j` entries are in the block; `LastI.turn`, `LastI.loop`;
- `EndCut.last`: from `8188` to `RowCut` (`8263`), or to the refused allocation of the row's block.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Model.KeccakGkr.Stage (LayerState)
open ProverAsm.Model.KeccakGkr.Callees
open ProverAsm.Model.KeccakGkr.Layer (TailState)
open ProverAsm.Model.KeccakGkr.Clmul
open ProverX64V3Clmul.Field.Inv (invStack)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Protocol.Verifier LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Rows (lf LayerArgs)
open ToRound Round

set_option Elab.async false

@[expose] public section

/-- **The drop of a `tracing` span of no subscriber**: its first word is 2, and it is off the function's 40 bytes of stack. It writes only these. -/
def Round.SpanSpec [Host] : Prop := Spec (Kraken.label! Round.spanL) (fun m ↦ StackOk m 40 ∧ WordAt m.dmem (reg m .rdi) 8 2 ∧ NoWrap (reg m .rdi) 8 ∧ Apart (reg m .rdi) 8 (rspOf m - BitVec.ofNat 64 40) (40 + 8))
  fun m m' ↦ SameOutside m.dmem m'.dmem (scratch m 40) ∧ Kept m.dmem m'.dmem ∧ (∀ r, calleeSaved r = true → reg m' r = reg m r) ∧ m'.df = m.df

/-- **The first `j` entries of the last row are written** (`8229`). Conditions not shown together. -/
structure Round.LastI [Host] (rt : Runtime) (S : Nat) (a : LayerArgs) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs3) (h : Bool) (x : LayerState) (tw : TailStateW) (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (σ : RtState)
    (row : BitVec 64) (j : Nat) (m : MachineData) : Prop where
  pt : Base (a.call rt S m0) lines ((row, 38400) :: P.blocks a.claim.point.length) sp pf pv σ 16 m
  rest : RdRest a m0 P x tw.bound m
  src : Layer.RoundAdd.WordsAt m.dmem (half a h).1 4800 (tw.src.getD 0 zeroRow)
  ptr : FW m0 m 464 row.toNat
  done : ∀ u < j, ElemAt m.dmem (row + BitVec.ofNat 64 (24 * u)) (x.row.getD u 0)
  regs : reg m .rdi = BitVec.ofNat 64 j ∧ reg m .rcx = 24#64 ∧ reg m .rdx = 147456#64 ∧ reg m .rsi = 16#64 ∧ reg m .rax = P.toField + 16#64 ∧ reg m .r12 = 1600#64 ∧ reg m .r13 = (half a h).1

end

public section

section
variable [Host] {c : LCall} {lines : Nat → BitVec 64 × Nat} {bl : List Region} {sp' : Sponge} {pf' : List UInt8} {pv : VecHdr} {σc : RtState} {st : MachineState} {R : MachineState → Prop}

/-- **A call of the span's drop.** -/
theorem LRun.span (hspan : SpanSpec) (he : LEntry c) (h : LRun c lines bl sp' pf' pv σc st.data) (hr : rspOf st.data = c.l + 8#64) (hdf : st.data.df = false) (hpc : st.pc = Kraken.label! spanL)
    {o : Nat} (ho : o + 24 ≤ 74480) (hdi : reg st.data .rdi = lf c.m0 o) (hw : FW c.m0 st.data o 2)
    (cont : ∀ st', st'.pc = retOf st.data → (∀ r, calleeSaved r = true → reg st'.data r = reg st.data r) → LRun c lines bl sp' pf' pv σc st'.data →
      LSt c.dc 16 (Keep c σc st.data.dmem) [(0, 16)] st.data σc st'.data → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have hSi : Fits c 40 := Nat.le_trans (by decide) he.room
  obtain ⟨hrt, hcr, hSi'⟩ := h.callPre he hr hdf hSi
  have a1 := hrt.1.1
  have hcl : c.l.toNat + 74480 ≤ 2 ^ 64 := he.frameOk.1.frame_nw
  have hbo : (c.l + BitVec.ofNat 64 (o + 16)).toNat = c.l.toNat + (o + 16) := he.frameOk.1.base_add (o := o + 16) (show o + 16 < 74480 by omega)
  have hb8 : (c.l + BitVec.ofNat 64 8).toNat = c.l.toNat + 8 := he.frameOk.1.base_add (o := 8) (show 8 < 74480 by omega)
  have hsp : (rspOf st.data - BitVec.ofNat 64 40).toNat = (rspOf st.data).toNat - 40 := by
    rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [BitVec.toNat_ofNat]; omega), BitVec.toNat_ofNat]
  have hr8 : (rspOf st.data).toNat = c.l.toNat + 8 := by rw [hr]; exact hb8
  have hdiN : (reg st.data .rdi).toNat = c.l.toNat + (o + 16) := by rw [hdi, lf_eq]; exact hbo
  have hN : NoWrap (reg st.data .rdi) 8 := by unfold NoWrap; omega
  have hN2 : NoWrap (rspOf st.data - BitVec.ofNat 64 40) 48 := by unfold NoWrap; omega
  have hpre : StackOk st.data 40 ∧ WordAt st.data.dmem (reg st.data .rdi) 8 2 ∧ NoWrap (reg st.data .rdi) 8 ∧ Apart (reg st.data .rdi) 8 (rspOf st.data - BitVec.ofNat 64 40) (40 + 8) := by
    refine ⟨hrt.1, by rw [hdi]; exact hw, hN, apartB (a := (reg st.data .rdi, 8)) (b := (rspOf st.data - BitVec.ofNat 64 40, 48)) hN hN2 (Nat.succ_pos 7) (Nat.succ_pos 47) fun q h1 h2 ↦ ?_⟩
    obtain ⟨u, hu, rfl⟩ := eq_add_of_inRange h1
    obtain ⟨w, hw', e⟩ := eq_add_of_inRange h2
    have hu : u < 8 := hu
    have hw' : w < 48 := hw'
    have e : (reg st.data .rdi + BitVec.ofNat 64 u).toNat = (rspOf st.data - BitVec.ofNat 64 40 + BitVec.ofNat 64 w).toNat := congrArg BitVec.toNat e
    unfold NoWrap at hN hN2
    rw [NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega), NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)] at e
    omega
  refine Eventually.bind (Spec.apply hspan hpc hpre) fun st' ⟨h1, h2, hsame, hk', hsv, hdf'⟩ ↦ ?_
  have hk : ∀ q, scratch st.data 40 q → scratchRet c.m0 c.N q := fun q hq ↦ he.stk_ret (scratchRet_stk he.frameOk.1 hr hSi' (scratch_ret hq))
  have hF : Skip.Frame c.rt σc σc (scratch st.data 40) (fun _ ↦ False) st.data st'.data := by
    refine Skip.Frame.of_heap_writes h.frame.2.1 h.frame.2.2.1 h.frame.2.2.2.2.2.1 hk' hsame (fun q hq ho ↦ h.fix_off he (.inl (hk q hq)) (.inl ho)) (fun q hq ↦ h.stackMapped he (hk q hq))
      fun l hl i hi hq ↦ (h.got_off he hl hi).1 (hk _ hq)
  obtain ⟨a1, a2⟩ := h.after (D := fun _ ↦ False) (bl' := bl) he hr hdf hSi hF h2 (hdf'.trans hdf) (hsv .rbp rfl) (List.mem_singleton_self _) (fun q hq ↦ .inl hq) (fun _ hq ↦ hq.elim) (fun _ hq ↦ hq.elim)
    (fun _ hb ↦ .inl hb) (fun _ hb ↦ .inl hb) (fun b hb ↦ ⟨(h.blocks b hb).1, .inl hb⟩) h.blApart
  exact cont st' h1 (fun r hr ↦ hsv r hr) a1 (a2.sub fun q hq ↦ ⟨hq, id, id⟩)

end

namespace Round

theorem last_malloc_site : (8201, some "malloc@GOTPCREL") ∈ callsIn Rows.layerCode 0 Rows.layerCode.length := by heavy_decide
theorem last_malloc_null : ∃ lv, run Rows.layerCode jumpTargets [] 8202 (vS [] [] [(.rsp, .ptr 0 16), (.rax, .lit 0)] []) = some lv ∧ lv.all (fun lf ↦ deadLf [] lf || [toErr 10715 8].any (·.ok lf)) = true := ranOk_get (by heavy_decide)

/-- **`24` lookups give the entry**: `PolyEval` of its three words. -/
theorem last_entry (s : E) {r : WRow} {j : Nat} (hr : ∀ t < 3, r (1600 * t + j) < 2 ^ 64) :
    PolyEval.eval (PolyEval.new s (8 * 3)) (8 * 3) (fun t ↦ BitVec.ofNat 64 (r (1600 * t + j))) = ProverAsm.Model.KeccakGkr.Power.entryAt r keccakBits j s := by
  rw [ProverAsm.Model.KeccakGkr.Clmul.eval_eq, ← wordsAt_toNat]
  refine ProverAsm.Model.KeccakGkr.Power.wordsAt_congr (fun t ht ↦ ?_) s
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hr t ht)]
  show r (1600 * t + j) = r (t * 1600 + j)
  rw [Nat.mul_comm]

/-- The half's place in the scratch's first block. -/
theorem half_off {a : LayerArgs} (hz : a.table.2 = 7200 * nRows a) (h : Bool) : ∃ o, (half a h).1 = a.table.1 + BitVec.ofNat 64 o ∧ o + 8 * (half a h).2 ≤ 8 * a.table.2 := by
  cases h
  · exact ⟨0, (BitVec.add_zero _).symm, by simp only [half]; omega⟩
  · exact ⟨38400 * nRows a, rfl, by simp only [half]; omega⟩

section
variable [Host] {k S Sl : Nat} {rt : Runtime} {a : LayerArgs} {d j : Nat} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs3} {h : Bool} {x : LayerState} {base : PackState} {tw : TailStateW} {ts : TailState}
  {padsW : Array WRow} {pads : Array ProverAsm.Model.KeccakGkr.Layer.Row} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {row : BitVec 64} {st : MachineState}

theorem _root_.ProverX64V3Clmul.KeccakGkr.ProveLayer.RdRest.eff {bd : List E} {m m' : MachineData} (H : RdRest a m0 P x bd m) {W : List (Nat × Nat)} (E : Eff (a.call rt S m0) (allK a P) W m.dmem m'.dmem) (hW : offR restR W = true) : RdRest a m0 P x bd m' :=
  H.to (E.fr hW) (E.bls fun _ hb ↦ List.mem_append_left _ hb)

/-- **One entry more.** -/
theorem LastI.turn (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (hz : 4800 ≤ (half a h).2) (hx : ∀ j < 1600, ProverAsm.Model.KeccakGkr.Power.entryAt (tw.src.getD 0 zeroRow) keccakBits j x.s = x.row.getD j 0)
    (hj : j < 1600) (H : LastI rt S a m0 lines P h x tw sp pf pv σ row j st.data) (hpc : st.pc = Host.addrOf (k + 8229)) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + if j + 1 = 1600 then 8263 else 8229) ∧ LastI rt S a m0 lines P h x tw sp pf pv σ row (j + 1) st'.data) st := by
  obtain ⟨q1, q2, q3, q4, q5, q6, q7⟩ := H.regs
  have hT := H.rest.sizes.1
  obtain ⟨o, ho, hoz⟩ := half_off hT h
  have hb0 : (row, 38400) ∈ (row, 38400) :: P.blocks a.claim.point.length := List.mem_cons_self ..
  have hbF : (P.toField, 147456) ∈ (row, 38400) :: P.blocks a.claim.point.length := List.mem_cons_of_mem _ (by simp [Ptrs3.blocks, Ptrs2.blocks])
  have kT : KeptB (a.call rt S m0) ((row, 38400) :: P.blocks a.claim.point.length) (a.table.1, 8 * a.table.2) := .inr (scratch_rs (List.mem_cons_self ..))
  have kR : KeptB (a.call rt S m0) ((row, 38400) :: P.blocks a.claim.point.length) (row, 38400) := .inl hb0
  have hK : ∀ b ∈ allK a P, KeptB (a.call rt S m0) ((row, 38400) :: P.blocks a.claim.point.length) b := allK_kept fun b h ↦ List.mem_cons_of_mem _ h
  have rR := kR.sub he H.pt.run H.pt.rsp H.pt.df (o := 24 * j) (n := 24) (by decide) (by show 24 * j + 24 ≤ 38400; omega)
  have rT := kT.sub he H.pt.run H.pt.rsp H.pt.df (o := o + 8 * j) (n := 25608) (by decide) (by show o + 8 * j + 25608 ≤ 8 * a.table.2; omega)
  have hne : (row, 38400) ≠ (a.table.1, 8 * a.table.2) := fun e ↦ (H.pt.run.block_off he hb0 (inRange_of_lt row (show 0 < 38400 by decide))).2.2 ⟨_, scratch_rs (List.mem_cons_self ..), e ▸ inRange_of_lt row (show 0 < 38400 by decide)⟩
  have hnF : (row, 38400) ∉ P.blocks a.claim.point.length := (List.nodup_cons.mp (run_nodup H.pt.run)).1
  have hp0 : (half a h).1 + BitVec.ofNat 64 (8 * j) = a.table.1 + BitVec.ofNat 64 (o + 8 * j) := by rw [ho, Prove.add_add_ofNat]
  set pw := row + BitVec.ofNat 64 (24 * j) with hpw
  set pr := a.table.1 + BitVec.ofNat 64 (o + 8 * j) with hpr
  set env := sE st.data (a.call rt S m0) [] [(pw, 24)] [(pr, 25608), (P.toField, 147456)] (Host.addrOf (k + 0)).toBitVec with hEnv
  have g1 : env.base 1 = pw := Env.base_eq (n := 24) rfl
  have g2 : env.base 2 = pr := Env.base_eq (n := 25608) rfl
  have g3 : env.base 3 = P.toField := Env.base_eq (n := 147456) rfl
  have hv : ∀ t, 8 * t < 24 → (lwW t).eval env = BitVec.ofNat 64 (tw.src.getD 0 zeroRow (1600 * t + j)) := fun t ht ↦ by
    have hw := H.src.2 (1600 * t + j) (by omega)
    have hl := ProverX64V3Clmul.Pool.FillEq.WordAt.lt64 hw
    refine KeccakF.load_of_wordAt (word_kw ?_)
    rw [g2, nat64 hl, ← hp0, Prove.add_add_ofNat, show 8 * j + 12800 * t = 8 * (1600 * t + j) by omega]
    exact hw
  have hlt : ∀ t < 3, tw.src.getD 0 zeroRow (1600 * t + j) < 2 ^ 64 := fun t ht ↦ ProverX64V3Clmul.Pool.FillEq.WordAt.lt64 (H.src.2 (1600 * t + j) (by omega))
  have hev : EvalAt env.mem0 (env.base 3) x.s 24 := by rw [g3]; exact H.rest.field.toField
  obtain ⟨e, z0, z1, z2, he'⟩ := zS_val (w := lwW) (q := 3) hv (by decide) hev 24 (Nat.le_refl _)
  have he' : e = PolyEval.eval (PolyEval.new x.s (8 * 3)) (8 * 3) (fun t ↦ BitVec.ofNat 64 (tw.src.getD 0 zeroRow (1600 * t + j))) := he'
  rw [last_entry x.s hlt, hx j hj] at he'
  refine H.pt.walkS hp he hpc 0 (fx := []) (w := [(pw, 24)]) (r := [(pr, 25608), (P.toField, 147456)]) ldRun rfl ⟨rfl, rfl⟩ ⟨rfl, rfl, rfl, trivial⟩
    (fun b hb ↦ by obtain rfl := List.mem_singleton.mp hb; exact ⟨rR, fun q hq ↦ .inr ⟨_, hb0, sub_in (b := (row, 38400)) (show 24 * j + 24 ≤ 38400 by omega) hq⟩⟩) (fun b hb ↦ ?_) (List.pairwise_singleton ..) (fun b1 h1 b2 h2 ↦ ?_)
    ⟨q2, q3, q4, q5.trans ?_, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial (Cfg.allOf_of_forall fun p hp' ↦ ?_) fun T hT s1 W p1 L1 ↦ ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact rT
    · exact H.pt.run.block_reg he hbF
  · obtain rfl := List.mem_singleton.mp h1
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
    rcases h2 with rfl | rfl
    · exact kR.apartB he H.pt.run H.pt.rsp H.pt.df kT hne (Nat.succ_pos 23) (show 24 * j + 24 ≤ 38400 by omega) (Nat.succ_pos 25607) (show o + 8 * j + 25608 ≤ 8 * a.table.2 by omega)
    · have := kR.apartB he H.pt.run H.pt.rsp H.pt.df (.inl hbF) (fun e ↦ hnF (e ▸ by simp [Ptrs3.blocks, Ptrs2.blocks])) (o := 24 * j) (n := 24) (o' := 0) (n' := 147456) (by decide) (show 24 * j + 24 ≤ 38400 by omega) (by decide) (show 0 + 147456 ≤ 147456 by omega)
      rwa [show P.toField + BitVec.ofNat 64 0 = P.toField from BitVec.add_zero _] at this
  · show _ = env.base 3 + BitVec.ofInt 64 16
    rw [g3]; rfl
  · show (fL 464).eval env + (reg st.data .rdi + reg st.data .rdi * 2#64) * 8#64 = env.base 1 + BitVec.ofInt 64 0
    rw [show (fL 464).eval env = row from fl_eval64 (c := a.call rt S m0) H.ptr, q1, Round.tri_toNat, g1]
    exact (BitVec.add_zero _).symm
  · show reg st.data .r13 + reg st.data .rdi * BitVec.ofNat 64 8 = env.base 2 + BitVec.ofInt 64 0
    rw [q7, q1, ← BitVec.ofNat_mul, Nat.mul_comm j, hp0, g2]
    exact (BitVec.add_zero _).symm
  · obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hp'
    exact zI_lt (w := lwW) hv (by decide) (List.mem_range.mp hn)
  have tl : ∃ g, T = toLD g := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hT
    exact hT.elim (⟨_, ·⟩) (⟨_, ·⟩)
  obtain ⟨g, rfl⟩ := tl
  have hnK : (row, 38400) ∉ allK a P := fun hb ↦ by
    rcases List.mem_append.mp hb with hb | hb
    · exact hnF hb
    · exact (H.pt.run.block_off he hb0 (inRange_of_lt row (show 0 < 38400 by decide))).2.2 ⟨_, scratch_rs hb, inRange_of_lt row (show 0 < 38400 by decide)⟩
  have E1 : Eff (a.call rt S m0) (allK a P) [(0, 16), (11472, 11496)] st.data.dmem s1.data.dmem := walk_eff he H.pt.run L1 hK fun y hy ↦
    ⟨(row, 38400), kR, hnK, by rw [List.mem_singleton.mp hy]; exact fun q hq ↦ sub_in (b := (row, 38400)) (show 24 * j + 24 ≤ 38400 by omega) hq⟩
  have e1 : (Sym.bin .add .W64 (.reg .rdi) (.lit 1)).eval env = BitVec.ofNat 64 (j + 1) := by
    show reg st.data .rdi + BitVec.ofNat 64 1 = _
    rw [q1, ← BitVec.ofNat_add]
  have cg : decide (j + 1 = 1600) = g := by
    have := W.conds (.cmp .eq .W64 (.bin .add .W64 (.reg .rdi) (.lit 1)) (.lit 1600), g) (by simp [toLD])
    have : decide ((Sym.bin .add .W64 (.reg .rdi) (.lit 1)).eval env = BitVec.ofNat 64 1600) = g := this
    rwa [e1, decNat (by omega) (by decide)] at this
  have rest1 : RdRest a m0 P x tw.bound s1.data := H.rest.eff E1 (by decide)
  refine .done _ ⟨?_, p1, rest1, ⟨H.src.1, fun n hn ↦ wordSame (E1.blk (b := (a.table.1, 8 * a.table.2)) (by simp [allK])) (H.src.2 n hn) fun u hu ↦ ?_⟩, fwSame (E1.fr (R := [(464, 472)]) (by decide)) (by decide) H.ptr, fun u hu ↦ ?_,
    (W.regs (.rdi, .bin .add .W64 (.reg .rdi) (.lit 1)) (by simp [toLD])).trans e1, W.regs (.rcx, .lit 24) (by simp [toLD]), W.regs (.rdx, .lit 147456) (by simp [toLD]), W.regs (.rsi, .lit 16) (by simp [toLD]),
    (W.regs (.rax, .ptr 3 16) (by simp [toLD])).trans (by show env.base 3 + BitVec.ofInt 64 16 = _; rw [g3]; rfl), (W.keptS (by simp [toLD, keepRs])).trans q6, (W.keptS (by simp [toLD, keepRs])).trans q7⟩
  · rw [W.stop]
    cases g
    · rw [ite_eq_right (of_decide_eq_false cg)]; rfl
    · rw [ite_eq_left (of_decide_eq_true cg)]; rfl
  · rw [ho, Prove.add_add_ofNat, Prove.add_add_ofNat]
    exact inRange_of_lt _ (show _ < 8 * a.table.2 by omega)
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hu with h1 | rfl
    · refine elemSame (X := fun q ↦ InRange (row + BitVec.ofNat 64 (24 * u)) 24 q) (fun q hq ↦ (L1.keep q ⟨H.pt.run.blk_keep he hb0 (sub_in (b := (row, 38400)) (show 24 * u + 24 ≤ 38400 by omega) hq), id, fun ⟨b, hb, hq'⟩ ↦ ?_⟩).1) (H.done u h1) fun t ht ↦ inRange_of_lt _ ht
      obtain rfl := List.mem_singleton.mp hb
      obtain ⟨t, ht, rfl⟩ := eq_add_of_inRange hq
      obtain ⟨v, hv', ev⟩ := eq_add_of_inRange hq'
      have hw : row.toNat + 38400 ≤ 2 ^ 64 := KeptB.ok he H.pt.run kR
      have ev := congrArg BitVec.toNat ev
      rw [hpw, Prove.add_add_ofNat, Prove.add_add_ofNat, NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega), NativeRustcX64.Sym.toNat_add_ofNat _ _ (by omega)] at ev
      omega
    · have w : ∀ t < 3, WordAt s1.data.dmem (pw + BitVec.ofNat 64 (8 * t)) 8 ((zS 3 lwW t 24).eval env).toNat := fun t ht ↦ W.wordS (r := 1) (o := 8 * t) (v := zS 3 lwW t 24) (List.mem_map.mpr ⟨t, List.mem_range.mpr ht, rfl⟩) g1 rfl
      have w0 := w 0 (by decide); have w1 := w 1 (by decide); have w2 := w 2 (by decide)
      rw [z0, he'] at w0; rw [z1, he'] at w1; rw [z2, he'] at w2
      refine ⟨?_, word_kw w1, word_kw w2⟩
      have := word_kw w0
      rwa [show pw + BitVec.ofNat 64 (8 * 0) = pw from BitVec.add_zero _] at this

/-- **All entries.** -/
theorem LastI.loop (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (hz : 4800 ≤ (half a h).2) (hx : ∀ j < 1600, ProverAsm.Model.KeccakGkr.Power.entryAt (tw.src.getD 0 zeroRow) keccakBits j x.s = x.row.getD j 0) :
    ∀ (N j : Nat) (st : MachineState), 1600 - j = N → j < 1600 → LastI rt S a m0 lines P h x tw sp pf pv σ row j st.data → st.pc = Host.addrOf (k + 8229) →
      Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 8263) ∧ LastI rt S a m0 lines P h x tw sp pf pv σ row 1600 st'.data) st := by
  intro N
  induction N with
  | zero => intro j st hN hj; omega
  | succ N ih =>
    intro j st hN hj H hpc
    refine (H.turn hp he hz hx hj hpc).bind fun s1 ⟨g1, H1⟩ ↦ ?_
    by_cases hc : j + 1 = 1600
    · rw [ite_eq_left hc] at g1
      rw [hc] at H1
      exact .done _ ⟨g1, H1⟩
    · rw [ite_eq_right hc] at g1
      exact ih (j + 1) s1 (by omega) (by omega) H1 g1

/-- **The span's drop**, to the call of `malloc` (`8202`). -/
theorem EndCut.drop (hspan : SpanSpec) (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (h48 : 4800 ≤ (half a h).2) (hhalf : (half a h).2 < 2 ^ 64) (H : EndCut rt S a d m0 lines P h x base tw ts padsW pads sp pf pv σ st.data)
    (hpc : st.pc = Host.addrOf (k + 8188)) :
    Eventually (step1 Host.exe) (fun s3 ↦ AtCall k (a.call rt S m0) lines (P.blocks a.claim.point.length) sp pf pv σ "malloc" 8202 s3 ∧ Eff (a.call rt S m0) (allK a P) [(0, 16), (11472, 11512)] st.data.dmem s3.data.dmem ∧
      reg s3.data .rdi = 38400#64 ∧ reg s3.data .r13 = (half a h).1) st := by
  have no : ∀ {α : Prop} {b : Region}, b ∈ ([] : List Region) → α := fun h ↦ absurd h List.not_mem_nil
  have hK0 : ∀ b ∈ allK a P, KeptB (a.call rt S m0) (P.blocks a.claim.point.length) b := allK_kept fun _ h ↦ h
  -- The span.
  refine H.pt.walkS hp he hpc 8199 (fx := []) (w := []) (r := []) laRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ no h) (fun _ h ↦ no h) .nil (fun _ h ↦ no h) trivial trivial trivial trivial
    ⟨align32 he (by decide) (by decide), align32 he (by decide) (by decide), trivial⟩ fun T hT s1 W1 p1 L1 ↦ ?_
  simp only [toLA, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl
  · have hc : (decide (reg st.data .rdx < BitVec.ofNat 64 4799) || decide (reg st.data .rdx = BitVec.ofNat 64 4799)) = true := W1.conds _ (List.mem_singleton_self _)
    rw [H.rdx, decNatLt hhalf (by decide), decNat hhalf (by decide), Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hc
    omega
  have E1 : Eff (a.call rt S m0) (allK a P) [(0, 16), (11472, 11512)] st.data.dmem s1.data.dmem := walk_eff he H.pt.run L1 hK0 fun _ h ↦ no h
  have w1 : FW m0 s1.data 11456 2 := fw_of (c := a.call rt S m0) (o := 11456) (W1.wordS (r := 0) (o := 11472) (v := fL 1784) (by simp) rfl (y := 2#64) (fl_eval (c := a.call rt S m0) H.rest.span))
  have A1 : AtCall k (a.call rt S m0) lines _ sp pf pv σ spanL 8199 s1 := ⟨p1, W1.stop.1, W1.stop.2⟩
  refine LRun.span hspan he p1.run p1.rsp p1.df A1.pc (o := 11456) (by decide) ((W1.regs (.rdi, .ptr 0 11472) (by simp)).trans ((ev_ptr0 (c := a.call rt S m0) 11472).trans (lf_eq (a.call rt S m0) 11456).symm)) w1 fun s2 h1 h2 h3 L2 ↦ ?_
  have L2' : LSt (a.call rt S m0).dc 16 (KeepBut (a.call rt S m0) σ s1.data.dmem (fun _ ↦ False) fun _ ↦ False) _ s1.data σ s2.data := L2.sub fun q hq ↦ hq.1
  have A2 := A1.back he h1 h2 L2' (fun _ hq ↦ hq.elim False.elim False.elim) h3
  have E2 : Eff (a.call rt S m0) (allK a P) [(0, 16), (11472, 11512)] st.data.dmem s2.data.dmem := E1.trans ((L2.eff fun b hb q hq ↦ (hK0 b hb).keep he p1.run hq).mono (fun _ h ↦ h) (by decide))
  -- The row's block.
  refine A2.toBase.walkS hp he A2.pc 8202 (fx := [.got "malloc"]) (w := []) (r := []) lbRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ no h) (fun _ h ↦ no h) .nil (fun _ h ↦ no h) trivial trivial trivial trivial trivial fun T hT s3 W3 p3 L3 ↦ ?_
  obtain rfl := List.mem_singleton.mp hT
  have E3 : Eff (a.call rt S m0) (allK a P) [(0, 16), (11472, 11512)] st.data.dmem s3.data.dmem := E2.trans ((walk_eff he A2.run L3 hK0 fun _ h ↦ no h).mono (fun _ h ↦ h) (by decide))
  have r13 : reg s3.data .r13 = (half a h).1 := (W3.regs (.r13, fL 584) (by simp [toLB])).trans (fl_eval64 (c := a.call rt S m0) (fwSame (E2.fr (R := [(584, 592)]) (by decide)) (by decide) H.dst))
  exact .done _ ⟨⟨p3, W3.stop.1, W3.stop.2⟩, E3, W3.regs (.rdi, .lit 38400) (by simp [toLB]), r13⟩

/-- **The last row in the standard basis**: from the last round's end to `RowCut`, or to a refused allocation. -/
theorem EndCut.last (L : Lib (a.call rt S m0) Sl) (hspan : SpanSpec) (hp : NativeRustcX64.Placed ProverProveLayer.code k) (he : LEntry (a.call rt S m0)) (H : EndCut rt S a d m0 lines P h x base tw ts padsW pads sp pf pv σ st.data) (hpc : st.pc = Host.addrOf (k + 8188)) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ st'.pc = Host.addrOf (k + 8263) ∧ ∃ σ' row, RowCut rt S a d m0 lines P row x sp pf pv σ' st'.data) st := by
  have no : ∀ {α : Prop} {b : Region}, b ∈ ([] : List Region) → α := fun h ↦ absurd h List.not_mem_nil
  have hK0 : ∀ b ∈ allK a P, KeptB (a.call rt S m0) (P.blocks a.claim.point.length) b := allK_kept fun _ h ↦ h
  have hz := H.rest.sizes
  -- The table has one row.
  have hL := H.model.inv.layout
  rw [H.model.inv.rest, H.model.rest, List.length_drop, ← H.model.rep.1.bound, ← H.model.rep.1.layout, H.bound, List.length_nil, Nat.sub_self, Nat.add_zero] at hL
  have hms : tw.layout.m * tw.layout.segments = 1 := hL.total
  have hm1 : tw.layout.m = 1 := Nat.eq_one_of_mul_eq_one_right hms
  obtain ⟨hl1, hs1⟩ := hL.one hm1
  have h48 : 4800 ≤ (half a h).2 := by have := H.table.room; rw [hms] at this; omega
  have hhalf : (half a h).2 < 2 ^ 64 := by
    have h1 : a.table.1.toNat + 8 * a.table.2 ≤ 2 ^ 64 := (he.rsOk (a.table.1, 8 * a.table.2) (scratch_rs (List.mem_cons_self ..))).1
    obtain ⟨o, -, ho⟩ := half_off hz.1 h
    omega
  have hsrc : Layer.RoundAdd.WordsAt st.data.dmem (half a h).1 4800 (tw.src.getD 0 zeroRow) := by
    have := H.table.rows 0 (by show 0 < tw.layout.segments * tw.layout.live; rw [hl1, hs1]; decide)
    rwa [show (half a h).1 + BitVec.ofNat 64 (38400 * 0) = (half a h).1 from BitVec.add_zero _] at this
  refine bindR ((H.drop hspan hp he h48 hhalf hpc).mono fun _ h ↦ .inl h) fun s3 ⟨A3, E3, rdi3, r13⟩ _ ↦ ?_
  refine A3.malloc L hp he (.refl _) (i := 8201) (n := 38400) (by rw [rdi3]; rfl) (by decide) last_malloc_site (e := 10715) (v := 8) (by decide)
    last_malloc_null fun s4 σ4 A4 hne K4 _ _ re4 ↦ ?_
  set row := reg s4.data .rax with hrow
  have E4 : Eff (a.call rt S m0) (allK a P) [(0, 16), (11472, 11512)] st.data.dmem s4.data.dmem := E3.trans ((K4.lst.eff fun b hb q hq ↦ ⟨(hK0 b hb).keep he A3.run hq, id, id⟩).mono (fun _ h ↦ h) (by decide))
  have rest4 : RdRest a m0 P x tw.bound s4.data := H.rest.eff E4 (by decide)
  have hK4 : ∀ b ∈ allK a P, KeptB (a.call rt S m0) ((row, 38400) :: P.blocks a.claim.point.length) b := allK_kept fun b h ↦ List.mem_cons_of_mem _ h
  have hbF : (P.toField, 147456) ∈ (row, 38400) :: P.blocks a.claim.point.length := List.mem_cons_of_mem _ (by simp [Ptrs3.blocks, Ptrs2.blocks])
  refine A4.toBase.walkS hp he A4.pc 0 (fx := []) (w := []) (r := [(P.toField, 147456)]) lcRun rfl ⟨rfl, rfl⟩ ⟨rfl, trivial⟩ (fun _ h ↦ no h) (fun b h ↦ List.mem_singleton.mp h ▸ A4.run.block_reg he hbF) .nil (fun _ h ↦ no h) trivial trivial trivial
    ⟨kn_fr (c := a.call rt S m0) (o := 1584) (v := (Sym.ptr 1 0).eval _) (by rw [show (Sym.ptr 1 0).eval (sE s4.data (a.call rt S m0) [] [] [(P.toField, 147456)] (Host.addrOf (k + 0)).toBitVec) = P.toField from (BitVec.add_zero _).trans (Env.base_eq (n := 147456) rfl)]; exact rest4.words3.toField.2),
      kn_fr (c := a.call rt S m0) (o := 1592) (v := 24#64) rest4.field.nToField, trivial⟩ trivial fun T hT s5 W5 p5 L5 ↦ ?_
  simp only [toLC, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with rfl | rfl
  · have hc : decide (reg s4.data .rax &&& reg s4.data .rax = BitVec.ofNat 64 0) = true := W5.conds _ (List.mem_singleton_self _)
    rw [BitVec.and_self, decide_eq_true_eq] at hc
    exact absurd hc hne
  have E5 : Eff (a.call rt S m0) (allK a P) [(0, 16), (480, 488), (11472, 11512)] st.data.dmem s5.data.dmem := (E4.mono (fun _ h ↦ h) (by decide)).trans ((walk_eff he A4.run L5 hK4 fun _ h ↦ no h).mono (fun _ h ↦ h) (by decide))
  have rest5 : RdRest a m0 P x tw.bound s5.data := H.rest.eff E5 (by decide)
  have I0 : LastI rt S a m0 lines P h x tw sp pf pv σ4 row 0 s5.data := by
    refine ⟨p5, rest5, ⟨hsrc.1, fun n hn ↦ wordSame (E5.blk (b := (a.table.1, 8 * a.table.2)) (by simp [allK])) (hsrc.2 n hn) fun u hu ↦ ?_⟩, fw_of (c := a.call rt S m0) (o := 464) (W5.wordS (r := 0) (o := 480) (v := .reg .rax) (by simp) rfl rfl),
      fun _ h ↦ absurd h (Nat.not_lt_zero _), W5.regs (.rdi, .lit 0) (by simp), W5.regs (.rcx, .lit 24) (by simp), W5.regs (.rdx, .lit 147456) (by simp), W5.regs (.rsi, .lit 16) (by simp), (W5.regs (.rax, .ptr 1 16) (by simp)).trans ?_,
      (W5.regs (.r12, fL 320) (by simp)).trans (fl_eval (c := a.call rt S m0) rest4.words0.nWeights), (W5.keptS (by simp [keepRs])).trans ((K4.regs .r13 rfl).trans r13)⟩
    · obtain ⟨o, ho, hoz⟩ := half_off hz.1 h
      rw [ho, Prove.add_add_ofNat, Prove.add_add_ofNat]
      exact inRange_of_lt _ (show _ < 8 * a.table.2 by omega)
    · show Env.base _ 1 + BitVec.ofInt 64 16 = _
      rw [Env.base_eq (b := P.toField) (n := 147456) rfl]; rfl
  refine (I0.loop hp he h48 (fun j hj ↦ H.model.toRdCore.last rfl hj) _ 0 s5 rfl (by decide) W5.stop).mono fun s6 ⟨g6, I6⟩ ↦ .inl ⟨g6, σ4, row, ?_⟩
  have hB : Base (a.call rt S m0) lines (P.blocks a.claim.point.length ++ [(row, 38400)]) sp pf pv σ4 16 s6.data :=
    ⟨I6.pt.rsp, I6.pt.rbp, I6.pt.df, I6.pt.saved, I6.pt.run.perm (List.perm_append_singleton _ _).symm⟩
  exact ⟨hB.body, I6.regs.2.2.2.2.2.1, I6.rest.words0, I6.rest.words3, I6.rest.words4, I6.rest.kappa, I6.ptr, I6.done, H.model.drive⟩

end

end Round

end

#guard_axioms Round.EndCut.last

end ProverX64V3Clmul.KeccakGkr.ProveLayer
