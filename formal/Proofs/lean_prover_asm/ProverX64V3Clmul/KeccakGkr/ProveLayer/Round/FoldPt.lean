module

public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.FoldEq
public import ProverX64V3Clmul.KeccakGkr.ProveLayer.Round.Coefs
import ProverX64V3Clmul.Pool.FillEq.Task
import ProverAsm.Heavy

/-!
# A fold of the table, the weights of its tasks (x86-64)

`FoldB.point`: from `.L624` (`6888`) over the write's environment, the number of rows of a task, and the call of `eq_table` on the point after the next round, without its first coordinate where a task has four rows, to `FoldC` (`6930`), or to a
refused allocation.
-/

namespace ProverX64V3Clmul.KeccakGkr.ProveLayer.Round

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions)
open ProverAsm.Model.KeccakGkr.Stage (LayerState packLog)
open ProverAsm.Model.KeccakGkr.Callees
open ProverAsm.Model.KeccakGkr.Layer (TailState LayoutOK)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt)
open ProverX64V3Clmul.Mle.EqTab (frameSize)
open ProverX64V3Clmul.Mle.FillTab (stackFor)
open ToRound
open ProverX64V3Clmul.KeccakGkr.ProverProveLayer
open LeanVM.Parameters LeanVM.Protocol.Compile LeanVM.Prover LeanVM.Prover.KeccakGkr
open ProverX64V3Clmul.KeccakGkr.Rows (lf LayerArgs)

set_option Elab.async false

@[expose] public section

/-- A task has less than four rows. -/
abbrev ltC : SBool := .cmp .ult .W64 (fL 1504) (.lit 4)

/-- At the call of `eq_table`, `b` where a task has less than four rows. -/
def toFP (b : Bool) : To where
  stop := .call Field.MultilinearEqTable.entryLabel 6930
  rsp := 8
  regs := [(.rdi, .ptr 0 1024), (.rsi, if b then fL 256 else .bin .add .W64 (fL 256) (.lit 24)), (.rdx, if b then fL 96 else .bin .sub .W64 (fL 96) (.lit 1)), (.rbx, fL 1504), (.r12, fL 160), (.r15, fL 584)]
  words := [(0, 1472, .ite ltC (fL 1504) (.lit 4)), (0, 1736, fL 1512), (0, 1728, fL 1504), (0, 1744, fL 1520), (0, 1320, .reg .r13), (0, 1312, fL 160), (0, 1304, fL 64), (0, 1296, fL 656), (0, 1288, fL 848),
    (0, 1280, .ptr 0 1752), (0, 1272, .ptr 0 1544), (0, 1264, .ptr 0 1520)]
  fr := [(1264, 1328), (1472, 1480), (1728, 1752)]
  conds := [(ltC, b)]

/-- That place, and the panic of an empty point. -/
def toFPs : List To := [toFP true, toFP false, { stop := .at 10261, conds := [(.or (.cmp .ult .W64 (fL 152) (fL 384)) (.cmp .eq .W64 (fL 152) (fL 384)), true), (ltC, false)], fr := [(1264, 1328), (1472, 1480), (1728, 1752)] }]

/-- The point of the tasks' weights. -/
def taskPt (a : LayerArgs) (i : Nat) (tw : TailStateW) (ch : E) : List E := if min (nextL tw.layout (tw.bound ++ [ch])).m 4 = 4 then (a.claim.point.drop (i + 2)).drop 1 else a.claim.point.drop (i + 2)

/-- **The weights of the tasks are made** (`6930`): the block `eb`, its `Vec` at `1008`; the write's environment from `1248`; the layout of the new table from `1712`. Conditions not shown together. -/
structure FoldC [Host] (rt : Runtime) (S : Nat) (a : LayerArgs) (i : Nat) (m0 : MachineData) (lines : Nat → BitVec 64 × Nat) (P : Ptrs3) (h : Bool) (x : LayerState) (ch : E) (tw : TailStateW) (padsW : Array WRow) (sp : Sponge)
    (pf : List UInt8) (pv : VecHdr) (σ : RtState) (pw eb : BitVec 64) (m : MachineData) : Prop where
  pt : Base (a.call rt S m0) lines ((eb, 24 * 2 ^ (taskPt a i tw ch).length) :: (pw, 24 * 2 ^ (tw.bound.length + 1)) :: P.blocks a.claim.point.length) sp pf pv σ 16 m
  keep : FoldKeep a i m0 P h x ch tw padsW m
  vec : FW m0 m 1528 (2 ^ (tw.bound.length + 1)) ∧ FW m0 m 1536 pw.toNat ∧ FW m0 m 1544 (2 ^ (tw.bound.length + 1))
  eqw : ∀ b < 2 ^ (tw.bound.length + 1), ∀ k < 3, WordAt m.dmem (pw + BitVec.ofNat 64 (24 * b + 8 * k)) 8 (toPolyWords (basisAt x.s) ((eqTable (tw.bound ++ [ch])).getD b 0) k)
  task : FW m0 m 1456 (min (nextL tw.layout (tw.bound ++ [ch])).m 4)
  dst : FW m0 m 1712 (nextL tw.layout (tw.bound ++ [ch])).m ∧ FW m0 m 1720 (nextL tw.layout (tw.bound ++ [ch])).live ∧ FW m0 m 1728 (nextL tw.layout (tw.bound ++ [ch])).segments
  env : FW m0 m 1248 (lf m0 1504).toNat ∧ FW m0 m 1256 (lf m0 1528).toNat ∧ FW m0 m 1264 (lf m0 1736).toNat ∧ FW m0 m 1272 (half a h).1.toNat ∧ FW m0 m 1280 (half a h).2 ∧ FW m0 m 1288 a.pads.1.toNat ∧ FW m0 m 1296 9600 ∧
    FW m0 m 1304 (lf m0 1552).toNat
  eq : FW m0 m 1008 (2 ^ (taskPt a i tw ch).length) ∧ FW m0 m 1016 eb.toNat ∧ FW m0 m 1024 (2 ^ (taskPt a i tw ch).length)
  eqs : ∀ b < 2 ^ (taskPt a i tw ch).length, ElemAt m.dmem (eb + BitVec.ofNat 64 (24 * b)) ((passEq (nextL tw.layout (tw.bound ++ [ch])) (a.claim.point.drop (i + 2))).getD b 0)

end

public section

theorem fold_eq2_site : (6929, some Field.MultilinearEqTable.entryLabel) ∈ callsIn Rows.layerCode 0 Rows.layerCode.length := by heavy_decide

theorem fpRun : ∃ lv, run code jumpTargets [10261] 6888 (sS [] [] [] [] [] [] [] [] []) = some lv ∧ lv.all (fun lf ↦ toFPs.any (·.ok lf)) = true := ranOk_get (by heavy_decide)

/-- **The layout of the fold**: the rounds after the next one are its rows. -/
theorem RdCore.foldLay {a : LayerArgs} {i : Nat} {x : LayerState} {base : PackState} {tw : TailStateW} {ts : TailState} {padsW : Array WRow} {pads : Array ProverAsm.Model.KeccakGkr.Layer.Row} (h : RdCore a i x base tw ts padsW pads)
    (hi : i < a.claim.point.length) (ch : E) : LayoutOK (nextL tw.layout (tw.bound ++ [ch])) (a.claim.point.length - (i + 1)) := by
  have hL := h.inv.layout
  rw [h.inv.rest, h.rest, List.length_drop, ← h.rep.1.bound, ← h.rep.1.layout] at hL
  refine (total_next (bd := tw.bound ++ [ch]) (k := a.claim.point.length - (i + 1)) ?_).2
  rw [List.length_append, List.length_singleton]
  rwa [show a.claim.point.length - (i + 1) + (tw.bound.length + 1) = a.claim.point.length - i + tw.bound.length by omega]

section
variable [Host] {k S Sl Sc : Nat} {rt : Runtime} {a : LayerArgs} {d i : Nat} {m0 : MachineData} {lines : Nat → BitVec 64 × Nat} {P : Ptrs3} {h : Bool} {x : LayerState} {ch : E} {base : PackState} {tw : TailStateW} {ts : TailState}
  {padsW : Array WRow} {pads : Array ProverAsm.Model.KeccakGkr.Layer.Row} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {pw : BitVec 64} {st : MachineState}

/-- **The weights of the tasks.** -/
theorem FoldB.point (heq : EqTableAbort rt Sc (a.call rt S m0).X) (hSc : 160 ≤ Sc) (hSe : ∀ j < 59, Fits (a.call rt S m0) (frameSize + stackFor j Sc)) (hp : NativeRustcX64.Placed ProverProveLayer.code k)
    (he : LEntry (a.call rt S m0)) (hi : i < a.claim.point.length) (hs : ShortIn a) (hc : RdCore a i x base tw ts padsW pads) (hr : 4 ≤ i) (H : FoldB rt S a i m0 lines P h x ch tw padsW sp pf pv σ pw st.data) (hpc : st.pc = Host.addrOf (k + 6888)) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ st'.pc = Host.addrOf (k + 6930) ∧ (∃ lines' σ' eb, FoldC rt S a i m0 lines' P h x ch tw padsW sp pf pv σ' pw eb st'.data) ∧
      reg st'.data .rbx = BitVec.ofNat 64 (nextL tw.layout (tw.bound ++ [ch])).m ∧ reg st'.data .r12 = 9600#64 ∧ reg st'.data .r15 = (half a (!h)).1) st := by
  obtain ⟨pt, K0, ⟨v1, v2, v3⟩, hW, r13⟩ := H
  set D := nextL tw.layout (tw.bound ++ [ch]) with hD
  set N := 2 ^ (tw.bound.length + 1) with hN
  have hlen := hs.point
  have hlay := hc.foldLay hi ch
  rw [← hD] at hlay
  have htot := hlay.total
  have hseg : 1 ≤ D.segments := by rcases hlay.segs with h | h <;> omega
  have hm : D.m ≤ 2 ^ (a.claim.point.length - (i + 1)) := by rw [← htot]; exact Nat.le_mul_of_pos_right _ hseg
  have hm64 : 2 ^ (a.claim.point.length - (i + 1)) ≤ 2 ^ 59 := Nat.pow_le_pow_right (by decide) (by omega)
  -- Four rows: two rounds are left after the next one.
  have h4 : 4 ≤ D.m → i + 3 ≤ a.claim.point.length := fun h ↦ by
    by_contra hcn
    have : 2 ^ (a.claim.point.length - (i + 1)) ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hN' := he.point_lt
  have hN' : 24 * a.claim.point.length ≤ 2 ^ 64 := hN'
  refine pt.walkS hp he hpc 6930 (w := []) (r := []) fpRun rfl ⟨rfl, rfl⟩ trivial (fun _ h ↦ absurd h List.not_mem_nil) (fun _ h ↦ absurd h List.not_mem_nil) .nil
    (fun _ h ↦ absurd h List.not_mem_nil) trivial trivial trivial trivial trivial fun T hT s1 W p1 L1 ↦ ?_
  set env := sE st.data (a.call rt S m0) [] [] [] (Host.addrOf (k + 6930)).toBitVec with hEnv
  have T0 := K0.held.table
  have lt : ∀ {o v : Nat}, FW m0 st.data o v → v < 2 ^ 64 := fun h ↦ ProverX64V3Clmul.Pool.FillEq.WordAt.lt64 h
  have fl : ∀ {o v : Nat}, FW m0 st.data o v → (fL o).eval env = BitVec.ofNat 64 v := fun h ↦ fl_eval (c := a.call rt S m0) h
  have n1 : FW m0 st.data 1504 D.m := K0.next.1
  have hcond : ltC.eval env = decide (D.m < 4) := by
    show decide ((fL 1504).eval env < BitVec.ofNat 64 4) = _
    rw [fl n1]
    refine decide_eq_decide.mpr ?_
    rw [BitVec.lt_def, nat64 (by omega), nat64 (by omega)]
  have main : ∀ b : Bool, T = toFP b → Eventually (step1 Host.exe) (OutL k st fun st' ↦ st'.pc = Host.addrOf (k + 6930) ∧ (∃ lines' σ' eb, FoldC rt S a i m0 lines' P h x ch tw padsW sp pf pv σ' pw eb st'.data) ∧
      reg st'.data .rbx = BitVec.ofNat 64 (nextL tw.layout (tw.bound ++ [ch])).m ∧ reg st'.data .r12 = 9600#64 ∧ reg st'.data .r15 = (half a (!h)).1) s1 := by
    rintro b rfl
    have hb : b = decide (D.m < 4) := (W.conds (ltC, b) (by simp [toFP])).symm.trans hcond
    have hkb : ∀ q ∈ (pw, 24 * N) :: allK a P, KeptB (a.call rt S m0) ((pw, 24 * N) :: P.blocks a.claim.point.length) q := zK_kept
    have E1 : Eff (a.call rt S m0) ((pw, 24 * N) :: allK a P) [(0, 16), (1264, 1328), (1472, 1480), (1728, 1752)] st.data.dmem s1.data.dmem := walk_eff he pt.run L1 hkb fun _ h ↦ absurd h List.not_mem_nil
    have A1 : AtCall k (a.call rt S m0) lines _ sp pf pv σ Field.MultilinearEqTable.entryLabel 6930 s1 := ⟨p1, W.stop.1, W.stop.2⟩
    -- The point's part.
    have hx : (taskPt a i tw ch).length = if b = true then a.claim.point.length - (i + 2) else a.claim.point.length - (i + 3) := by
      unfold taskPt
      rw [← hD, hb]
      by_cases h : D.m < 4
      · rw [ite_eq_right (by omega), ite_eq_left (decide_eq_true h), List.length_drop]
      · rw [ite_eq_left (by omega), ite_eq_right (by simpa using h), List.length_drop, List.length_drop]; omega
    have hdx : reg s1.data .rdx = BitVec.ofNat 64 (taskPt a i tw ch).length := by
      refine (W.regs (.rdx, if b then fL 96 else .bin .sub .W64 (fL 96) (.lit 1)) (by simp [toFP])).trans ?_
      rw [hx]
      cases b
      · have := h4 (by have := of_decide_eq_false hb.symm; omega)
        show (fL 96).eval env - BitVec.ofNat 64 1 = BitVec.ofNat 64 (a.claim.point.length - (i + 3))
        rw [fl K0.point.1]
        apply BitVec.eq_of_toNat_eq
        rw [NativeRustcX64.Sym.toNat_sub_of_le _ _ (by rw [nat64 (by omega), nat64 (by omega)]; omega), nat64 (by omega), nat64 (by omega), nat64 (by omega)]
        omega
      · exact fl K0.point.1
    have hdrop : ∀ j (hj : j < (taskPt a i tw ch).length), ∃ (hj' : (if b = true then i + 2 else i + 3) + j < a.claim.point.length), (taskPt a i tw ch)[j] = a.claim.point[(if b = true then i + 2 else i + 3) + j] := fun j hj ↦ by
      have hj0 := hj
      rw [hx] at hj0
      have h1 : (if b = true then i + 2 else i + 3) + j < a.claim.point.length := by cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] at hj0 ⊢ <;> omega
      refine ⟨h1, ?_⟩
      have e : taskPt a i tw ch = a.claim.point.drop (if b = true then i + 2 else i + 3) := by
        unfold taskPt
        rw [← hD, hb]
        by_cases h : D.m < 4
        · rw [ite_eq_right (by omega), ite_eq_left (decide_eq_true h)]
        · rw [ite_eq_left (by omega), ite_eq_right (by simpa using h), List.drop_drop]
      simp only [e, List.getElem_drop]
    have hsi : 0 < (taskPt a i tw ch).length → reg s1.data .rsi = a.pb.1 + BitVec.ofNat 64 (24 * (if b = true then i + 2 else i + 3)) := fun hpos ↦ by
      obtain ⟨h1, -⟩ := hdrop 0 hpos
      refine (W.regs (.rsi, if b then fL 256 else .bin .add .W64 (fL 256) (.lit 24)) (by simp [toFP])).trans ?_
      have h2 : (fL 256).eval env = a.pb.1 + BitVec.ofNat 64 (24 * (i + 2)) := fl_eval64 (c := a.call rt S m0) (K0.point.2 (by cases b <;> simp only [Bool.false_eq_true, ite_true, ite_false] at h1 <;> omega))
      cases b
      · show (fL 256).eval env + BitVec.ofNat 64 24 = a.pb.1 + BitVec.ofNat 64 (24 * (i + 3))
        rw [h2, Prove.add_add_ofNat]; exact congrArg (fun z ↦ a.pb.1 + BitVec.ofNat 64 z) (by omega)
      · exact h2
    obtain ⟨-, c2, c3, c4⟩ := p1.run.claim_vec he (b := a.pb) (xs := a.claim.point) (.inl ⟨rfl, rfl⟩)
    have c2' : a.pb.1.toNat + 24 * a.claim.point.length ≤ 2 ^ 64 := c2
    have hle : (taskPt a i tw ch).length < 59 := by rw [hx]; split <;> omega
    have hsub : ∀ q, InRange (reg s1.data .rsi) (24 * (taskPt a i tw ch).length) q → ClB (a.call rt S m0) q := fun q hq ↦ by
      have hpos : 0 < (taskPt a i tw ch).length := by
        obtain ⟨t, ht, -⟩ := eq_add_of_inRange hq; omega
      rw [hsi hpos] at hq
      obtain ⟨h1, -⟩ := hdrop ((taskPt a i tw ch).length - 1) (by omega)
      exact c4 q (sub_in (b := (a.pb.1, 24 * a.claim.point.length)) (show _ ≤ 24 * a.claim.point.length by omega) hq)
    have hw : NoWrap (reg s1.data .rsi) (24 * (taskPt a i tw ch).length) := by
      unfold NoWrap
      rcases Nat.eq_zero_or_pos (taskPt a i tw ch).length with h0 | h0
      · rw [h0]; exact Nat.le_of_lt (BitVec.isLt _)
      · rw [hsi h0]
        obtain ⟨h1, -⟩ := hdrop ((taskPt a i tw ch).length - 1) (by omega)
        have h3 := (BitVec.toNat_add a.pb.1 (BitVec.ofNat 64 (24 * (if b = true then i + 2 else i + 3)))).le.trans (Nat.mod_le _ _)
        have h2 : (BitVec.ofNat 64 (24 * (if b = true then i + 2 else i + 3))).toNat ≤ 24 * (if b = true then i + 2 else i + 3) := by rw [BitVec.toNat_ofNat]; exact Nat.mod_le _ _
        omega
    refine A1.eqTable heq hSc he W.reach (i := 6929) fold_eq2_site (xs := taskPt a i tw ch) hle (hSe _ hle) (o := 1024)
      ((W.regs (.rdi, .ptr 0 1024) (by simp [toFP])).trans (ev_ptr0 1024)) (by decide) (by decide) (a := reg s1.data .rsi) rfl hdx (p1.run.rs_area he p1.rsp p1.df (hSe _ hle) hw fun q hq ↦ clb_rs (hsub q hq))
      ((he.clb_frame (o := 1024) (m := 24) (by decide) (by decide) hsub).imp_right fun h ↦ by omega) (fun j hj ↦ ?_) fun s2 σ2 l' eb A2 K2 w0 w8 w16 hE _ _ _ ↦ ?_
    · obtain ⟨h1, h2⟩ := hdrop j hj
      rw [hsi (by omega), Prove.add_add_ofNat, h2, ← Nat.mul_add]
      exact c3 _ h1
    have E2 : Eff (a.call rt S m0) ((pw, 24 * N) :: allK a P) [(0, 16), (1264, 1328), (1472, 1480), (1728, 1752), (1024, 1048)] st.data.dmem s2.data.dmem :=
      (E1.mono (fun _ h ↦ h) (by decide)).trans ((K2.lst.eff fun q hq y hy ↦ by
        have hk := hkb q hq
        have hsh : ¬(a.call rt S m0).X.Shared lines s1.data.dmem y := hk.elim (fun h ↦ (p1.run.blOff q h y hy).1) fun h ↦ p1.run.stackX y (.inr (.inr (.inr ⟨q, h, hy⟩)))
        exact ⟨hk.keep he p1.run hy, fun h ↦ hsh (.inl (.inr (.inr h))), fun h ↦ hsh (.inl (h.resolve_right id))⟩ : Eff _ _ [(0, 16), (1024, 1048)] _ _).mono (fun _ h ↦ h) (by decide))
    have E12 : Eff (a.call rt S m0) ((pw, 24 * N) :: allK a P) [(0, 16), (1024, 1048)] s1.data.dmem s2.data.dmem := K2.lst.eff fun q hq y hy ↦ by
      have hk := hkb q hq
      have hsh : ¬(a.call rt S m0).X.Shared lines s1.data.dmem y := hk.elim (fun h ↦ (p1.run.blOff q h y hy).1) fun h ↦ p1.run.stackX y (.inr (.inr (.inr ⟨q, h, hy⟩)))
      exact ⟨hk.keep he p1.run hy, fun h ↦ hsh (.inl (.inr (.inr h))), fun h ↦ hsh (.inl (h.resolve_right id))⟩
    have S2 := (E2.fr (c := a.call rt S m0) (R := [(1528, 1552)]) (by decide) : Same (FrB m0 [(1528, 1552)]) _ _)
    have S3 := (E12.fr (c := a.call rt S m0) (R := [(1248, 1312), (1456, 1464), (1712, 1736)]) (by decide) : Same (FrB m0 [(1248, 1312), (1456, 1464), (1712, 1736)]) _ _)
    have w : ∀ {o : Nat} {v : Sym} {y : Nat}, (0, o + 16, v) ∈ (toFP b).words → inR [(1248, 1312), (1456, 1464), (1712, 1736)] o 8 = true → v.eval env = BitVec.ofNat 64 y → y < 2 ^ 64 → FW m0 s2.data o y := fun {o v y} hv ho he hy ↦ by
      have := fw_of (c := a.call rt S m0) (W.wordS (r := 0) hv rfl he)
      rw [nat64 hy] at this
      exact fwSame S3 ho this
    have wp : ∀ {o : Nat} {v : Sym} {y : BitVec 64}, (0, o + 16, v) ∈ (toFP b).words → inR [(1248, 1312), (1456, 1464), (1712, 1736)] o 8 = true → v.eval env = y → FW m0 s2.data o y.toNat := fun {o v y} hv ho he ↦
      fwSame S3 ho (fw_of (c := a.call rt S m0) (W.wordS (r := 0) hv rfl he))
    have pz : ∀ o, (Sym.ptr 0 (.ofNat (o + 16))).eval env = lf m0 o := fun o ↦ (ev_ptr0 (c := a.call rt S m0) (o + 16)).trans (lf_eq (a.call rt S m0) o).symm
    have rk : ∀ r, calleeSaved r = true → reg s2.data r = reg s1.data r := K2.regs
    refine .done _ (.inl ⟨A2.pc, ⟨l', σ2, eb, A2.toBase, K0.eff (rt := rt) (S := S) (fun q hq ↦ E2 q (hq.imp_right fun ⟨b, hb, h⟩ ↦ ⟨b, List.mem_cons_of_mem _ hb, h⟩)) (by decide),
      ⟨fwSame S2 (by decide) v1, fwSame S2 (by decide) v2, fwSame S2 (by decide) v3⟩, fun q hq t ht ↦ wordSame (E2.blk (b := (pw, 24 * N)) (List.mem_cons_self ..)) (hW q hq t ht) fun j hj ↦ by
        rw [Prove.add_add_ofNat]; exact inRange_of_lt _ (show _ < 24 * N by omega), ?_,
      ⟨w (by simp [toFP]) (by decide) (fl K0.next.1) (lt K0.next.1), w (by simp [toFP]) (by decide) (fl K0.next.2.1) (lt K0.next.2.1), w (by simp [toFP]) (by decide) (fl K0.next.2.2) (lt K0.next.2.2)⟩,
      ⟨wp (by simp [toFP]) (by decide) (pz 1504), wp (by simp [toFP]) (by decide) (pz 1528), wp (by simp [toFP]) (by decide) (pz 1736), wp (v := fL 848) (by simp [toFP]) (by decide) (fl_eval64 (c := a.call rt S m0) T0.src.1),
        w (by simp [toFP]) (by decide) (fl T0.src.2) (lt T0.src.2), wp (v := fL 64) (by simp [toFP]) (by decide) (fl_eval64 (c := a.call rt S m0) T0.padWords.1), w (by simp [toFP]) (by decide) (fl T0.padWords.2.1) (by decide),
        wp (v := .reg .r13) (by simp [toFP]) (by decide) r13⟩,
      ⟨fw_of (c := a.call rt S m0) w0, fw_of (c := a.call rt S m0) w8, fw_of (c := a.call rt S m0) w16⟩, fun q hq ↦ ?_⟩,
      (rk .rbx rfl).trans ((W.regs (.rbx, fL 1504) (by simp [toFP])).trans (fl K0.next.1)), (rk .r12 rfl).trans ((W.regs (.r12, fL 160) (by simp [toFP])).trans (fl T0.padWords.2.1)),
        (rk .r15 rfl).trans ((W.regs (.r15, fL 584) (by simp [toFP])).trans (fl_eval64 (c := a.call rt S m0) T0.dst.1))⟩)
    · refine w (v := .ite ltC (fL 1504) (.lit 4)) (by simp [toFP]) (by decide) ?_ (by omega)
      show (if ltC.eval env = true then (fL 1504).eval env else BitVec.ofNat 64 4) = _
      rw [hcond, fl n1]
      show _ = BitVec.ofNat 64 (min D.m 4)
      by_cases h : D.m < 4
      · rw [ite_eq_left (decide_eq_true h), Nat.min_eq_left (by omega)]
      · rw [ite_eq_right (by simpa using h), Nat.min_eq_right (by omega)]
    · obtain ⟨b0, b1, b2⟩ := hE q hq
      show ElemAt _ _ ((eqTable (taskPt a i tw ch)).getD q 0)
      rw [ProverAsm.Mle.eqTable_getD _ hq]
      exact ⟨word_kw b0, word_kw b1, word_kw b2⟩
  simp only [toFPs, List.mem_cons, List.not_mem_nil, or_false] at hT
  rcases hT with e | e | rfl
  · exact main true e
  · exact main false e
  · have h1 : ltC.eval env = false := W.conds (ltC, false) (by simp)
    have h2 : (decide ((fL 152).eval env < (fL 384).eval env) || decide ((fL 152).eval env = (fL 384).eval env)) = true := W.conds (.or (.cmp .ult .W64 (fL 152) (fL 384)) (.cmp .eq .W64 (fL 152) (fL 384)), true) (by simp)
    rw [hcond] at h1
    have h3 := h4 (by have := of_decide_eq_false h1; omega)
    rw [fl K0.held.words1.nPoint, fl K0.round.1, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, BitVec.lt_def, ← BitVec.toNat_inj, nat64 (by omega), nat64 (by omega)] at h2
    omega

end

end

#guard_axioms FoldB.point

end ProverX64V3Clmul.KeccakGkr.ProveLayer.Round
