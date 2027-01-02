module

public import ProverAsm.Bus.X64.Balance.Share.Alloc
public import ProverAsm.Bus.X64.Balance.Share.Mle
import ProverX64V3Clmul.Mle.EvalPar.Closed
import ProverX64V3Clmul.Runtime.AllocAbortOf
import ProverAsm.Bus.X64.Balance.AtPoint
import ProverAsm.Commit.X64.Ood.EvalCall
import ProverAsm.Bus.X64.Kit
import ProverAsm.Heavy

/-!
# A column of the bytecode at `ζ`: the call of `mle_eval_par` in `leaf::prove_balance` (directive 5463)

- `mle_whole`: on a whole column the callee's value is the specification's multilinear.
- `Body.mle`: a call of the callee from the body, on any whole table of the inputs.
- `Pre.mle`: the call, from its entry in the body to its return: the value is at the frame's `272`, and all else that the cuts have stays; or an allocation inside the callee was refused.
-/

namespace ProverAsm.Bus.X64.Balance.CutState

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus ProverAsm.Contract.Bus.Balance ProverAsm.Contract.Bus.Rows ProverAsm.Model.Bus.Balance ProverAsm.Model.Bus.Stages ProverAsm.Bus.X64.Stages
open ProverAsm.Contract.Commit.MleEvalPar
open ProverAsm.Contract.Whir (CallKept)
open ProverAsm.Whir.Rec.Kit ProverAsm.Whir.Open
open ProverAsm.Statement.TranscriptTier (VecHdr LiveSwap)
open ProverX64V3Clmul.Runtime (AllocAbort AllocAbort.of_stop)
open LeanVM.Parameters LeanVM.Semantics LeanVM.Protocol.Compile LeanVM.Prover
open LeanVM.Protocol.Verifier (busBits ColumnClaim)

set_option Elab.async false

public section

/-- **On a whole table** the callee's value is the specification's. -/
theorem mle_whole (t : Array K) (pt : List E) (h : t.size = 2 ^ pt.length) : mleValue t.toList pt = mleK t pt := by
  unfold mleValue
  congr 1
  refine Array.ext (by simp [h]) fun i h1 h2 ↦ ?_
  simp [List.getD_eq_getElem?_getD, h2]

/-- The first scalars. -/
theorem bytes_take {d : DataMem} {a : BitVec 64} {xs : List E} (h : BytesAt d a (xs.flatMap E.toBytes)) (n : Nat) : BytesAt d a ((xs.take n).flatMap E.toBytes) := fun i hi ↦ by
  have e : xs.flatMap E.toBytes = (xs.take n).flatMap E.toBytes ++ (xs.drop n).flatMap E.toBytes := by rw [← List.flatMap_append, List.take_append_drop]
  have h1 := h i (by rw [e, List.length_append]; omega)
  simp only [e] at h1
  rwa [List.getElem_append_left hi] at h1

section
variable [Host] {k S0 Sw i j : Nat} {offS : Nat} {c : Call} {σ' : RtState} {lines : Nat → BitVec 64 × Nat} {s0 st1 : MachineState} {F : Fix} {z : BitVec 64 × Nat} {Fs : Nat → FormBufs} {Cs : ClaimBufs} {pv : VecHdr} {s : BusState} {sp : Sponge}
  {bytes : List UInt8} {X : List (BitVec 64 × Nat)} {m : MachineData} {L : List (Nat × Nat)}

/-- **A call of `mle_eval_par` in the body**, on a whole table `t` of the inputs at `p` and the first coordinates `pt` of a held point, its value to the frame's `o`: the return, with the blocks, the transcript and the frame as they were but the value; or an
allocation inside the callee was refused. -/
theorem Body.mle {R : List (BitVec 64 × Nat)} (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) (hS : busStack S0 ≤ c.S) (hbud : c.rt.budget = S0) (ho : c.sc.off = offS) (hE : AtEntry c) (h1 : Body c σ' lines (psBlocks c pv ++ R) 8 st1.data)
    (h2 : Sent c pv sp bytes σ' st1.data) {z : BitVec 64} {zn : Nat} (hz : (z, zn) ∈ psBlocks c pv ++ R) {pt : List E} (hpt : 24 * pt.length ≤ zn) (hpb : BytesAt st1.data.dmem z (pt.flatMap E.toBytes)) (hp63 : pt.length ≤ 63) {o : Nat} (ho24 : o + 24 ≤ 2408)
    {p : BitVec 64} {t : List K} (hlen : t.length = 2 ^ pt.length) (C : RoAt c.S c.σ c.T c.pool c.wp c.tb c.cell c.sc c.a.ps.heap.blocks (balancePs c.m0) c.m0 [(p, 8 * t.length)])
    (hC : ∀ q, InRange p (8 * t.length) q → ¬ InRegions CutState.mleRo q ∧ ¬ ThreadRo q) (hpc : st1.pc = Kraken.label! mleEvalParLabel) (hret : retOf st1.data = Host.addrOf (k + i))
    (hdi : reg st1.data .rdi = bf c.m0 o) (hsi : reg st1.data .rsi = p) (hdx : (reg st1.data .rdx).toNat = t.length) (hcx : reg st1.data .rcx = z) (h8 : (reg st1.data .r8).toNat = pt.length) (hks : KsAt st1.data.dmem p t) (hr : Reaches s0 st1) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + i) ∧ ∃ σ'' lines'', Body c σ'' lines'' (psBlocks c pv ++ R) 0 st'.data ∧ Sent c pv sp bytes σ'' st'.data ∧ Stay c [(o, o + 24)] (psBlocks c pv ++ R) st1.data st'.data ∧
      (∀ r, calleeSaved r = true → reg st'.data r = reg st1.data r) ∧ BytesAt st'.data.dmem (bf c.m0 o) (mleK t.toArray pt).toBytes) ∨ BalanceRefused k s0 st') st1 := by
  have hS1 : S0 + 73728 ≤ c.S := hS
  have hS2 : 2464 ≤ c.S := by omega
  have H := hE.home
  have hk := h1.call
  have hSr : c.S - 2464 + (2456 + 8) ≤ c.S := by omega
  have hP := mle_pre_at hE hS2 h1 hz hpt hpb hp63 ho24 (hlen ▸ Nat.two_pow_pos _) C hC hdi hsi hdx hcx h8 hks
  -- The callee's code.
  have fp : ∀ {b : Nat} {l : String} {D : List Directive}, ProverAsm.Statement.X64.fieldFns[b]? = some (l, D) → ∃ k, Placed D k := fun hb ↦ hB.list _ (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? (i := 3) rfl, List.mem_of_getElem? hb⟩)
  have pp : ∀ {b : Nat} {l : String} {D : List Directive}, ProverAsm.Statement.X64.poolFns[b]? = some (l, D) → ∃ k, Placed D k := fun hb ↦ hB.list _ (List.mem_flatten.mpr ⟨_, List.mem_of_getElem? (i := 8) rfl, List.mem_of_getElem? hb⟩)
  obtain ⟨_, c1⟩ := fp (b := 30) (D := ProverX64V3Clmul.Field.MultilinearMleEvalPar.code) rfl
  obtain ⟨_, c2⟩ := pp (b := 5) (D := ProverX64V3Clmul.Pool.Closure0Closure1.code) rfl
  obtain ⟨_, c3⟩ := fp (b := 22) (D := ProverX64V3Clmul.Field.MleEvalParClosure0.code) rfl
  obtain ⟨_, c4⟩ := fp (b := 29) (D := ProverX64V3Clmul.Field.MultilinearMleEval.code) rfl
  obtain ⟨_, c5⟩ := fp (b := 31) (D := ProverX64V3Clmul.Field.MultilinearPackedEq.code) rfl
  obtain ⟨_, c6⟩ := fp (b := 28) (D := ProverX64V3Clmul.Field.MultilinearFoldLadder.code) rfl
  obtain ⟨_, c7⟩ := fp (b := 27) (D := ProverX64V3Clmul.Field.MultilinearFillEqTable.code) rfl
  obtain ⟨_, c8⟩ := fp (b := 26) (D := ProverX64V3Clmul.Field.MultilinearFillEqDoubling.code) rfl
  obtain ⟨_, c9⟩ := pp (b := 4) (D := ProverX64V3Clmul.Pool.Closure0Closure02.code) rfl
  obtain ⟨-, -, -, -, -, -, hmal, -, -, hpma, hfree, -, htls, hplt, -⟩ := hB.contracts.1
  have hw := hB.worker
  have hcs : S0 ≤ ProverX64V3Clmul.Mle.EvalPar.claimStack S0 ∧ ProverX64V3Clmul.Mle.EvalPar.claimStack S0 ≤ Sw := by
    unfold ProverX64V3Clmul.Mle.EvalPar.claimStack
    omega
  have hcl : ProverX64V3Clmul.Mle.EvalPar.closedStack S0 ≤ c.S - 2464 := by
    have := (ProverX64V3Clmul.Mle.EvalPar.closed_budget S0).2.2.2.2.2.2.2
    omega
  have hrun := ProverX64V3Clmul.Mle.EvalPar.mleEvalPar_whole_libc c1 c2 c3 c4 c5 c6 c7 c8 c9 hbud.le hmal hpma hfree htls hplt (hB.contracts.2.1 _ hcs.1 hcs.2) (n := pt.length) hcl hE.call.threads σ' c.pool c.wp { c.sc with lines := lines }
    t pt hE.call.tbs ho hlen rfl st1.data hP
  rw [show (⟨st1.data, Kraken.label! mleEvalParLabel⟩ : MachineState) = st1 by rw [← hpc]] at hrun
  refine (eventually_reaches hrun).mono fun st2 ⟨hx2, hr2⟩ ↦ ?_
  rcases hx2 with ⟨hpc2, hsp2, ⟨σ'', ⟨lines'', hD, hsv, hdf, hmem⟩, hit, hval⟩, hhole⟩ | hx2
  swap
  · exact .inr (refused_sub (leafJob_allocs hB.list) mle_callee hr hpc hr2 (.of_stop hx2))
  have htb : c.sc.tbs 0 = c.tb := hE.call.tbs
  have hit : WordAt st2.data.dmem (c.sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 0 := hit
  have hmem : SameOutside st1.data.dmem st2.data.dmem (fun p ↦ (DispatchMem (c.S - 2464) σ' c.pool c.wp c.T { c.sc with lines := lines } st1.data p ∧ ¬ NewLive σ' σ'' c.T lines lines'' p) ∨
    (InRange (reg st1.data .rdi) 24 p ∨ InRange (c.sc.tbs 0 + addrOf inTaskDtpoffLabel) 1 p)) := hmem
  rw [htb] at hit hmem
  rw [hdi] at hval hmem
  have hs : SameOutside st1.data.dmem st2.data.dmem fun q ↦ DispatchMem (c.S - 2464) σ' c.pool c.wp c.T { c.sc with lines := lines } st1.data q ∨ InRange (bf c.m0 o) 24 q := fun q hq ↦ by
    by_cases hqt : q = c.tb + addrOf inTaskDtpoffLabel
    · rw [hqt]
      exact (ProverAsm.Commit.X64.Ood.get_of_wordAt1 hit).trans (ProverAsm.Commit.X64.Ood.get_of_wordAt1 hk.inTask).symm
    · refine hmem q fun hx ↦ hq (hx.imp And.left fun hx ↦ hx.resolve_right fun hx ↦ hqt ?_)
      have hx : (q - (c.tb + addrOf inTaskDtpoffLabel)).toNat < 1 := hx
      exact sub_eq_zero.mp (BitVec.eq_of_toNat_eq (by rw [show (q - (c.tb + addrOf inTaskDtpoffLabel)).toNat = 0 by omega]; rfl))
  have fl : ∀ q, InRange (bf c.m0 o) 24 q → scratch c.m0 c.S q ∧ ¬ InRange (rspOf c.m0 - 48#64) 48 q := fun q hq ↦ mine_frame hE (by omega) ho24 hq
  have hsp' : rspOf st2.data = rspOf c.m0 - BitVec.ofNat 64 (2456 + 0) := by
    rw [hsp2, hk.rsp]
    generalize rspOf c.m0 = x
    bv_omega
  have body : Body c σ'' lines'' (psBlocks c pv ++ R) 0 st2.data :=
    h1.dispatch hE hSr hD (fun q hq ↦ hsv.2 q fun hx ↦ hq (.inl hx)) hhole (fun b hb ↦ by cases hb) hs (fun q hq ↦ .inl (fl q hq)) hsp' hdf (fun b hb ↦ .inl ⟨hb, List.not_mem_nil⟩) (own_nodup hk)
  have stay : Stay c [(o, o + 24)] (psBlocks c pv ++ R) st1.data st2.data := by
    refine ⟨frSame_disp H hE.args hk hSr hs fun _ ho hq ↦ ⟨(o, o + 24), List.mem_singleton_self _, ?_⟩, ownSame_disp H hk hSr hs (fun b hb ↦ hb) fun b hb q hq hq' ↦ hk.own_stk H hb hq (stk_ret H (fl q hq').1)⟩
    have h4 := bf_range hE (by omega) (show o + 24 ≤ 2528 by omega) hq
    have hn := H.slot_nat hE.args.wrap (F := 2456) (by omega) ho
    omega
  have hps : ∀ q, InRange (balancePs c.m0) 288 q → st2.data.dmem.get? q = st1.data.dmem.get? q := fun q hq ↦ hs q fun hx ↦ by
    obtain ⟨n1, n2, -⟩ := hk.mine H (by omega) (.inr (.inl hq))
    rcases hx with hx | hx
    · rcases hk.disp_back hx with hx | hx | hx
      · exact H.stk_blocks (stk_ret H (hk.callee_ret (Sr := c.S - 2464) H (by decide) (by omega) (Nat.lt_of_lt_of_le hx (by omega)))) ⟨_, List.mem_cons_self, hq⟩
      · exact n2 hx
      · exact n1 (hk.disp_pool hx)
    · exact H.stk_blocks (stk_ret H (fl q hx).1) ⟨_, List.mem_cons_self, hq⟩
  have hs2 : Sent c pv sp bytes σ'' st2.data := h2.keep (fun b hb _ ↦ body.call.own.live b (List.mem_append_left _ hb)) hps (stay.own.sub fun b hb ↦ List.mem_append_left _ hb)
  have hv : mleValue t pt = mleK t.toArray pt := mle_whole t.toArray pt (by simpa using hlen)
  rw [hv] at hval
  exact .inl ⟨hpc2.trans hret, σ'', lines'', body, hs2, stay, hsv.1, hval⟩

/-- **The call of `mle_eval_par`** for column `j` at the point's first `κ` coordinates. -/
theorem Pre.mle (hB : BusCalls c.rt S0 Sw c.tb c.cell offS) (hS : busStack S0 ≤ c.S) (hbud : c.rt.budget = S0) (ho : c.sc.off = offS) (hE : AtEntry c) (h : Pre c F z Fs Cs pv s sp bytes σ' lines X m)
    (h1 : Body c σ' lines (psBlocks c pv ++ (rest0 c F z Fs Cs s ++ X)) 8 st1.data) (h2 : Sent c pv sp bytes σ' st1.data) (h3 : Stay c L (psBlocks c pv ++ (rest0 c F z Fs Cs s ++ X)) m st1.data)
    (hc : (ctxClear (L ++ [(272, 296)]) && clear (L ++ [(272, 296)]) 1096) = true) (hj : j < 16) (hk1 : c.a.L.logBytecode ≤ s.point.length) (hk2 : 0 < s.point.length) (hpc : st1.pc = Kraken.label! mleEvalParLabel) (hret : retOf st1.data = Host.addrOf (k + i))
    (hdi : reg st1.data .rdi = bf c.m0 272) (hsi : reg st1.data .rsi = colPtr c j) (hdx : (reg st1.data .rdx).toNat = 2 ^ c.a.L.logBytecode) (hcx : reg st1.data .rcx = z.1) (h8 : (reg st1.data .r8).toNat = c.a.L.logBytecode) (hr : Reaches s0 st1) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (k + i) ∧ Stay c (L ++ [(272, 296)]) X m st'.data ∧ Stay c [(272, 296)] X st1.data st'.data ∧ (∀ r, calleeSaved r = true → reg st'.data r = reg st1.data r) ∧
      BytesAt st'.data.dmem (bf c.m0 272) (mleK (ProverAsm.Model.Bus.Balance.publicCols c.a.L.bytecode.toArray j) (s.point.take c.a.L.logBytecode)).toBytes ∧
      ∃ σ'' lines'', Pre c F z Fs Cs pv s sp bytes σ'' lines'' X st'.data) ∨ BalanceRefused k s0 st') st1 := by
  have hlen := (hE.col_len hj).1
  have h62 := hE.kappa_lt
  -- The point and the column.
  have hzl := h.ctx.point.1.le
  have hz2 : z.2 ≠ 0 := by omega
  have hz : (z.1, 24 * z.2) ∈ rest0 c F z Fs Cs s := by
    simp only [rest0, List.mem_append]
    exact .inl (.inl (.inr (by rw [vb, ite_eq_right hz2]; exact List.mem_singleton_self _)))
  have hzo : (z.1, 24 * z.2) ∈ psBlocks c pv ++ (rest0 c F z Fs Cs s ++ X) := List.mem_append_right _ (List.mem_append_left _ hz)
  have hpt : EsAt st1.data.dmem z.1 s.point := (Eqs.ofOwn h3.own (.inr ⟨_, hzo, rfl, Nat.mul_le_mul_left _ hzl⟩)).es h.ctx.point.2
  have hpl : (s.point.take c.a.L.logBytecode).length = c.a.L.logBytecode := by rw [List.length_take]; omega
  have hcol : pubCols c.a = (List.range 16).map (colOf c) := by
    have hq : c.a.L.bytecode.toArray.size >>> busBits = c.a.L.bytecode.toArray.size / 2 ^ busBits := Nat.shiftRight_eq_div_pow _ _
    refine List.ext_getElem (by simp [pubCols, ProverAsm.Model.Bus.Leaves.publicCols, busBits]) fun t h4 h5 ↦ ?_
    simp only [pubCols, ProverAsm.Model.Bus.Leaves.publicCols, List.getElem_map, Array.getElem_toList, Array.getElem_ofFn, List.getElem_range, colOf, ProverAsm.Model.Bus.Balance.publicCols, hq, Nat.add_mul, Nat.one_mul]
  have hks : KsAt st1.data.dmem (colPtr c j) (colOf c j) := by
    obtain ⟨-, -, hall⟩ := h.ctx.words0.pubAt
    obtain ⟨-, -, -, -, h5⟩ := hall j (by rw [hcol]; simpa using hj)
    have e1 : (pubBufs c).getD j 0 = colPtr c j := by
      have : j < 2 ^ busBits := hj
      simp [pubBufs, List.getD_eq_getElem?_getD, this, colPtr]
    have e2 : (pubCols c.a)[j]'(by rw [hcol]; simpa using hj) = colOf c j := by simp [hcol]
    rw [e1, e2] at h5
    refine ⟨h5.1, fun t ht ↦ Eq.trans ?_ (h5.2 t ht)⟩
    have hq := (hE.bytecode_in.2 _ ((hE.col_in hj).2 _ (inRange_lt' (a := colPtr c j) (i := t) (by rw [length_flatMap K_length, hlen] at ht; exact ht))))
    exact (h1.inputs hE hq).trans (h.ctx.body.inputs hE hq).symm
  obtain ⟨C, hC⟩ := hE.colRo hj
  rw [← hlen] at C hC hdx
  refine (h1.mle hB hS hbud ho hE h2 hzo (pt := s.point.take c.a.L.logBytecode) (by rw [hpl]; exact Nat.mul_le_mul_left _ (hk1.trans hzl)) (bytes_take hpt.2 _) (by rw [hpl]; omega) (o := 272) (by decide) (by rw [hpl]; exact hlen) C hC hpc hret hdi hsi hdx hcx
    (by rw [hpl]; exact h8) hks hr).mono fun st2 hx ↦ hx.imp_left fun ⟨hpc2, σ'', lines'', body, hs2, stay, hsv, hval⟩ ↦ ?_
  have stay' := h3.trans stay
  have sub : ∀ b ∈ X, b ∈ psBlocks c pv ++ (rest0 c F z Fs Cs s ++ X) := fun b hb ↦ List.mem_append_right _ (List.mem_append_right _ hb)
  exact ⟨hpc2, stay'.sub sub, stay.sub sub, hsv, hval, σ'', lines'', h.keep hE body hs2 (stay'.sub fun b hb ↦ List.mem_append_right _ (List.mem_append_left _ hb)) hc⟩

#guard_axioms Body.mle
#guard_axioms Pre.mle

end

end

end ProverAsm.Bus.X64.Balance.CutState
