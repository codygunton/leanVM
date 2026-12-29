module

public import ProverAsm.Layout.FillJob.Keccak.RowEnter
public import ProverAsm.Layout.FillJob.Keccak.RowStops
public import ProverAsm.Layout.FillJob.Keccak.RowWalksHead

/-!
# `KECCAK`'s rows: past the row's bound checks

`RowO`: what `rO` holds at row `j`: the head's facts, the row's `pc` below the program's length, its instruction at
region
24. `step_cW`: the head's walk panics, or its last leaf is at `rO`. The contract does not say that a row's `pc` is below
the program's length: the walk's third check does.
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Layout.FillJob.Block
open ProverAsm.Contract.Layout.FillJobKeccak (code frameSize)

@[expose] public section

/-- **Past the row's bound checks**: the head's facts, the row's `pc` an instruction's, at region 24. -/
structure RowO [Kraken.Labels] (J : Job) (j : Nat) (g : Nat → BitVec 64) (m : MachineData) : Prop
    extends RowH J j g m where
  pc : (J.kr j).pc < J.a.prog.size
  op_eq : g 27 = startG J.y J.m0 45 + BitVec.ofNat 64 (48 * (J.kr j).pc)
  pcg : g 101 = BitVec.ofNat 64 (J.kr j).pc

end

public section
variable [Host] {k : Nat} {J : Job}

omit [Host] in
/-- The instruction's address as the code computes it. -/
theorem op48 (a : BitVec 64) (n : Nat) :
    BinOp.apply .add .W64 a (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 n)
      (BinOp.apply .mul .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 4)) =
      a + BitVec.ofNat 64 (48 * n) := by
  rw [mul64]
  simp only [BinOp.apply, low_W64, ext_W64, shiftCount, shiftMask]
  refine congrArg (a + ·) (BitVec.eq_of_toNat_eq ?_)
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.shiftLeft_eq,
    show (low Width.W8 (4#64)).toNat &&& 63 = 4 from by decide]
  norm_num
  omega

omit [Host] in
theorem keyOp_eval [Kraken.Labels] {E : Env} {n : Nat} (h : (Sym.load 23 160 4).eval E = BitVec.ofNat 64 n) :
    keyOp.eval E = E.vars 45 + BitVec.ofNat 64 (48 * n) := by
  show BinOp.apply .add .W64 (E.vars 45) (BinOp.apply .shl .W64 (BinOp.apply .add .W64 ((Sym.load 23 160 4).eval E)
    (BinOp.apply .mul .W64 ((Sym.load 23 160 4).eval E) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 4)) = _
  rw [h, op48]

omit [Host] in
theorem keyOpR_eval [Kraken.Labels] {E : Env} {n : Nat} (h : E.vars 101 = BitVec.ofNat 64 n) :
    keyOpR.eval E = E.vars 45 + BitVec.ofNat 64 (48 * n) := by
  show BinOp.apply .add .W64 (E.vars 45) (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (E.vars 101)
    (BinOp.apply .mul .W64 (E.vars 101) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 4)) = _
  rw [h, op48]

/-- The row's `pc`, loaded at a cut. -/
theorem pc_load (hJ : Start J) {c : Cut2} (hc : c.rs[23]? = some (26, 172)) {j : Nat} {g : Nat → BitVec 64}
    {d : MachineData} (hC : Common J g d) (hR : RowA J j (g 24) (g 25) (g 26)) :
    (Sym.load 23 160 4).eval (c.envAt k g d) = BitVec.ofNat 64 (J.kr j).pc :=
  ProverAsm.Commit.X64.LeafHash.load_of_wordAt (by decide) (by
    rw [base_of hc]
    have h : WordAt J.m0.dmem (g 26 + BitVec.ofNat 64 160) 4 (J.kr j).pc := hR.row.2.2.2.2.2.1
    exact wordAt_agree h fun u hu => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact BlockMem.reads hJ.pre hJ.s8 hC.1.1 (.inl (hR.rd.2.2 _ (by omega)).1))

/-- The chunk's buffer, loaded at a cut. -/
theorem chunk_load (hJ : Start J) {c : Cut2} (hc : c.rs[22]? = some (25, 24)) {j : Nat} {g : Nat → BitVec 64}
    {d : MachineData} (hC : Common J g d) (hR : RowA J j (g 24) (g 25) (g 26)) {cb : BitVec 64}
    (hcb : WordAt J.m0.dmem (g 25 + BitVec.ofNat 64 8) 8 cb.toNat) : (Sym.load 22 8 8).eval (c.envAt k g d) = cb :=
  (ProverAsm.Commit.X64.LeafHash.load_of_wordAt (by decide) (by
    rw [base_of hc]
    exact wordAt_agree hcb fun u hu => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact BlockMem.reads hJ.pre hJ.s8 hC.1.1 (.inl (hR.rd.2.1 _ (by omega)).1))).trans
    (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])

omit [Host] in
theorem hi14 {n : Nat} (hn : n < 2 ^ 64) :
    BinOp.apply .shr .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 14) = BitVec.ofNat 64 (n / 2 ^ 14) := by
  simp only [BinOp.apply, low_W64, ext_W64, shiftCount, shiftMask]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.ushiftRight_eq, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn,
    show (low Width.W8 (14#64)).toNat &&& 63 = 14 from by decide, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn)]

/-- A word at `16` past a region's base that the claims read, loaded at a cut. -/
theorem word_load (hJ : Start J) {c : Cut2} {r v n : Nat} (hc : c.rs[r]? = some (v, n)) {g : Nat → BitVec 64}
    {d : MachineData} (hC : Common J g d) {w : Nat} (hw : UsizeAt J.m0.dmem (g v + BitVec.ofNat 64 16) w)
    (hf : ∀ u < 8, Fr J (g v + BitVec.ofNat 64 (16 + u))) :
    (Sym.load r 16 8).eval (c.envAt k g d) = BitVec.ofNat 64 w :=
  ProverAsm.Commit.X64.LeafHash.load_of_wordAt (by decide) (by
    rw [base_of hc]
    exact wordAt_agree (ProverAsm.Bus.X64.wordAt_of_usizeAt hw) fun u hu => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact BlockMem.reads hJ.pre hJ.s8 hC.1.1 (.inl (hf u hu)))

/-- **The aliases past the bound checks**: the head's, the row's address from RCX, the instruction's. -/
theorem open_al {j : Nat} {g : Nat → BitVec 64} {d : MachineData} {cb : BitVec 64}
    (h : ∀ q ∈ hdAls, q.1.eval (rO.envAt k g d) = (rO.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2)
    (hpc : (Sym.load 23 160 4).eval (rO.envAt k g d) = BitVec.ofNat 64 (J.kr j).pc)
    (hcb : (Sym.load 22 8 8).eval (rO.envAt k g d) = cb) (h101 : g 101 = BitVec.ofNat 64 (J.kr j).pc)
    (h113 : g 113 = cb) (h27 : g 27 = g 45 + BitVec.ofNat 64 (48 * (J.kr j).pc)) :
    ∀ q ∈ rO.aliases, q.1.eval (rO.envAt k g d) = (rO.envAt k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  have b24 : (rO.envAt k g d).base 24 + BitVec.ofInt 64 0 = g 45 + BitVec.ofNat 64 (48 * (J.kr j).pc) := by
    rw [base_of (v := 27) (n := 48) rfl, h27]
    exact BitVec.add_zero _
  intro q hq
  rcases List.mem_append.mp (show q ∈ (hdAls ++ [(keyOp, 24, 0)]) ++ [(keyRowR, 23, 0), (keyRowR', 23, 0),
      (keyOpR, 24, 0)] from hq) with hq | hq
  · rcases List.mem_append.mp hq with hq | hq
    · exact h q hq
    · obtain rfl := List.mem_singleton.mp hq
      exact (keyOp_eval hpc).trans b24.symm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · have h := h (keyRow', 23, 0) (by simp [hdAls])
      have h : BinOp.apply .add .W64 (r15S.eval (rO.envAt k g d)) ((Sym.load 22 8 8).eval (rO.envAt k g d)) = _ := h
      rw [hcb, ← h113] at h
      exact h
    · have h := h (keyRow, 23, 0) (by simp [hdAls])
      have h : BinOp.apply .add .W64 ((Sym.load 22 8 8).eval (rO.envAt k g d)) (r15S.eval (rO.envAt k g d)) = _ := h
      rw [hcb, ← h113] at h
      exact h
    · exact (keyOpR_eval h101).trans b24.symm

/-- **The head's step**: a panic, or `rO` with the same row. -/
theorem step_cW (hJ : Start J) (hp : Placed code k) {Stp : MachineState → Prop} (hst : StopsTo J Stp) {j : Nat}
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k J.m0 8 J.Out H0 cW (RowH J j) g st) :
    Eventually (J.tr shape) (fun st' => Stp st' ∨ ∃ g', g' 50 = g 50 ∧ At2 k J.m0 8 J.Out H0 rO (RowO J j) g' st') st :=
        by
  have hpre := hJ.pre
  have hcW : KCut cW := kcW
  have hcO : RCut rO := by decide +kernel
  have hH := hA.p
  have hR := hH.adr
  obtain ⟨hpg, hsz, hopA⟩ := op_addr hJ
  set E := cW.envAt k g st.data with hE
  have hpc32 : (J.kr j).pc < 2 ^ 32 := by
    have := hR.row.2.2.2.2.2.1.2
    rw [← this]
    exact Nat.lt_of_lt_of_eq (wordOf_lt_pow _ _ 4) (by decide)
  have lpc : (Sym.load 23 160 4).eval E = BitVec.ofNat 64 (J.kr j).pc := pc_load hJ rfl hH.com hR
  obtain ⟨cb, hcb, -⟩ := hR.rw_eq
  have hcb := ProverAsm.Bus.X64.wordAt_of_usizeAt hcb
  have lcb : (Sym.load 22 8 8).eval E = cb := chunk_load hJ rfl hH.com hR hcb
  have v46 : E.vars 46 = BitVec.ofNat 64 J.a.prog.size := (hH.com.2.2 46 (by decide)).trans hpg
  have hcond : hdLe.eval E = decide (J.a.prog.size ≤ (J.kr j).pc) := by
    simp only [hdLe, SBool.eval, CmpOp.apply, low_W64, lpc]
    rw [show (Sym.var 46).eval E = _ from v46, ult_ofNat hsz (by omega)]
    have he : (BitVec.ofNat 64 J.a.prog.size == BitVec.ofNat 64 (J.kr j).pc) = decide (J.a.prog.size = (J.kr j).pc) :=
        by
      rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
      refine ⟨fun h => ?_, fun h => by rw [h]⟩
      have := congrArg BitVec.toNat h
      rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsz, Nat.mod_eq_of_lt (by omega)] at this
    rw [he, Bool.eq_iff_iff]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  obtain ⟨lv, hw, hall⟩ := hd_cW
  refine walkK hp hJ hcW hA hw (allOf_of_forall fun lf hlf => ?_) (allOf_of_forall fun lf hlf st' ⟨hm, hc, hs⟩ => ?_)
  · have h := List.all_eq_true.mp hall lf hlf
    unfold hdLeaf at h
    split at h
    · rename_i n hn; rw [hn]; trivial
    · cases h
  have h := List.all_eq_true.mp hall lf hlf
  unfold hdLeaf at h
  split at h
  case h_2 => cases h
  rename_i n hn
  rw [hn] at hs
  have hpc : st'.pc = Host.addrOf (k + n) := hs
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
  rcases h with (⟨⟨rfl, hrsp⟩, hle⟩ | hab) | ⟨⟨⟨⟨⟨⟨rfl, hcd⟩, hok⟩, hk⟩, hi⟩, hf⟩, hw3⟩
  · exact (stop_leaf hpre hJ.s8 hcW hA hm hrsp (row_stop hp 2704 (by decide)) hpc).monoR fun _ h =>
      .inl (hst.pc j hH.hj (of_decide_eq_true (hcond.symm.trans (mem_of_allOf hc hle))) _ h)
  · -- the row's chunk and its index there are below the lengths
    exfalso
    obtain ⟨nc, hnc, hncl⟩ := hR.nc
    obtain ⟨len, hlen, hlenl⟩ := hR.len
    have hlt : J.st + j < 2 ^ 64 := by
      have h1 := hH.hj
      have h2 := hJ.nR_lt
      have h3 := hH.hst
      unfold Job.n at h1
      omega
    have lN : (Sym.load 21 16 8).eval E = BitVec.ofNat 64 nc :=
      word_load hJ (r := 21) (v := 24) (n := 32) rfl hH.com hnc fun u hu => (hR.rd.1 _ (by omega)).1
    have lL : (Sym.load 22 16 8).eval E = BitVec.ofNat 64 len :=
      word_load hJ (r := 22) (v := 25) (n := 24) rfl hH.com hlen fun u hu => (hR.rd.2.1 _ (by omega)).1
    have hrow : rowS.eval E = BitVec.ofNat 64 (J.st + j) := by
      show BinOp.apply .add .W64 (E.vars 50) (E.vars 1083) = _
      rw [show E.vars 50 = BitVec.ofNat 64 j from hH.row,
        show E.vars 1083 = BitVec.ofNat 64 J.st from (hH.com.2.2 1083 (by decide)).trans hJ.v1083]
      simp only [BinOp.apply, low_W64, ext_W64]
      rw [← BitVec.ofNat_add, Nat.add_comm]
    rcases hab with h1 | h1
    · have h1 := mem_of_allOf hc h1
      have ehi : hiS.eval E = BitVec.ofNat 64 ((J.st + j) / 2 ^ 14) := by
        show BinOp.apply .shr .W64 (rowS.eval E) (BitVec.ofNat 64 14) = _
        rw [hrow]
        exact hi14 hlt
      have h1 : (!CmpOp.apply .ult .W64 (hiS.eval E) ((Sym.load 21 16 8).eval E)) = true := h1
      rw [ehi, lN, show CmpOp.apply .ult .W64 (BitVec.ofNat 64 ((J.st + j) / 2 ^ 14)) (BitVec.ofNat 64 nc) = true by
        simp only [CmpOp.apply, low_W64]
        rw [ult_ofNat (by omega) hnc.1]
        exact decide_eq_true hncl] at h1
      cases h1
    · have h1 := mem_of_allOf hc h1
      have elo : loS.eval E = BitVec.ofNat 64 ((J.st + j) % 2 ^ 14) := by
        show BinOp.apply .and .W32 (rowS.eval E) (BitVec.ofNat 64 16383) = _
        rw [hrow]
        exact mask14 hlt
      have h1 : (!CmpOp.apply .ult .W64 (loS.eval E) ((Sym.load 22 16 8).eval E)) = true := h1
      rw [elo, lL, show CmpOp.apply .ult .W64 (BitVec.ofNat 64 ((J.st + j) % 2 ^ 14)) (BitVec.ofNat 64 len) = true by
        simp only [CmpOp.apply, low_W64]
        rw [ult_ofNat (by omega) hlen.1]
        exact decide_eq_true hlenl] at h1
      cases h1
  have hlt : (J.kr j).pc < J.a.prog.size :=
    Nat.lt_of_not_le (of_decide_eq_false (hcond.symm.trans (mem_of_allOf hc hcd)))
  obtain ⟨hnw, hrd, -⟩ := hopA _ hlt
  set σ := kσ cW rO lf.S
  have ek : ∀ x ∈ hdKeep, gOf σ E x = g x := fun x hx => gOf_svKeep hk (env := E) hx
  have h27 : gOf σ E 27 = startG J.y J.m0 45 + BitVec.ofNat 64 (48 * (J.kr j).pc) :=
    (gOf_svIs hi List.mem_cons_self).trans ((keyOp_eval lpc).trans (congrArg (· + _) (hH.com.2.2 45 (by decide))))
  have h101 : gOf σ E 101 = BitVec.ofNat 64 (J.kr j).pc :=
    (gOf_svIs hi (List.mem_cons_of_mem _ List.mem_cons_self)).trans lpc
  have h113 : gOf σ E 113 = cb :=
    (gOf_svIs hi (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))).trans lcb
  have h17 : gOf σ E 17 = g 17 := ek 17 (by decide)
  have hC : Common J (gOf σ E) st'.data := common_leaf hJ hcW hA hH.com hm (b := false) (Shape.frameOk_of_F hf)
    fun x hx => ek x (List.mem_append_left _ (List.mem_cons_of_mem _ hx))
  have hB : RowB J j (gOf σ E) st'.data := hH.toRowB.keep hC
    (fun x hx => ek x (List.mem_append_right _ (by revert x; decide))) (ek 50 (by decide)) fun o ho h3 =>
      hi_same hJ hcW hA hm hw3 ho h3
  have hR' : RowA J j (gOf σ E 24) (gOf σ E 25) (gOf σ E 26) := by
    rw [ek 24 (by decide), ek 25 (by decide), ek 26 (by decide)]
    exact hR
  have hkept : Kept J.m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have h17' := h17.trans (Fragment.base17 hA)
  have hab := head_als (k := k) (B := rO) hJ rfl rfl rfl rfl hB hR' h17'
  have hal := open_al (k := k) (g := gOf σ E) (d := st'.data) hab.1 (pc_load hJ rfl hC hR')
    (chunk_load hJ rfl hC hR' (by rw [ek 25 (by decide)]; exact hcb)) h101 h113
    (h27.trans (congrArg (· + _) (hC.2.2 45 (by decide)).symm))
  refine .done _ (.inr ⟨_, ek 50 (by decide), hA.next (B := rO) (σ := σ) (p := 24) (lim := dirtyAll) hm hpc
    (edgeOk2_of_edgeOkF hok) (fresh_bytesN hpre hJ.s8 hcO.k (by decide) h17' fun r hr b n hb => ?_) hal hab.2
    (fun a h => dirty_cov (H := H0) hcW hcO.k h17 (fun _ hq => hq) a h fun _ h => h)
    { hB with adr := hR', pc := hlt, op_eq := h27, pcg := h101 }⟩)
  · rw [Cut.regions_get] at hb
    have hr24 : r = 24 := by
      have : r < 25 := by
        by_contra hc'
        rw [List.getElem?_eq_none (show rO.rs.length ≤ r from Nat.le_of_not_lt hc')] at hb
        cases hb
      omega
    subst hr24
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    dsimp only
    rw [h27]
    exact ⟨by decide, hnw, fun i hi => hkept _ (hrd i hi).2, fun i hi => .inl (hrd i hi).1⟩

end

end ProverAsm.Layout.FillJob.Keccak
