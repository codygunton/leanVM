module

public import ProverAsm.Layout.FillJob.Keccak.LoopEnv
public import ProverAsm.Keccak.X64.HashMany.Bridge

/-!
# `KECCAK`'s block closure: the 4-way Keccak-f of a group

`cM1 q`: the walk gathers the group's four states into the 4-way lanes (`M1Ok`), the loop permutes them
(`Keccak.loop_ok.permute_spec`, over `lEnv`), and the machine is at `cA q` (`At2.reach`): lane `i` of state `4 q + j`
is `keccakF1600 (inp (4 q + j))`'s at `inLoc[i]` (`AAt`). The walk and the loop write only the loop's slots and the
4-way lanes (`InPW`); the registers' ghosts at `cA q` are the machine's (`regG`).
-/

namespace ProverAsm.Layout.FillJob.Keccak

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64 (gPowTablesLabel)
open ProverAsm.Layout.FillJob.Block
open ProverAsm.Model.Witness.Tables (runRows)
open ProverAsm.Contract.Layout.FillJobKeccak (code frameSize bufOff keep FrameAt)

@[expose] public section

/-! ## The registers' ghosts after the loop -/

/-- The ghosts `g`, but register `r`'s (`100 + r.idx`) the machine's at `d`. -/
def regG (d : MachineData) (g : Nat → BitVec 64) (x : Nat) : BitVec 64 :=
  match allRegs.find? (fun r => 100 + r.idx == x) with
  | some r => d.regs.get64 r
  | none => g x

theorem regG_reg (d : MachineData) (g : Nat → BitVec 64) (r : Reg64) : regG d g (100 + r.idx) = d.regs.get64 r := by
  cases r <;> rfl

theorem regG_eq (d : MachineData) (g : Nat → BitVec 64) {x : Nat} (h : x < 100 ∨ 116 ≤ x) : regG d g x = g x := by
  unfold regG
  rw [List.find?_eq_none.mpr fun r _ => by cases r <;> simp only [Reg64.idx, beq_iff_eq] <;> omega]

/-- A value of literals, regions' bases, labels and ghosts that are no register's. -/
def regFree : Sym → Bool
  | .lit _ | .ptr _ _ | .label _ => true
  | .var x => decide (x < 100 ∨ 116 ≤ x)
  | .bin _ _ a b => regFree a && regFree b
  | .un _ _ a => regFree a
  | _ => false

theorem eval_regFree [Kraken.Labels] {E1 E2 : Env} (hv : ∀ x, (x < 100 ∨ 116 ≤ x) → E1.vars x = E2.vars x)
    (hr : E1.regions = E2.regions) : ∀ {s : Sym}, regFree s = true → s.eval E1 = s.eval E2
  | .lit _, _ | .label _, _ => rfl
  | .var x, h => by
    simp only [regFree, decide_eq_true_eq] at h
    simp only [Sym.eval, hv x h]
  | .ptr _ _, _ => by simp [Sym.eval, Env.base, hr]
  | .bin op w a b, h => by
    simp only [regFree, Bool.and_eq_true] at h
    simp only [Sym.eval, eval_regFree hv hr h.1, eval_regFree hv hr h.2]
  | .un op w a, h => by
    simp only [regFree] at h
    simp only [Sym.eval, eval_regFree hv hr h]
  | .reg _, h | .load _ _ _, h | .loadx _ _ _ _, h | .retAddr, h | .vreg _ _, h
  | .tern _ _ _ _ _, h | .ite _ _ _, h => by simp [regFree] at h

/-! ## The bytes the walk and the loop write -/

/-- The frame offsets from RSP the gather and the loop write: the loop's slots and the 4-way lanes. -/
def OkW (o : Nat) : Prop :=
  (64 ≤ o ∧ o < 288) ∨ (352 ≤ o ∧ o < 608) ∨ (672 ≤ o ∧ o < 896) ∨ (1120 ≤ o ∧ o < 1280) ∨ (1760 ≤ o ∧ o < 2560)

instance (o : Nat) : Decidable (OkW o) := by unfold OkW; infer_instance

/-- A byte the gather or the loop writes: at an `OkW` offset from the start's RSP. -/
def InPW (J : Job) (a : BitVec 64) : Prop :=
  (rspOf J.m0).toNat ≤ a.toNat ∧ OkW (a.toNat - (rspOf J.m0).toNat)

/-- The cuts' words: a region-0 word misses `OkW`; every word of the regions, `regFree`. -/
theorem cA_words_ok : ∀ w ∈ (cA 0).words, regFree w.v = true ∧
    w.off + w.n ≤ sizeAt (cA 0).toCut w.r ∧ (w.r = 0 → 8 ≤ w.off ∧ ∀ i < w.n, ¬ OkW (w.off + i - 8)) := by
  decide +kernel

theorem cA_labels : (cA 0).labels.all (fun p => (cA 0).labels.lookup p.1 == some p.2) = true := by
  decide +kernel

theorem baseRs_ghosts : ∀ p ∈ baseRs, p.1 < 100 ∨ 116 ≤ p.1 := by decide

theorem cA_regs (q : Nat) : (cA q).regs = [(.rsp, .ptr 0 8), (.rax, .var 100), (.rcx, .var 102), (.rdx, .var 103),
    (.rbx, .var 101), (.rbp, .var 107), (.rsi, .var 104), (.rdi, .var 105), (.r8, .var 108), (.r9, .var 109),
    (.r10, .var 110), (.r11, .var 111), (.r12, .ptr 0 (10000 + 800 * q)), (.r13, .var 113), (.r14, .var 114),
    (.r15, .var 115)] := rfl

theorem cA_vregs (q : Nat) : (cA q).vregs = [RegMm.mm12, .mm6, .mm5, .mm7, .mm8].map fun r => (r, mkLanes 8
    (.vreg r)) :=
  rfl

section
variable [Host] {k : Nat} {J : Job}

/-- **`Common` after a run that writes only frame bytes** off the live slots, the ghosts `keepG` kept. -/
theorem common_frame {d1 d2 : MachineData} {g : Nat → BitVec 64} (hC : Common J g d1) {W : BitVec 64 → Prop}
    (hW : ∀ p, W p → InFrameB J.m0 frameSize p)
    (hWk : ∀ o ∈ keep, ∀ i < o.2, ¬ W (rspOf J.m0 + BitVec.ofNat 64 (o.1 + i)))
    (hso : SameOutside d1.dmem d2.dmem W) (hdf : d2.df = d1.df)
    {g' : Nat → BitVec 64} (hg : ∀ x ∈ keepG, g' x = g x) : Common J g' d2 :=
  ⟨⟨fun p hp => (hso p fun h => hp (.inr (hW p h))).trans (hC.1.1 p hp),
    fun o ho i hi => (hso _ (hWk o ho i hi)).trans (hC.1.2 o ho i hi)⟩, hdf.trans hC.2.1,
    fun x hx => (hg x hx).trans (hC.2.2 x hx)⟩

/-- An `InPW` byte is no live slot's. -/
theorem InPW.off_keep (hJ : Start J) : ∀ o ∈ keep, ∀ i < o.2, ¬ InPW J (rspOf J.m0 + BitVec.ofNat 64 (o.1 + i)) := by
  intro o ho i hi ⟨h1, h2⟩
  have hb : ∀ o ∈ keep, o.1 + o.2 ≤ frameSize := shape.keep_le
  rw [frame_off_toNat hJ (by have := hb o ho; omega)] at h2
  unfold OkW at h2
  simp only [keep, List.mem_cons, List.not_mem_nil, or_false] at ho
  rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only at hi h2 <;> omega

/-- **What the 4-way loop accesses**: the frame and its tables. -/
theorem lEnv_in {m : MachineData} (hr : rspOf m = rspOf J.m0) :
    (∀ q, (lEnv m).Rd q → J.Rd shape q) ∧ ∀ q, (lEnv m).Wr q → J.Wr shape q := by
  have hT : ∀ t ∈ loopTables, ∀ i < t.2.length, J.Rd shape ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) :=
    fun t ht i hi => .inl (.inl (table_reads (loopTables_mem t ht) hi))
  have T0 := hT mask0T (by simp [loopTables])
  have T1 := hT mask1T (by simp [loopTables])
  have T2 := hT _ (show (ProverAsm.Statement.Keccak.rcLabel, ProverAsm.Statement.Keccak.rcBytes) ∈ loopTables by
    simp [loopTables])
  rw [mask0T_label, mask0T_len] at T0
  rw [mask1T_label, mask1T_len] at T1
  rw [show ProverAsm.Statement.Keccak.rcBytes.length = 192 by decide +kernel] at T2
  have hF : ∀ i < frameSize, J.Wr shape (rspOf m + BitVec.ofNat 64 i) := fun i hi => .inr (hr ▸ inRange_off _ hi)
  refine ⟨Env.rd_sub fun r b n h i hi => ?_, Env.wr_sub fun r b n h hro i hi => ?_⟩
  · rcases r with _ | _ | _ | _ | r <;>
      simp only [lEnv, Env.ofMachine, lRegions, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq, List.getElem?_nil, reduceCtorEq] at h
    · obtain ⟨rfl, rfl⟩ := h; exact .inr (hF i hi)
    · obtain ⟨rfl, rfl⟩ := h; exact T2 i hi
    · obtain ⟨rfl, rfl⟩ := h; exact T0 i hi
    · obtain ⟨rfl, rfl⟩ := h; exact T1 i hi
  · rcases r with _ | _ | _ | _ | r <;>
      simp only [lEnv, Env.ofMachine, lRegions, List.getElem?_cons_zero, List.getElem?_cons_succ,
        Option.some.injEq, Prod.mk.injEq, List.getElem?_nil, reduceCtorEq] at h
    · obtain ⟨rfl, rfl⟩ := h; exact hF i hi
    · exact absurd (show 1 ∈ [1, 2, 3] by decide) hro
    · exact absurd (show 2 ∈ [1, 2, 3] by decide) hro
    · exact absurd (show 3 ∈ [1, 2, 3] by decide) hro

/-- An `InPW` byte is a frame byte. -/
theorem InPW.frame (hJ : Start J) {a : BitVec 64} (h : InPW J a) : InFrameB J.m0 frameSize a := by
  have hpre := hJ.pre
  have hnw : NoWrap (rspOf J.m0) frameSize := hpre.2.2.2.2.2.2.2.2.1
  have h8 : 8 ≤ (rspOf J.m0).toNat := by have := hpre.2.2.2.2.1.1; have := hJ.s8; omega
  have hfnw := hJ.frame_noWrap
  unfold NoWrap at hfnw hnw
  obtain ⟨h1, h2⟩ := h
  unfold InFrameB
  rw [ProverX64V3Clmul.Runtime.inRange_iff hfnw, Fragment.fragBase_toNat h8]
  unfold OkW at h2
  simp only [frameSize] at hnw ⊢
  omega

/-- A frame byte from `3592` on is no `InPW` byte. -/
theorem not_inPW_hi (hJ : Start J) {o : Nat} (ho : o < frameSize) (h3 : 2560 ≤ o) :
    ¬ InPW J (rspOf J.m0 + BitVec.ofNat 64 o) := fun ⟨_, h⟩ => by
  rw [frame_off_toNat hJ ho] at h
  unfold OkW at h
  omega

/-- **Lane `j` at `L` after the loop** is the loop's lane: its register's lane, or the word its slot loads. -/
theorem locIs_envOf {E : Env} {d : MachineData} (h0 : E.base 0 = rspOf J.m0) (hmem : E.mem0 = d.dmem)
    (hz : ∀ r, E.zmms r = d.zmms.get512 r) (L : ProverAsm.Keccak.X64.Loc) (j : Nat) :
    LocIs J d L j (UInt64.ofBitVec ((ProverAsm.Keccak.X64.inSym j L).eval E)) := by
  cases L with
  | reg r =>
    show lane64 (d.zmms.get512 r) j = (UInt64.ofBitVec (lane64 (E.zmms r) j)).toBitVec
    rw [hz, UInt64.toBitVec_ofBitVec]
  | slot o =>
    show loadW d (rspOf J.m0 + BitVec.ofNat 64 (o + 8 * j)) = (UInt64.ofBitVec (E.load 0 (o + 8 * j) 8)).toBitVec
    rw [UInt64.toBitVec_ofBitVec]
    unfold loadW Env.load
    rw [h0, hmem]
    congr 2
    exact List.map_congr_left fun u _ => by rw [add_off]

/-- **The words of `cA q`** after the gather and the loop: as at `cM1 q`, the bytes written only `InPW`'s. -/
theorem cA_words {q : Nat} {g : Nat → BitVec 64} {st : MachineState} {P : (Nat → BitVec 64) → MachineData → Prop}
    (hJ : Start J) (hA : At2 k J.m0 8 J.Out H0 (cM1 q) P g st) {d2 : MachineData} {g' : Nat → BitVec 64}
    (hg' : ∀ x, (x < 100 ∨ 116 ≤ x) → g' x = g x)
    (hs : ∀ a, ¬ InPW J a → d2.dmem.get? a = st.data.dmem.get? a) :
    ∀ w ∈ (cA q).words, ∀ i < w.n, d2.dmem.get? (((cA q).envAt k g' d2).base w.r + BitVec.ofNat 64 (w.off + i)) =
      some (Sym.byteOf (w.v.eval ((cA q).envAt k g' d2)) i) := by
  have hpre := hJ.pre
  have h8 : 8 ≤ (rspOf J.m0).toNat := by have := hpre.2.2.2.2.1.1; have := hJ.s8; omega
  have hfnw := hJ.frame_noWrap
  have hfb := Fragment.fragBase_toNat h8
  have hR : ((cA q).envAt k g' d2).regions = ((cM1 q).envAt k g st.data).regions :=
    ProverAsm.Keccak.X64.HashMany.regions_eq (A := cM1 q) (B := cA q) rfl fun p hp => hg' p.1 (baseRs_ghosts p hp)
  have hr0 := Fragment.region0 hA (size := frameSize) rfl st.data
  intro w hw i hi
  obtain ⟨hfree, hsz, h0w⟩ := cA_words_ok w hw
  have hb := hA.m.known w hw i hi
  have hbase : ((cA q).envAt k g' d2).base w.r = ((cM1 q).envAt k g st.data).base w.r := by
    unfold Env.base
    rw [hR]
  rw [hbase, eval_regFree (E2 := (cM1 q).envAt k g st.data) (fun x hx => hg' x hx) hR hfree, hs _ ?_]
  · exact hb
  obtain ⟨b, sz, hbr, hszr⟩ := regions_of_sizeAt (g := g) hsz (by omega)
  have hbr' : ((cM1 q).envAt k g st.data).regions[w.r]? = some (b, sz) := hbr
  have hnwr := hA.wf.noWrap _ _ _ hbr'
  rw [Env.base_eq hbr']
  have hto : (b + BitVec.ofNat 64 (w.off + i)).toNat = b.toNat + (w.off + i) := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have : w.off + i < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (by omega)]
  rintro ⟨h1, h2⟩
  rw [hto] at h1 h2
  unfold NoWrap at hfnw
  by_cases hr : w.r = 0
  · obtain ⟨h8w, hok⟩ := h0w hr
    rw [hr, hr0, Option.some.injEq, Prod.mk.injEq] at hbr'
    obtain ⟨rfl, -⟩ := hbr'
    rw [hfb] at h2
    exact hok i hi (by rwa [show (rspOf J.m0).toNat - 8 + (w.off + i) - (rspOf J.m0).toNat = w.off + i - 8 by omega]
      at h2)
  · have hd := hA.wf.disjointOf 0 w.r _ _ _ _ (by show 0 ∉ roBase; decide) (Ne.symm hr) hr0 hbr'
    rw [hfb] at hd
    unfold OkW at h2
    simp only [frameSize] at hd hfnw
    omega

omit [Host] in
theorem keepG_regFree : ∀ x ∈ keepG, x < 100 ∨ 116 ≤ x := by decide

omit [Host] in
theorem postW_regFree : ∀ x ∈ [1006, 1007, 1040, 1043, 1117], x < 100 ∨ 116 ≤ x := by decide

/-- **`cM1 q`'s step to `cA q`**: the gather (`M1Ok`), then the 4-way Keccak-f (`loop_ok.permute_spec`). -/
theorem step_cM1_of (hJ : Start J) (hp : Placed code k) {q : Nat} {lv : List Leaf}
    (hw : run code jt cuts (cM1 q).i (cM1 q).S = some lv) (hck : M1Ok q lv = true)
    {g : Nat → BitVec 64} {st : MachineState} (hA : At2 k J.m0 8 J.Out H0 (cM1 q) (GrAt J q true) g st) :
    Eventually (J.tr shape) (fun st' => ∃ g', At2 k J.m0 8 J.Out H0 (cA q) (AAt J q) g' st') st := by
  obtain ⟨hO, hq4, h101, h114, -⟩ := hA.p
  obtain ⟨hC, hlt, hW, -⟩ := hO.1
  have hpre := hJ.pre
  obtain ⟨-, hn32, -⟩ := Job.n_bounds hJ hlt
  have hnw : NoWrap (rspOf J.m0) frameSize := hpre.2.2.2.2.2.2.2.2.1
  have h8 : 8 ≤ (rspOf J.m0).toNat := by have := hpre.2.2.2.2.1.1; have := hJ.s8; omega
  have h32 : (rspOf J.m0).toNat % 32 = 0 := hpre.1.1
  have hmap : Mapped J.m0.dmem (rspOf J.m0) frameSize := hpre.2.2.2.2.2.2.2.1
  have hkg := hC.2.2
  have hr0 := Fragment.region0 hA (size := frameSize) rfl st.data
  have hfb := Fragment.fragBase_toNat h8
  have hck' := List.all_eq_true.mp hck
  refine walkK hp hJ (by kc) hA hw (allOf_of_forall fun lf hlf => ?_) (allOf_of_forall fun lf hlf st1 hH => ?_)
  · have h := hck' lf hlf
    simp only [Bool.and_eq_true] at h
    rw [beq_iff_eq.mp h.1.1.1.1.1.1.1.1.1.1.1]
    trivial
  obtain ⟨hm, -, hpc⟩ := hH
  have h := hck' lf hlf
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hs, hrax⟩, hrcx⟩, hrsp⟩, hrbx⟩, hrbp⟩, hr14⟩, hr12⟩, hL⟩, hP⟩, hwb⟩, -⟩ := h
  rw [beq_iff_eq] at hs hrax hrcx hrsp hrbx hr14 hr12
  rw [hs] at hpc
  set E := (cM1 q).envAt k g st.data with hE
  have hE0 : E.base 0 = Fragment.fragBase J.m0 := Env.base_eq hr0
  have hrsp1 : rspOf st1.data = rspOf J.m0 := by
    rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 8) hrsp]
    show E.base 0 + BitVec.ofInt 64 8 = _
    rw [hE0]
    exact BitVec.sub_add_cancel _ _
  -- the bytes the walk writes
  have hW1 : ∀ a, InLim E [(0, 72, 296), (0, 360, 552), (0, 680, 904), (0, 1768, 2568)] a → InPW J a := by
    rintro a ⟨p, hp, b, sz, hb, h1, h2⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
    · rw [hr0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      simp only at h1 h2
      rw [hfb] at h1 h2
      refine ⟨by omega, ?_⟩
      unfold OkW
      omega
  have hso1 : SameOutside st.data.dmem st1.data.dmem (InPW J) :=
    (hm.sameOutside_within hA.wf hwb).mono fun a h => hW1 a h
  have hk1 : Kept J.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  -- the loop's tables at `st1`
  have hTab := hJ.loopTables
  have hrd : ∀ t ∈ loopTables, ∀ i < t.2.length, st1.data.dmem.get? ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) =
      J.m0.dmem.get? ((Kraken.label! t.1).toBitVec + BitVec.ofNat 64 i) := fun t ht i hi => by
    have hr : FillReads .keccak J.y J.a _ := table_reads (loopTables_mem t ht) hi
    rw [hso1 _ fun h => not_fillJ_of_frame hpre hJ.s8 (InPW.frame hJ h) (fillJ_of_reads hr)]
    exact Block.reads_same hpre hJ.s8 (by kc) hA hr
  have hBytes : ∀ t ∈ loopTables, BytesAt st1.data.dmem (Kraken.label! t.1).toBitVec t.2 :=
    fun t ht i hi => (hrd t ht i hi).trans ((hTab t ht).1.1 i hi)
  have hm0T : mask0T ∈ loopTables := List.mem_cons_self
  have hm1T : mask1T ∈ loopTables := List.mem_cons_of_mem _ List.mem_cons_self
  have hrcT : (ProverAsm.Statement.Keccak.rcLabel, ProverAsm.Statement.Keccak.rcBytes) ∈ loopTables :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have hb0 := hBytes mask0T hm0T
  have hb1 := hBytes mask1T hm1T
  have ha0 := (hTab mask0T hm0T).1.2
  have ha1 := (hTab mask1T hm1T).1.2
  rw [mask0T_label] at hb0 ha0
  rw [mask1T_label] at hb1 ha1
  have hal0 : ProverAsm.Statement.tableAlign maskLabel0 = 32 := by decide
  have hal1 : ProverAsm.Statement.tableAlign maskLabel1 = 32 := by decide
  rw [hal0] at ha0
  rw [hal1] at ha1
  have hm0 : Match (lEnv st1.data) (startA 0) st1.data :=
    match_lEnv (by rw [hrsp1]; exact h32) (hm.regs .rax _ hrax) (hm.regs .rcx _ hrcx) hb0 hb1 ha0 ha1
  have hwfL : (lEnv st1.data).WFRo := by
    refine lEnv_wf (by rw [hrsp1]; exact fun i hi => hk1 _ (hmap i hi)) (by rw [hrsp1]; exact hnw) fun t ht =>
      ⟨fun i hi => hk1 _ ((hTab t ht).2.1 i hi), (hTab t ht).2.2.1, ?_⟩
    have hap : Apart (Fragment.fragBase J.m0) (frameSize + 8) _ _ := frame_apart_bytes hpre hJ.s8
        (List.length_pos_iff.mpr (loopTables_ne t ht)) (hTab t ht).2.2.1
      fun i hi => .inl (fillJ_of_reads (table_reads (loopTables_mem t ht) hi))
    rw [hrsp1]
    unfold Apart at hap ⊢
    rw [hfb] at hap
    simp only [frameSize] at hap ⊢
    omega
  -- the lanes and their parities at the loop's head
  have hlane : ∀ i (hi : i < 25), ∀ j < 4,
      (ProverAsm.Keccak.X64.inSym j inLoc[i]).eval (lEnv st1.data) = (grLane q j i).eval E :=
    fun i hi j hj => lanes_lEnv hm hr0 (by rw [hrsp1]; exact (BitVec.sub_add_cancel _ _).symm) hL i hi hj
  have hval : ∀ j < 4, ∀ i < 25, (grLane q j i).eval E = ((J.inp (4 * q + j)).toList.getD i 0).toBitVec :=
    fun j hj i hi => grLane_eval hE0 rfl hi (by
      have h := hO.2.2.1 (4 * q + j) (by have : J.n ≤ 32 := hn32; omega)
      rw [show 9992 + 200 * (4 * q + j) = 9992 + 800 * q + 200 * j by omega,
        show J.outp (4 * q) (4 * q + j) = J.inp (4 * q + j) by
          unfold Job.outp; simp only [show ¬ 4 * q + j < 4 * q by omega, ↓reduceIte]] at h
      exact h)
  have hparV := parV_lEnv hlane (pars_lEnv hm hP)
  have hpc' : st1.pc = Host.addrOf (k + loop.off) := hpc
  have hst : st1 = ⟨st1.data, Host.addrOf (k + loop.off)⟩ := by
    obtain ⟨d, pc⟩ := st1
    exact congrArg _ hpc'
  rw [hst]
  obtain ⟨hRd, hWr⟩ := lEnv_in hrsp1
  refine (((loop_ok.permute_spec hp hwfL (lEnv_rc (hBytes _ hrcT)) hm0 hparV).accMono hRd hWr).of_imp
    (J.lift shape)).monoR fun st2 h2 => ?_
  obtain ⟨-, -, hm2, hpc2, hL2, -, hk2, hso2, hdf2, hkr2⟩ := h2
  -- the bytes the loop writes
  have hW2 : ∀ a, InLim (lEnv st1.data) permLim a → InPW J a := by
    rintro a ⟨p, hp, b, sz, hb, h1, h2⟩
    simp only [permLim, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl <;>
    · rw [show (lEnv st1.data).regions[0]? = some (rspOf st1.data, frameSize) from rfl, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      simp only at h1 h2
      rw [hrsp1] at h1 h2
      refine ⟨by omega, ?_⟩
      unfold OkW
      omega
  have hso : SameOutside st.data.dmem st2.data.dmem (InPW J) :=
    (hso1.trans (hso2.mono fun a h => hW2 a h)).mono fun a h => h.elim id id
  have hk : Kept st.data.dmem st2.data.dmem := (hm.kept_ro hA.wf).trans hk2
  set g' := regG st2.data g with hg'
  have hg'e : ∀ x, (x < 100 ∨ 116 ≤ x) → g' x = g x := fun x hx => regG_eq _ _ hx
  have hR : ((cA q).envAt k g' st2.data).regions = E.regions :=
    ProverAsm.Keccak.X64.HashMany.regions_eq (A := cM1 q) (B := cA q) rfl fun p hp => hg'e p.1 (baseRs_ghosts p hp)
  have hbaseEq : ∀ r, ((cA q).envAt k g' st2.data).base r = E.base r := fun r => by
    unfold Env.base
    rw [hR]
  have hkeep : ∀ r ∈ keepRegs, st2.data.regs.get64 r = st1.data.regs.get64 r := hkr2
  have hrspE : ((cA q).envAt k g' st2.data).base 0 = Fragment.fragBase J.m0 := (hbaseEq 0).trans hE0
  refine ⟨g', ProverAsm.Keccak.X64.HashMany.At2.reach hA (B := cA q) (hpc2.trans rfl) rfl rfl rfl
    (fun p hp => hg'e p.1 (baseRs_ghosts p hp)) (fun j hj => hg'e j (.inl (by omega))) hk hso ?_ ?_ ?_⟩
  · rintro a (h | h | h)
    · exact .inl (inLim_keep (A := cM1 q) (B := cA q) rfl rfl (hg'e 17 (by decide)) h)
    · exact h.elim
    · obtain ⟨h1, h2⟩ := h
      refine .inl ⟨(0, 0, 51496), List.mem_cons_self, Fragment.fragBase J.m0, frameSize + 8, ?_, ?_, ?_⟩
      · show ((cA q).regions g')[0]? = _
        rw [Cut.regions_get]
        show some (g' 17, frameSize + 8) = _
        rw [hg'e 17 (by decide), Fragment.base17 hA]
      · simp only
        rw [hfb]
        omega
      · simp only
        rw [hfb]
        unfold OkW at h2
        omega
  · refine Cut2.match_of (fun p hp => ?_) (cA_words hJ hA hg'e fun a ha => hso a ha) (fun p hp => ?_)
      (fun p hp => absurd hp List.not_mem_nil) (fun p hp => ?_) (align_ok h32 h8 hnw hrspE)
    · rw [cA_regs] at hp
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · show st2.data.regs.get64 .rsp = ((cA q).envAt k g' st2.data).base 0 + BitVec.ofInt 64 8
        rw [hm2.regs .rsp _ rfl, hrspE]
        show rspOf st1.data + BitVec.ofInt 64 0 = _
        rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, hrsp1]
        exact (BitVec.sub_add_cancel _ _).symm
      · exact (regG_reg st2.data g .rax).symm
      · exact (regG_reg st2.data g .rcx).symm
      · exact (regG_reg st2.data g .rdx).symm
      · exact (regG_reg st2.data g .rbx).symm
      · exact (regG_reg st2.data g .rbp).symm
      · exact (regG_reg st2.data g .rsi).symm
      · exact (regG_reg st2.data g .rdi).symm
      · exact (regG_reg st2.data g .r8).symm
      · exact (regG_reg st2.data g .r9).symm
      · exact (regG_reg st2.data g .r10).symm
      · exact (regG_reg st2.data g .r11).symm
      · rw [hkeep .r12 (by simp [keepRegs]), hm.regs .r12 _ hr12]
        show E.base 0 + _ = ((cA q).envAt k g' st2.data).base 0 + _
        rw [hbaseEq]
      · exact (regG_reg st2.data g .r13).symm
      · exact (regG_reg st2.data g .r14).symm
      · exact (regG_reg st2.data g .r15).symm
    · have hl := List.all_eq_true.mp cA_labels p hp
      rw [beq_iff_eq] at hl
      show ((cA q).envAt k g' st2.data).base p.2 = _
      rw [hbaseEq]
      exact hA.m.labels p.1 p.2 hl
    · rw [cA_vregs] at hp
      simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl <;>
      · intro j hj
        have hj8 : j < 8 := by have : 64 * j < 512 := hj; omega
        show _ = Sym.eval _ (vlaneAt (mkLanes 8 (vreg _)) j)
        rw [vlaneAt_mkLanes]
        simp only [hj8, ↓reduceIte]
        rfl
  · have hC2 : Common J g' st2.data := common_frame hC (fun p hp => InPW.frame hJ hp) (InPW.off_keep hJ) hso
      (hdf2.trans hm.df) fun x hx => hg'e x (keepG_regFree x hx)
    have hs2 : ∀ o, o < frameSize → 3592 ≤ o → st2.data.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 o) =
        st.data.dmem.get? (rspOf J.m0 + BitVec.ofNat 64 o) := fun o ho h3 => hso _ (not_inPW_hi hJ ho (by omega))
    refine ⟨OAt.keep hO hC2 (hW.keep fun x hx => (by
      rcases (show x ∈ [1006, 1007, 1040, 1043, 1117] ∨ x = 107 by simpa [or_assoc] using hx) with hx | rfl
      · exact hg'e x (postW_regFree x hx)
      · exact (regG_reg st2.data g .rbp).trans ((hkeep .rbp (by simp [keepRegs])).trans
          (hm.regs .rbp _ (beq_iff_eq.mp hrbp))))) hs2, hq4, ?_, ?_, fun i j hj => ?_⟩
    · exact (regG_reg st2.data g .rbx).trans ((hkeep .rbx (by simp [keepRegs])).trans
          ((hm.regs .rbx _ hrbx).trans h101))
    · exact (regG_reg st2.data g .r14).trans ((hkeep .r14 (by simp [keepRegs])).trans
          ((hm.regs .r14 _ hr14).trans h114))
    · have e : ProverAsm.Model.Keccak.proj ⟨j, hj⟩
          (ProverAsm.Keccak.X64.lanesV (ProverAsm.Keccak.X64.envOf (lEnv st1.data) st2.data) inLoc) =
          LeanVM.Semantics.keccakF1600 (J.inp (4 * q + j)) :=
        (hL2 ⟨j, hj⟩).trans (congrArg _ (proj_lanesV (st := fun j => J.inp (4 * q + j)) hlane hval ⟨j, hj⟩))
      have hv : (LeanVM.Semantics.keccakF1600 (J.inp (4 * q + j)))[i] = UInt64.ofBitVec
          ((ProverAsm.Keccak.X64.inSym j inLoc[i]).eval (ProverAsm.Keccak.X64.envOf (lEnv st1.data) st2.data)) := by
        rw [← e, Fin.getElem_fin, ProverAsm.Model.Keccak.proj_getElem]
        simp [ProverAsm.Keccak.X64.lanesV]
      rw [hv]
      exact locIs_envOf ((show (ProverAsm.Keccak.X64.envOf
          (lEnv st1.data) st2.data).base 0 = rspOf st1.data from rfl).trans
        hrsp1) rfl (fun _ => rfl) _ j

/-- **`cM1 q`'s step**, from its walk. -/
theorem step_cM1 (hJ : Start J) (hp : Placed code k) {fact : Job → Nat → (Nat → BitVec 64) → MachineData → Prop}
    (hf : FactOk fact) {q : Nat} (hq : q < 8) {lv : List Leaf} (hw : run code jt cuts (cM1 q).i (cM1 q).S = some lv)
    (hck : M1Ok q lv = true) : StepOk fact k J (68 + 4 * q) := by
  intro g st hA
  rw [node_cM1 q hq, hf J _ (by omega), preFact_cM1 J hq] at hA
  refine (step_cM1_of hJ hp hw hck hA).monoR fun st' ⟨g', h⟩ => .inr ⟨70 + 4 * q, g', ?_, ?_⟩
  · rw [node_cA q hq, hf J _ (by omega), preFact_cA J hq]
    exact h
  · simp only [μ, preCuts_length, show 70 + 4 * q < 100 by omega, show 68 + 4 * q < 100 by omega, ↓reduceIte]
    omega

/-- **The groups' 4-way Keccak-f's steps**, groups `0` to `7`. -/
theorem steps_cM1 (hJ : Start J) (hp : Placed code k) {fact : Job → Nat → (Nat → BitVec 64) → MachineData → Prop}
    (hf : FactOk fact) : ∀ q < 8, StepOk fact k J (68 + 4 * q) := by
  intro q hq
  interval_cases q
  · exact step_cM1 hJ hp hf (by decide) wM1_0 (chk_cM10 _ wM1_0)
  · exact step_cM1 hJ hp hf (by decide) wM1_1 (chk_cM11 _ wM1_1)
  · exact step_cM1 hJ hp hf (by decide) wM1_2 (chk_cM12 _ wM1_2)
  · exact step_cM1 hJ hp hf (by decide) wM1_3 (chk_cM13 _ wM1_3)
  · exact step_cM1 hJ hp hf (by decide) wM1_4 (chk_cM14 _ wM1_4)
  · exact step_cM1 hJ hp hf (by decide) wM1_5 (chk_cM15 _ wM1_5)
  · exact step_cM1 hJ hp hf (by decide) wM1_6 (chk_cM16 _ wM1_6)
  · exact step_cM1 hJ hp hf (by decide) wM1_7 (chk_cM17 _ wM1_7)

end

end

end ProverAsm.Layout.FillJob.Keccak
