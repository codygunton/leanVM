module

public import ProverX64V3Clmul.Execute.SegRun.Top.LaunchFence
public import ProverX64V3Clmul.Execute.SegRun.Top.Merge.HeldFree
public import ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.TabScan
public import ProverAsm.Whir.X64.FoldRows.Vars
import all ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2.Walks

/-!
# `segments::run`'s part a2 (x86-64): a bucket of the arguments' table against memory's cell

- `blk_eval`, `noblk_a`, `noblk_b`: the table's block as the code computes it (`ctrl - off - 48`), and the two tests
  for no block, which fail;
- `hk_step`: the bucket (1399): its cell past `used` against an unwritten one, or the page (1406); the page's bounds
  check holds;
- `hp_step`: the comparison with memory's cell (1406).

A difference frees the block (1541) and goes to 1545 with `¬ AllEq`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Execute (Mem Cell)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Segments (memCell)
open ProverAsm.Runtime.HashTable (RawTable)
open ProverX64V3Clmul.Execute.Ends (cT_eval ofNat_eq_zero)
open ProverX64V3Clmul.Execute.WalkMem (MemHdrs walkFrame)
open ProverX64V3Clmul.Execute.SegRun (cellAddr cellBytes pageCells)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Back.Get (load_of shr16 off32 eq64)
open ProverX64V3Clmul.Execute.SegRun.Top.Merge (Scan Bkt CellVals cond_ne32 cond_ne64 cond_eqv cond_c1 cond_c2 cond_state
  cond_used cond_page memCell_ge memCell_lt mapOffS eval_mapOff mapOff_sum mapOff_ptr zext8_state)

@[expose] public section

/-- The control bytes' offset in the block, less 48. -/
def offS : Sym :=
  .bin .and .W64 (.bin .add .W64 (.bin .mul .W64 (.var 254) (.lit 8))
    (.bin .mul .W64 (.bin .mul .W64 (.var 254) (.lit 8)) (.lit 4))) (.lit 18446744073709551600)

/-- The table's block. -/
def blkS : Sym := .bin .add .W64 (.lit 18446744073709551568) (.bin .sub .W64 (.var 253) offS)

/-- At 1406: the bucket's cell is below `used`, at the ghost 268. -/
def PageQ (mm : Mem GPow) (hd : MemHdrs) (ctrl : BitVec 64) (T : RawTable Nat Cell) (G j0 v i : Nat)
    (g : Nat → BitVec 64) : Prop :=
  BucketQ mm ctrl T G j0 v i g ∧ T.key i < mm.used ∧ g 268 = cellAddr hd.pg (T.key i)

end

public section

variable [Host] {X : Px a2Fx} {nb : List Region} {g : Nat → BitVec 64} {st : MachineState} {mm : Mem GPow} {hd : MemHdrs}
  {ctrl : BitVec 64} {T : RawTable Nat Cell} {R : MachineState → Prop} {G j0 v i : Nat} {d : DataMem} {E : Env}

/-! ## The block -/

/-- The block's size is below `2^64`. -/
theorem TabD.size (D : TabD ctrl T nb d) (h0 : T.mask ≠ 0) {σ : RtState}
    (hS : Since X.c X.tb (X.bl ++ X.own) X.σ0 X.d0 nb σ d) : 40 * (T.mask + 1) + T.mask + 1 + 16 < 2 ^ 64 := by
  obtain ⟨-, hw, hb0, -⟩ := hS.sofar.apart.2.2 _ (hS.live (b := tabBlk 40 ctrl T.mask) (by
    rw [(D.nb_eq h0).2]
    exact List.mem_singleton_self _))
  have h1 : (tabBlk 40 ctrl T.mask).1.toNat ≠ 0 := fun h ↦ hb0 (BitVec.eq_of_toNat_eq (h.trans rfl))
  have h2 : (tabBlk 40 ctrl T.mask).1.toNat + (40 * (T.mask + 1) + T.mask + 1 + 16) ≤ 2 ^ 64 := hw
  omega

/-- The offset's value. -/
theorem TabD.off (D : TabD ctrl T nb d) (h0 : T.mask ≠ 0) {σ : RtState}
    (hS : Since X.c X.tb (X.bl ++ X.own) X.σ0 X.d0 nb σ d) (h254 : E.vars 254 = BitVec.ofNat 64 T.mask) :
    (offS.eval E).toNat = 40 * (T.mask + 1) - 48 := by
  obtain ⟨e, he⟩ := D.shape.pow2
  exact eval_mapOff (E := { E with vars := fun _ ↦ E.vars 254 }) h254 he (D.nb_eq h0).1 (D.size h0 hS)

/-- **The block's address.** -/
theorem TabD.blk_eval (D : TabD ctrl T nb d) (h0 : T.mask ≠ 0) {σ : RtState}
    (hS : Since X.c X.tb (X.bl ++ X.own) X.σ0 X.d0 nb σ d) (h253 : E.vars 253 = ctrl)
    (h254 : E.vars 254 = BitVec.ofNat 64 T.mask) : blkS.eval E = (tabBlk 40 ctrl T.mask).1 := by
  show BinOp.apply .add .W64 (BitVec.ofNat 64 18446744073709551568) (BinOp.apply .sub .W64 (E.vars 253)
      (offS.eval E)) =
    ctrl - BitVec.ofNat 64 (40 * (T.mask + 1))
  rw [ProverX64V3Clmul.Trace.add_apply, Merge.sub_apply64, h253]
  exact mapOff_ptr ctrl (D.off h0 hS h254) (D.nb_eq h0).1 (D.size h0 hS)

omit [Host] in
/-- The mask is not zero. -/
theorem noblk_a [Host] {E : Env} (h0 : T.mask ≠ 0) (hlt : T.mask < 2 ^ 64)
    (h254 : E.vars 254 = BitVec.ofNat 64 T.mask) :
    (SBool.cmp .eq .W64 (.bin .and .W64 (.var 254) (.var 254)) (.lit 0)).eval E ≠ true := fun h ↦ by
  have e : (SBool.cmp .eq .W64 (.bin .and .W64 (.var 254) (.var 254)) (.lit 0)).eval E = decide (E.vars 254 = 0) :=
    cT_eval _ (.var 254)
  rw [e, h254, decide_eq_true_eq] at h
  exact h0 ((ofNat_eq_zero hlt).1 h)

/-- The block has bytes. -/
theorem TabD.noblk_b (D : TabD ctrl T nb d) (h0 : T.mask ≠ 0) {σ : RtState}
    (hS : Since X.c X.tb (X.bl ++ X.own) X.σ0 X.d0 nb σ d) (h254 : E.vars 254 = BitVec.ofNat 64 T.mask) :
    (SBool.cmp .eq .W64 (.bin .add .W64 offS (.var 254)) (.lit 18446744073709551551)).eval E ≠ true := fun h ↦ by
  have h' : CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (offS.eval E) (E.vars 254))
      (BitVec.ofNat 64 18446744073709551551) =
      true := h
  rw [ProverX64V3Clmul.Trace.add_apply, h254] at h'
  simp only [CmpOp.apply, low_W64, beq_iff_eq] at h'
  exact mapOff_sum (by norm_num) (D.off h0 hS h254) (D.nb_eq h0).1 (D.size h0 hS) h'

/-! ## The bucket (1399) -/

omit [Host] in
theorem free_Hk : stFree none hk.S = true := by
  decide +kernel

/-- **A walk whose calls are refuted by their conditions.** -/
theorem _root_.NativeRustcX64.Sym.Cfg.At2.walkC {k : Nat} {m0 : MachineData} {fsz : Nat} {Out : BitVec 64 → Prop}
    {H : (Nat → BitVec 64) → BitVec 64 → Prop} {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {rel : Option (BitVec 64 → Prop)} {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat}
    {c : Nat} (hp : PlacedBut c code k) [F : FenceAt c code jt cuts] (hA : At2 k m0 fsz Out H A P g st rel) (hS : stFree none A.S = true) {lv : List Leaf}
    (hw : run code jt cuts A.i A.S = some lv)
    (hret : AllOf (fun lf ↦ CondsOk (A.envAt k g st.data) lf.conds → lf.stop.RetOk (A.envAt k g st.data) k) lv)
    (cont : AllOf (fun lf ↦ ∀ st', lf.Holds (A.envAt k g st.data) k st' → Eventually (step1 Host.exe) R st') lv)
    (hi : A.i ∉ F.B := by first | decide +kernel | exact of_decide_eq_true rfl) :
    Eventually (step1 Host.exe) R st := At2.walkRetB (hi := hi) hp hA hS hw A.ret hret cont

/-- **The bucket's fields** at a template with its window as region 13. -/
theorem bucket_loads {C : Cut2} (hD : TabD ctrl T nb st.data.dmem) (B : Bkt T ctrl (ren g) G v i) (hi : i ≤ T.mask)
    (hf : T.Full i) (hb : (C.envAt X.c.k g st.data).base 13 = g 264) :
    (Sym.load 13 0 4).eval (C.envAt X.c.k g st.data) = BitVec.ofNat 64 (T.key i) ∧ T.key i < 2 ^ 32 ∧
      CellVals (T.val i) ((Sym.load 13 8 8).eval (C.envAt X.c.k g st.data))
        ((Sym.load 13 16 8).eval (C.envAt X.c.k g st.data)) ((Sym.load 13 24 8).eval (C.envAt X.c.k g st.data))
        ((Sym.load 13 32 4).eval (C.envAt X.c.k g st.data)) ((Sym.load 13 36 1).eval (C.envAt X.c.k g st.data)) := by
  obtain ⟨h1, h2⟩ := hD.entry i hi hf
  have e : ctrl - BitVec.ofNat 64 (40 * (i + 1)) = g 264 := B.win.symm
  rw [e] at h1 h2
  have h1' : WordAt st.data.dmem (g 264 + BitVec.ofNat 64 0) 4 (T.key i) := by
    rw [show g 264 + BitVec.ofNat 64 0 = g 264 from BitVec.add_zero _]
    exact h1
  exact ⟨load_of hb h1', Merge.wordAt4_lt h1, CellVals.of_load (o := 8) hb h2⟩

/-- **A difference**: the block at the ghost 269 is freed (1541), then 1545. -/
theorem fail_next (hX : X.Ok) (hfree : FreeSpec X.c.rt (X.c.S + walkFrame)) {A : Cut2} {Q : (Nat → BitVec 64) → Prop}
    (hA : X.At A nb (TQ mm hd ctrl T nb Q) g st) {ws0 : List (Nat × Nat)} (hA0 : A.rs = baseRs ++ ws0)
    (h0 : T.mask ≠ 0) {S : SState} {st' : MachineState} (hm : Match (A.envAt X.c.k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (X.c.k + 1541)) {σs : List (Nat × Sym)} (hσ : σFree a2Fx σs = true)
    (hok : edgeOk2 σs A d184 13 S [] = true) (hcv : (A.dirty ++ []).all (covered σs [] A d184) = true)
    (hb : gOf σs (A.envAt X.c.k g st.data) 269 = blkS.eval (A.envAt X.c.k g st.data))
    (kP : ∀ g' st', X.At dp [] (fun _ _ ↦ True) g' st' → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st' := by
  obtain ⟨-, -, ⟨σ, hS⟩, hD, ⟨h253, h254, -⟩, -⟩ := hA.p
  obtain ⟨-, rfl⟩ := hD.nb_eq h0
  exact d184_walk hX hfree (B := tabBlk 40 ctrl T.mask) (Px.next0 (B := d184) (ws0 := ws0)
      (bd := []) hX hA hA0 rfl rfl rfl
    rfl (fun q hq ↦ absurd hq List.not_mem_nil) hm hpc hσ hok hcv (fun q hq ↦ absurd hq List.not_mem_nil)
    (fun q hq ↦ absurd hq List.not_mem_nil) fun _ _ _ _ ↦ hb.trans (hD.blk_eval h0 hS h253 h254)) kP

/-- **The ghost 268 at a bucket** is the cell's address: the template does not read it. -/
theorem set268 (hA : X.At hk nb (TQ mm hd ctrl T nb (BucketQ mm ctrl T G j0 v i)) g st) (x : BitVec 64) :
    X.At hk nb (TQ mm hd ctrl T nb fun g ↦ BucketQ mm ctrl T G j0 v i g ∧ g 268 = x) (setG g 268 x) st := by
  obtain ⟨hgs, hdf, hS, hD, h1, h2⟩ := hA.p
  exact { At2.vars (p := fun j ↦ j == 268) (g' := setG g 268 x) (P := fun _ _ ↦ True) { hA with p := trivial }
      (by decide +kernel) (by decide) (fun j hj ↦ setG_ne (by simpa using hj)) (by decide +kernel) rfl trivial with
    p := ⟨fun j hj ↦ (setG_ne fun e ↦ by rw [e] at hj; exact absurd hj (by decide)).trans (hgs j hj), hdf, hS, hD,
      h1, h2,
      setG_eq⟩ }

/-- **A bucket** (1399): its cell past `used` is compared with an unwritten one (`kS`,
      or a failure `kP`); else its page
(`kC`). -/
theorem hk_step (hX : X.Ok) (hfree : FreeSpec X.c.rt (X.c.S + walkFrame)) (M : MemL X mm hd)
    (hA : X.At hk nb (TQ mm hd ctrl T nb (BucketQ mm ctrl T G j0 v i)) g st)
    (kP : ¬ AllEq mm T → ∀ g' st', X.At dp [] (fun _ _ ↦ True) g' st' → Eventually (step1 Host.exe) R st')
    (kS : ∀ j1 g' st', X.At hl nb (TQ mm hd ctrl T nb (HeadQ mm ctrl T G j1 (v + 1))) g' st' →
      Eventually (step1 Host.exe) R st')
    (kC : ∀ g' st', X.At hp nb (TQ mm hd ctrl T nb (PageQ mm hd ctrl T G j0 v i)) g' st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  replace hA := set268 hA (cellAddr hd.pg (T.key i))
  generalize setG g 268 (cellAddr hd.pg (T.key i)) = g at hA
  obtain ⟨-, -, ⟨σ, hS⟩, hD, ⟨h253, h254, h260, h261, h262⟩, ⟨S, B, h263⟩, h268⟩ := hA.p
  obtain ⟨-, hi, hf, -⟩ := B.facts S
  have h0 := hD.mask_ne B.lt
  have hlt64 : T.mask < 2 ^ 64 := by have := hD.size h0 hS; omega
  have hb13 : (hk.envAt X.c.k g st.data).base 13 = g 264 :=
    Env.base_eq (n := 40) (show (hk.regions g)[13]? = _ from rfl)
  obtain ⟨hkey, hk32, hy⟩ := bucket_loads (C := hk) hD B hi hf hb13
  have hk64 : T.key i < 2 ^ 64 := Nat.lt_trans hk32 (by norm_num)
  have hu := Merge.wordAt8_lt M.used
  have hx := CellVals.zero
  have hxs := hx.s
  have noA := noblk_a (E := hk.envAt X.c.k g st.data) h0 hlt64 h254
  have noB := hD.noblk_b (E := hk.envAt X.c.k g st.data) h0 hS h254
  have used : ∀ {b : Bool}, (SBool.or (.cmp .ult .W64 (.var 260) (.load 13 0 4))
      (.cmp .eq .W64 (.var 260) (.load 13 0 4))).eval (hk.envAt X.c.k g st.data) = b →
      (mm.used ≤ T.key i ↔ b = true) :=
    fun h ↦ cond_used (show (Sym.var 260).eval (hk.envAt X.c.k g st.data) = _ from h260) hkey hu hk64 h
  have past : (SBool.or (.cmp .ult .W64 (.var 260) (.load 13 0 4))
      (.cmp .eq .W64 (.var 260) (.load 13 0 4))).eval (hk.envAt X.c.k g st.data) = true →
      memCell mm (T.key i) = Cell.unwritten := fun h ↦ memCell_ge ((used h).mpr rfl)
  have fail : ∀ {U : SState} {st' : MachineState} {σs : List (Nat × Sym)}, σFree a2Fx σs = true →
      Match (hk.envAt X.c.k g st.data) U st'.data → st'.pc = Host.addrOf (X.c.k + 1541) →
      edgeOk2 σs hk d184 13 U [] = true → (hk.dirty ++ []).all (covered σs [] hk d184) = true →
      gOf σs (hk.envAt X.c.k g st.data) 269 = blkS.eval (hk.envAt X.c.k g st.data) →
      memCell mm (T.key i) = Cell.unwritten → Cell.unwritten ≠ T.val i → Eventually (step1 Host.exe) R st' :=
    fun hσ hm hpc hok hcv hb hpa hne ↦ fail_next (ws0 := [(264, 40)]) hX hfree hA rfl h0 hm hpc hσ hok hcv hb
      (kP fun h ↦ hne (hpa.symm.trans (h i hi hf)))
  have page : ∀ {b : Bool}, (SBool.not (.cmp .ult .W64 (.bin .shr .W32 (.load 13 0 4) (.lit 16)) (.var 262))).eval
      (hk.envAt X.c.k g st.data) = b → (T.key i / pageCells < mm.pages ↔ b = false) := fun h ↦
    cond_page (show (Sym.var 262).eval (hk.envAt X.c.k g st.data) = _ from h262) hkey (Merge.wordAt8_lt M.pages.len) hk32 h
  have below : (SBool.or (.cmp .ult .W64 (.var 260) (.load 13 0 4))
      (.cmp .eq .W64 (.var 260) (.load 13 0 4))).eval (hk.envAt X.c.k g st.data) = false →
      T.key i < mm.used ∧ T.key i / pageCells < mm.pages := fun h ↦ by
    have h1 : T.key i < mm.used := Nat.lt_of_not_le fun h' ↦ absurd ((used h).mp h') (by decide)
    exact ⟨h1, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_le h1 M.usedLe)⟩
  obtain ⟨-, -, -, -, e2, c2, -, -, -, -, e5, c5, -, -, -, -, e8, c8, -, -, -, -, e11, c11, e12, c12, -, -, -, -,
      e15, c15, e17, c17⟩ := ok_Hk
  refine At2.walkC hX.placed hA free_Hk wHk
    ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ ↦ trivial, fun _ ↦ trivial, fun _ ↦ trivial, fun _ ↦ trivial,
      fun _ ↦ trivial, fun _ ↦ trivial, fun _ ↦ trivial, fun _ ↦ trivial, fun _ ↦ trivial, fun _ ↦ trivial,
      fun _ ↦ trivial, fun _ ↦ trivial, fun _ ↦ trivial, fun _ ↦ trivial,
      fun hc ↦ absurd ((page hc.1).mp (below hc.2.1).2) (by decide), fun _ ↦ trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc,
      hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm,
      hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc,
      hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · exact absurd hc.1 noA
  · exact absurd hc.1 noB
  · -- the counts differ
    exact fail (σs := σHk2) rfl hm hpc e2 c2 rfl (past hc.2.2.2.1) (fun e ↦ absurd ((cond_ne32 hc.2.2.1).mp
      (congrArg (fun x : BitVec 64 ↦ x.toNat % 2 ^ 32) (hx.congr hy e).2.2.2)) (by decide))
  · exact absurd hc.1 noA
  · exact absurd hc.1 noB
  · -- the first lanes differ
    exact fail (σs := σHk5) rfl hm hpc e5 c5 rfl (past hc.2.2.2.2.1) (fun e ↦ absurd ((cond_ne64 hc.2.2.1).mp
      (hx.congr hy e).1) (by decide))
  · exact absurd hc.1 noA
  · exact absurd hc.1 noB
  · -- the second lanes differ
    exact fail (σs := σHk8) rfl hm hpc e8 c8 rfl (past hc.2.2.2.2.2.1) (fun e ↦
      absurd ((cond_eqv (cond_c1 hc.2.2.1)).mp (hx.congr hy e).2.1) (by decide))
  · exact absurd hc.1 noA
  · exact absurd hc.1 noB
  · -- the third lanes differ
    exact fail (σs := σHk11) rfl hm hpc e11 c11 rfl (past hc.2.2.2.2.2.2.1) (fun e ↦
      absurd ((cond_eqv (cond_c2 hc.2.2.1)).mp (hx.congr hy e).2.2.1) (by decide))
  · -- equal: the head
    have hpa := past hc.2.2.2.2.2.1
    have heq : Cell.unwritten = T.val i := hx.ext hy ((cond_ne64 hc.2.2.2.1).mpr rfl)
      ((cond_eqv (cond_c1 hc.2.2.1)).mpr rfl) ((cond_eqv (cond_c2 hc.2.1)).mpr rfl)
      ((cond_ne32 hc.2.2.2.2.1).mpr rfl) ((cond_state (a := .lit 0) hxs hy.s hc.1).mpr rfl)
    exact kS _ _ st' (tab_next (B := hl) (ws0 := [(264, 40)]) (ws := []) (ro := []) (bd := []) hX hA rfl rfl rfl
      (by decide) (by decide) rfl hm hpc (by decide) e12 c12 ⟨rfl, rfl, rfl, rfl, rfl⟩
      (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
      (fun q hq ↦ absurd hq List.not_mem_nil) (S.pass B (hpa.trans heq) rfl rfl rfl rfl))
  · exact absurd hc.1 noA
  · exact absurd hc.1 noB
  · -- the states differ
    exact fail (σs := σHk15) rfl hm hpc e15 c15 rfl (past hc.2.2.2.2.2.2.2.1) (fun e ↦
      absurd ((cond_state (a := .lit 0) hxs hy.s hc.2.2.1).mp (congrArg Cell.state e)) (by decide))
  · exact absurd ((page hc.1).mp (below hc.2.1).2) (by decide)
  · -- the page
    obtain ⟨hlt, hpg⟩ := below hc.2.1
    obtain ⟨hw, hwin⟩ := M.slot hX hS hpg
    obtain ⟨-, hcw⟩ := M.cell hX hS hlt
    have h264 := bucket_alias S B h263 (E := hk.envAt X.c.k g st.data) rfl hb13
    have g264 : gOf σHk17 (hk.envAt X.c.k g st.data) 264 = g 264 := by
      show BinOp.apply .sub .W64 ((Sym.bin .add .W64 (.var 259) (.bin .mul .W64 (.var 263) (.lit 8))).eval
        (hk.envAt X.c.k g st.data)) (BitVec.ofNat 64 40) = g 264
      rw [h264, hb13, Merge.sub_apply64]
      exact BitVec.add_sub_cancel _ _
    have hshr : BinOp.apply .shr .W32 (gOf σHk17 (hk.envAt X.c.k g st.data) 265) (BitVec.ofNat 64 16) =
        BitVec.ofNat 64 (T.key i / pageCells) := by
      show BinOp.apply .shr .W32 ((Sym.load 13 0 4).eval (hk.envAt X.c.k g st.data)) (BitVec.ofNat 64 16) = _
      rw [hkey, shr16 hk32]
    have g267 : gOf σHk17 (hk.envAt X.c.k g st.data) 267 = hd.pt.ptr + BitVec.ofNat 64 (8 *
      (T.key i / pageCells)) := by
      show BinOp.apply .add .W64 (g 261) (BinOp.apply .mul .W64
        (BinOp.apply .shr .W32 (gOf σHk17 (hk.envAt X.c.k g st.data) 265) (BitVec.ofNat 64 16))
      (BitVec.ofNat 64 8)) = _
      rw [hshr, Merge.mul8_eval, ProverX64V3Clmul.Trace.add_apply, h261, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hk64)]
    have g268 : gOf σHk17 (hk.envAt X.c.k g st.data) 268 = cellAddr hd.pg (T.key i) := h268
    have S' : Scan T mm ctrl (ren (gOf σHk17 (hk.envAt X.c.k g st.data))) G j0 v (v + 1) := S.congr rfl rfl rfl rfl
    have B' : Bkt T ctrl (ren (gOf σHk17 (hk.envAt X.c.k g st.data))) G v i := B.congr rfl g264
    have hd' : st'.data.dmem = st.data.dmem :=
      hm.dmem_eq_ro hA.wf (writes_nil (edgeOk2_writes e17))
    refine kC _ st' (tab_next (B := hp) (ws0 := [(264, 40)]) (ws := [(264, 40), (267, 8), (268, 32)]) (ro := [13,
      14, 15])
      (bd := []) hX hA rfl rfl rfl (by decide) (by decide) rfl hm hpc (by decide)
      e17
      c17 ⟨rfl, rfl, rfl, rfl, rfl⟩ (fun q hq ↦ ?_) (fun q hq ↦ ?_)
      (fun q hq ↦ absurd hq List.not_mem_nil) ⟨⟨S', B', h263⟩, hlt, g268⟩)
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · show Win X.c st.data.dmem (gOf σHk17 (hk.envAt X.c.k g st.data) 264) 40
        rw [show gOf σHk17 (hk.envAt X.c.k g st.data) 264 = _ from B'.win]
        exact hD.winBucket hX hS h0 hi
      · show Win X.c st.data.dmem (gOf σHk17 (hk.envAt X.c.k g st.data) 267) 8
        rw [g267]
        exact hwin
      · show Win X.c st.data.dmem (gOf σHk17 (hk.envAt X.c.k g st.data) 268) 32
        rw [g268]
        exact hcw
    · change q ∈ [_, _, _] at hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact bucket_alias S' B' h263 rfl (Env.base_eq (n := 40) (show (hp.regions _)[13]? = _ from rfl))
      · rw [Env.base_eq (env := hp.envAt X.c.k (gOf σHk17 (hk.envAt X.c.k g st.data)) st'.data) (r := 14) (n := 8)
          (show (hp.regions _)[14]? = _ from rfl)]
        exact (BitVec.add_zero _).symm
      · have hb14 : (hp.envAt X.c.k (gOf σHk17 (hk.envAt X.c.k g st.data)) st'.data).base 14 =
            hd.pt.ptr + BitVec.ofNat 64 (8 * (T.key i / pageCells)) :=
          (Env.base_eq (n := 8) (show (hp.regions _)[14]? = _ from rfl)).trans g267
        have hw' : WordAt st'.data.dmem (hd.pt.ptr + BitVec.ofNat 64 (8 *
      (T.key i / pageCells)) + BitVec.ofNat 64 0) 8
            (hd.pg (T.key i / pageCells)).toNat := by
          rw [hd', show hd.pt.ptr + BitVec.ofNat 64 (8 * (T.key i / pageCells)) + BitVec.ofNat 64 0 = _ from
              BitVec.add_zero _]
          exact hw
        have hl := load_of (env := hp.envAt X.c.k (gOf σHk17 (hk.envAt X.c.k g st.data)) st'.data) hb14 hw'
        rw [Env.base_eq (env := hp.envAt X.c.k (gOf σHk17 (hk.envAt X.c.k g st.data)) st'.data) (r := 15) (n := 32)
          (show (hp.regions _)[15]? = _ from rfl)]
        show BinOp.apply .add .W64 ((Sym.load 14 0 8).eval (hp.envAt X.c.k (gOf σHk17
      (hk.envAt X.c.k g st.data)) st'.data))
          (BinOp.apply .shl .W32 (UnOp.apply (.zext .W16) .W32 ((Sym.load 13 0 4).eval (hk.envAt X.c.k g st.data)))
            (BitVec.ofNat 64 5)) = gOf σHk17 (hk.envAt X.c.k g st.data) 268 + BitVec.ofInt 64 0
        rw [hl, hkey, off32, ProverX64V3Clmul.Trace.ofNat_toNat', ProverX64V3Clmul.Trace.add_apply, g268]
        exact (BitVec.add_zero _).symm

/-! ## The cell (1406) -/

/-- **The comparison with memory's cell** (1406): the head after one more bucket (`kS`), or a failure (`kP`). -/
theorem hp_step (hX : X.Ok) (hfree : FreeSpec X.c.rt (X.c.S + walkFrame)) (M : MemL X mm hd)
    (hA : X.At hp nb (TQ mm hd ctrl T nb (PageQ mm hd ctrl T G j0 v i)) g st)
    (kP : ¬ AllEq mm T → ∀ g' st', X.At dp [] (fun _ _ ↦ True) g' st' → Eventually (step1 Host.exe) R st')
    (kS : ∀ j1 g' st', X.At hl nb (TQ mm hd ctrl T nb (HeadQ mm ctrl T G j1 (v + 1))) g' st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨-, -, ⟨σ, hS⟩, hD, ⟨h253, h254, -⟩, ⟨S, B, h263⟩, hlt, h268⟩ := hA.p
  obtain ⟨-, hi, hf, -⟩ := B.facts S
  have h0 := hD.mask_ne B.lt
  have hlt64 : T.mask < 2 ^ 64 := by have := hD.size h0 hS; omega
  have hb13 : (hp.envAt X.c.k g st.data).base 13 = g 264 :=
    Env.base_eq (n := 40) (show (hp.regions g)[13]? = _ from rfl)
  have hb15 : (hp.envAt X.c.k g st.data).base 15 = g 268 :=
    Env.base_eq (n := 32) (show (hp.regions g)[15]? = _ from rfl)
  obtain ⟨-, -, hy⟩ := bucket_loads (C := hp) hD B hi hf hb13
  have hmc : memCell mm (T.key i) = mm.cells (T.key i) := memCell_lt hlt
  have hcell : SegRun.CellAt st.data.dmem (g 268 + BitVec.ofNat 64 0) (mm.cells (T.key i)) := by
    rw [show g 268 + BitVec.ofNat 64 0 = g 268 from BitVec.add_zero _, h268]
    exact (M.cell hX hS hlt).1
  have hx := CellVals.of_load (E := hp.envAt X.c.k g st.data) (o := 0) hb15 hcell
  have hxs := zext8_state hx.s
  have noA := noblk_a (E := hp.envAt X.c.k g st.data) h0 hlt64 h254
  have noB := hD.noblk_b (E := hp.envAt X.c.k g st.data) h0 hS h254
  have fail : ∀ {U : SState} {st' : MachineState} {σs : List (Nat × Sym)}, σFree a2Fx σs = true →
      Match (hp.envAt X.c.k g st.data) U st'.data → st'.pc = Host.addrOf (X.c.k + 1541) →
      edgeOk2 σs hp d184 13 U [] = true → (hp.dirty ++ []).all (covered σs [] hp d184) = true →
      gOf σs (hp.envAt X.c.k g st.data) 269 = blkS.eval (hp.envAt X.c.k g st.data) →
      mm.cells (T.key i) ≠ T.val i → Eventually (step1 Host.exe) R st' :=
    fun hσ hm hpc hok hcv hb hne ↦ fail_next (ws0 := [(264, 40), (267, 8), (268,
      32)]) hX hfree hA rfl h0 hm hpc hσ hok hcv
      hb (kP fun h ↦ hne (hmc.symm.trans (h i hi hf)))
  obtain ⟨-, -, -, -, e2, c2, -, -, -, -, e5, c5, -, -, -, -, e8, c8, -, -, -, -, e11, c11, e12, c12, -, -, -, -,
      e15, c15⟩ := ok_Hp
  refine At2.walkB hX.placed hA wHp
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc,
      hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm,
      hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc,
      hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · exact absurd hc.1 noA
  · exact absurd hc.1 noB
  · -- the counts differ
    exact fail (σs := σHp2) rfl hm hpc e2 c2 rfl (fun e ↦ absurd ((cond_ne32 hc.2.2.1).mp
      (congrArg (fun x : BitVec 64 ↦ x.toNat % 2 ^ 32) (hx.congr hy e).2.2.2)) (by decide))
  · exact absurd hc.1 noA
  · exact absurd hc.1 noB
  · -- the first lanes differ
    exact fail (σs := σHp5) rfl hm hpc e5 c5 rfl (fun e ↦ absurd ((cond_ne64 hc.2.2.1).mp (hx.congr hy e).1)
      (by decide))
  · exact absurd hc.1 noA
  · exact absurd hc.1 noB
  · -- the second lanes differ
    exact fail (σs := σHp8) rfl hm hpc e8 c8 rfl (fun e ↦
      absurd ((cond_eqv (cond_c1 hc.2.2.1)).mp (hx.congr hy e).2.1) (by decide))
  · exact absurd hc.1 noA
  · exact absurd hc.1 noB
  · -- the third lanes differ
    exact fail (σs := σHp11) rfl hm hpc e11 c11 rfl (fun e ↦
      absurd ((cond_eqv (cond_c2 hc.2.2.1)).mp (hx.congr hy e).2.2.1) (by decide))
  · -- equal: the head
    have heq : mm.cells (T.key i) = T.val i := hx.ext hy ((cond_ne64 hc.2.2.2.1).mpr rfl)
      ((cond_eqv (cond_c1 hc.2.2.1)).mpr rfl) ((cond_eqv (cond_c2 hc.2.1)).mpr rfl)
      ((cond_ne32 hc.2.2.2.2.1).mpr rfl) ((cond_state hxs hy.s hc.1).mpr rfl)
    exact kS _ _ st' (tab_next (B := hl) (ws0 := [(264, 40), (267, 8), (268, 32)]) (ws := []) (ro := [])
      (bd := []) hX hA rfl rfl rfl
      (by decide) (by decide) rfl hm hpc (by decide) e12 c12 ⟨rfl, rfl, rfl, rfl, rfl⟩
      (fun q hq ↦ absurd hq List.not_mem_nil) (fun q hq ↦ absurd hq List.not_mem_nil)
      (fun q hq ↦ absurd hq List.not_mem_nil) (S.pass B (hmc.trans heq) rfl rfl rfl rfl))
  · exact absurd hc.1 noA
  · exact absurd hc.1 noB
  · -- the states differ
    exact fail (σs := σHp15) rfl hm hpc e15 c15 rfl (fun e ↦
      absurd ((cond_state hxs hy.s hc.2.2.1).mp (congrArg Cell.state e)) (by decide))

end

end ProverX64V3Clmul.Execute.SegRun.Top.Serial.A2
