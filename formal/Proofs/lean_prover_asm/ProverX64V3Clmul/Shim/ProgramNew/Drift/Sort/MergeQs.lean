module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort.MergeH2

/-!
# `drift::sort`'s merges: the runs sorted

`ql_step`: from `ql`, the left run sorted by `quicksort`: the right run's `quicksort` when it is unsorted
(`qr`, only in the lazy mode, `to_qr`), the physical merge (`cp`, `to_cp`), or, the right run empty, the
merge done. `ts_step`: the same from `ts`, the left run sorted as it was. `qr_step`: from
`qr`, both runs sorted, the physical merge or the merge done. A merge done (`DoneM`) goes on to the push
(`done_ps`) or the merge loop's head (`done_mh`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort
open ProverX64V3Clmul.Isa.FieldKClosure03
open ProverX64V3Clmul.Shim.ProgramNew.Coll (Ent)
open ProverAsm.Commit.X64 (ult_toNat eq_toNat)
open ProverAsm.Model.Sort.Drift (limOf)
open Kit (Base Hv RegsOk BornApart)

set_option Elab.async false

@[expose] public section

/-- A merge's state with a weaker fact about its runs. -/
theorem Mrg.imp {m0 : MachineData} {xs : List Ent} {eager : Bool} {g : Nat → BitVec 64} {d : DataMem}
    {H H' : List Ent → List Ent → List Ent → Prop} (h : Mrg m0 xs eager g d H)
    (hH : ∀ W X Y, H W X Y → (g 53).toNat = Y.length → H' W X Y) : Mrg m0 xs eager g d H' := by
  obtain ⟨W, X, Y, N, R, rs, ds, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h53, h14, hH'⟩ := h
  exact ⟨W, X, Y, N, R, rs, ds, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h53, h14, hH W X Y hH' h53⟩

/-- The code's test for at most one entry below the merged run. -/
theorem le1_eq {x : BitVec 64} {b : Bool} (h : (CmpOp.apply .ult .W64 x (BitVec.ofNat 64 1) ||
    CmpOp.apply .eq .W64 x (BitVec.ofNat 64 1)) = b) : b = decide (x.toNat ≤ 1) := by
  have e1 : (BitVec.ofNat 64 1).toNat = 1 := by decide
  rw [← h, ult_toNat, eq_toNat, e1, ← Bool.decide_or]
  exact decide_eq_decide.mpr (by omega)

section
variable [Kraken.Labels] {E : Env}

/-- The right run's start: the entry past the left run's. -/
theorem rightS_eval {v : BitVec 64} {w x : Nat} (h55 : E.vars 55 = v + BitVec.ofNat 64 (32 * w))
    (h52 : (E.vars 52).toNat = x) (hx : x ≤ 2 ^ 20) : rightS.eval E = v + BitVec.ofNat 64 (32 * (w + x)) := by
  have e := shl5_eval (E := E) (a := .var 52) (i := x) h52 hx
  show BinOp.apply .add .W64 (E.vars 55) ((shl5 (.var 52)).eval E) = _
  rw [e, h55]
  simp only [BinOp.apply, low_W64, ext_W64]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]

end

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {eager : Bool} {xs : List Ent}
  {m0 : MachineData} {k : Nat}

/-- **A cut's facts with a fact about its ghosts**, apart. -/
theorem at2_and {B : Cut2} {Q : (Nat → BitVec 64) → MachineData → Prop} {Rg : (Nat → BitVec 64) → Prop}
    {g : Nat → BitVec 64} {st : MachineState}
    (h : At2 k m0 F (Out σ S m0) (Hv m0) B (Pq rt σ S m0 B fun g d => Q g d ∧ Rg g) g st) :
    At2 k m0 F (Out σ S m0) (Hv m0) B (Pq rt σ S m0 B Q) g st ∧ Rg g :=
  ⟨{ h with p := ⟨h.p.1, h.p.2.1, h.p.2.2.1, h.p.2.2.2.1, h.p.2.2.2.2.1, h.p.2.2.2.2.2.1⟩ },
    h.p.2.2.2.2.2.2⟩

/-- **The run stack where the frame's bytes are as before.** -/
theorem stackAt_frame (hb : Base rt S σ xs [] m0) (hS : F ≤ S) {d d' : DataMem} {rs ds : List Nat}
    (h : StackAt d (rspOf m0 - BitVec.ofNat 64 F) rs ds) (hds : DepthsOk ds)
    (hfr : ∀ a, Kit.FrameByte F m0 a → d'.get? a = d.get? a) :
    StackAt d' (rspOf m0 - BitVec.ofNat 64 F) rs ds :=
  stackAt_of_eq h (by rw [← h.1]; exact hds.length_le) fun o h1 h2 => hfr _ (by
    have hF : F = 784 := rfl
    have hst := hb.stack
    unfold Kit.FrameByte
    rw [toNat_add_ofNat _ _ (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]; omega),
      ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]
    omega)

/-- **A merge's state across a leaf** that writes neither the slice nor the run stack. -/
theorem mrg_leaf (hb : Base rt S σ xs [] m0) (hS : F ≤ S) {A : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s : MachineState} {Sy : SState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st) (hcA : FrameCut A) (hbn : A.born = [])
    (hr0 : (A.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 F, 792))
    (hm : Match (A.envAt k g st.data) Sy s.data) (hww : writesWithin Sy (writable A) = true)
    (hs : StackKept Sy = true) {H : List Ent → List Ent → List Ent → Prop}
    (h : Mrg m0 xs eager g st.data.dmem H) : Mrg m0 xs eager g s.data.dmem H := by
  obtain ⟨W, X, Y, N, R, rs, ds, hv, hperm, hW, hhd, hst, hds, h7, h8, h9, h10, h11, h12, h13, h14, hH⟩ := h
  exact ⟨W, X, Y, N, R, rs, ds, Kit.v_leaf hb hS hA hcA hbn hm hww hperm.length_eq hv, hperm, hW, hhd,
    stackAt_leaf hm hr0 hs hst hds, hds, h7, h8, h9, h10, h11, h12, h13, h14, hH⟩

/-- **A merge done, one entry below it on the stack**: the push, the merged run the previous one. -/
theorem done_ps (hpre : DriftPre rt S σ eager xs m0) (hS : F ≤ S) {A : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s : MachineState} {Sy : SState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st) (hcA : FrameCut A) (hbn : A.born = [])
    (hr0 : (A.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 F, 792))
    (e18 : g 18 = gotAddr "memcpy") (hmg : MgOk m0 g) (h49 : (g 49).toNat ≤ 64)
    (hD : DoneM m0 xs eager g st.data.dmem) (hm : Match (A.envAt k g st.data) Sy s.data)
    (hpc : s.pc = Host.addrOf (k + ps.i)) {p : Nat}
    (hok : edgeOkF 18 (σMerged (.lit 1)) A ps p Sy (writable A) = true) (hs : StackKept Sy = true)
    (h1 : (g 50).toNat ≤ 1) :
    ∃ g', At2 k m0 F (Out σ S m0) (Hv m0) ps (Pq rt σ S m0 ps (PPs m0 xs eager)) g' s ∧ g' 23 = g 23 := by
  have hb := pre_base hpre
  have e17 := Kit.base17 hA
  have h14 : xs.length ≤ 2 ^ 14 := hpre.2.2.2.2.2.1
  have h50' := hD.one_le
  obtain ⟨W, Z, N, R, rs, ds, hv, hp, hW, hhd, hst, hds, hN, hNR, hN49, h23, h50, h54⟩ := hD
  have hlen := hp.length_eq
  simp only [List.length_append] at hlen
  have hds1 := hst.1
  have e1 : (BitVec.ofNat 64 1).toNat = 1 := by decide
  have hZ : RunOk (reg m0 .rcx).toNat eager ((sorted2 (.var 54)).eval (A.envAt k g st.data)).toNat Z := by
    rw [sorted2_toNat (E := A.envAt k g st.data) (x := .var 54) (n := Z.length) h54 (by omega)]
    exact runOk_sorted Z
  have h26 : (gOf (σMerged (.lit 1)) (A.envAt k g st.data) 26).toNat = rs.length := by
    show (BitVec.ofNat 64 1).toNat = _
    omega
  refine ⟨_, leaf0b hb hS hA hcA frameCut_ps rfl rfl rfl rfl (by decide) hm hpc hok e17 e18
    (fun q hq => ?_) ⟨hmg, h49, merged_next hb hS hA hcA hbn hr0 hv hp hW hhd hst hds hm
      (Kit.ww_of_edgeOkF hok).1 hs (g' := gOf (σMerged (.lit 1)) (A.envAt k g st.data)) hZ hN hNR h23 h26
      ⟨hN49, .inl (by omega)⟩⟩, rfl⟩
  simp only [ps, mcut, List.mem_singleton] at hq
  subst hq
  show (BitVec.ofNat 64 1).toNat < 66
  omega

/-- **A merge done, two entries or more below it on the stack**: the merge loop's head, the merged run
the previous one. -/
theorem done_mh (hpre : DriftPre rt S σ eager xs m0) (hS : F ≤ S) {A : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s : MachineState} {Sy : SState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st) (hcA : FrameCut A) (hbn : A.born = [])
    (hr0 : (A.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 F, 792))
    (e18 : g 18 = gotAddr "memcpy") (hmg : MgOk m0 g) (h49 : (g 49).toNat ≤ 64)
    (hD : DoneM m0 xs eager g st.data.dmem) (hm : Match (A.envAt k g st.data) Sy s.data)
    (hpc : s.pc = Host.addrOf (k + mh.i)) {p : Nat}
    (hok : edgeOkF 18 (σMerged (.var 50)) A mh p Sy (writable A) = true) (hs : StackKept Sy = true)
    (h1 : 1 < (g 50).toNat) :
    ∃ g', At2 k m0 F (Out σ S m0) (Hv m0) mh (Pq rt σ S m0 mh (PMh m0 xs eager)) g' s ∧ ToMh g g' := by
  have hb := pre_base hpre
  have e17 := Kit.base17 hA
  have h14 : xs.length ≤ 2 ^ 14 := hpre.2.2.2.2.2.1
  obtain ⟨W, Z, N, R, rs, ds, hv, hp, hW, hhd, hst, hds, hN, hNR, hN49, h23, h50, h54⟩ := hD
  have hlen := hp.length_eq
  simp only [List.length_append] at hlen
  have hds1 := hst.1
  have hle := hds.length_le
  have hZ : RunOk (reg m0 .rcx).toNat eager ((sorted2 (.var 54)).eval (A.envAt k g st.data)).toNat Z := by
    rw [sorted2_toNat (E := A.envAt k g st.data) (x := .var 54) (n := Z.length) h54 (by omega)]
    exact runOk_sorted Z
  refine ⟨_, leaf0b hb hS hA hcA frameCut_mh rfl rfl rfl rfl (by decide) hm hpc hok e17 e18
    (fun q hq => ?_) ⟨hmg, h49, merged_next hb hS hA hcA hbn hr0 hv hp hW hhd hst hds hm
      (Kit.ww_of_edgeOkF hok).1 hs (g' := gOf (σMerged (.var 50)) (A.envAt k g st.data)) hZ hN hNR h23 h50
      ⟨hN49, by omega⟩⟩, rfl, rfl⟩
  simp only [mh, mcut, List.mem_singleton] at hq
  subst hq
  show (g 50).toNat < 67
  omega

/-- **To the physical merge**, the right run not empty. -/
theorem to_cp (hpre : DriftPre rt S σ eager xs m0) (hS : F ≤ S) {A : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s : MachineState} {Sy : SState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st) (hcA : FrameCut A) (hbn : A.born = [])
    (hr0 : (A.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 F, 792))
    (e18 : g 18 = gotAddr "memcpy") (hmg : MgOk m0 g) (h49 : (g 49).toNat ≤ 64)
    {H : List Ent → List Ent → List Ent → Prop} (hM : Mrg m0 xs eager g st.data.dmem H)
    (hH : ∀ W X Y, H W X Y → StartAt m0 g W) (hm : Match (A.envAt k g st.data) Sy s.data)
    (hpc : s.pc = Host.addrOf (k + cp.i)) {p : Nat} (hok : edgeOkF 18 [] A cp p Sy (writable A) = true)
    (hs : StackKept Sy = true) (h0 : (g 53).toNat ≠ 0) :
    ∃ g', At2 k m0 F (Out σ S m0) (Hv m0) cp (Pq rt σ S m0 cp (PCp m0 xs eager)) g' s ∧ KeepM g g' := by
  have hb := pre_base hpre
  have e17 := Kit.base17 hA
  have hM' : Mrg m0 xs eager g s.data.dmem fun W _ Y => 0 < Y.length ∧ StartAt m0 g W :=
    (mrg_leaf hb hS hA hcA hbn hr0 hm (Kit.ww_of_edgeOkF hok).1 hs hM).imp
      fun _ _ _ h h53 => ⟨by omega, hH _ _ _ h⟩
  exact ⟨_, leaf0 hb hS hA hcA frameCut_cp rfl rfl rfl rfl rfl (by decide) hm hpc hok e17 e18
    ⟨hmg, h49, hM'⟩, rfl, rfl⟩

/-- **The right run's `quicksort`**, the run unsorted. -/
theorem to_qr (hS : F ≤ S) (hpre : DriftPre rt S σ eager xs m0)
    {Sq L : Nat} (hqs : eager = false → QsSpec rt Sq L) (hSq : Sq + F ≤ S) (hL : 28 ≤ L) {A : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s : MachineState} {Sy : SState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st) (hcA : FrameCut A) (hbn : A.born = [])
    (hr0 : (A.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 F, 792))
    (e18 : g 18 = gotAddr "memcpy") (hmg : MgOk m0 g) (h49 : (g 49).toNat ≤ 64)
    (hM : Mrg m0 xs eager g st.data.dmem fun W _ Y =>
      RunOk (reg m0 .rcx).toNat eager (g 25).toNat Y ∧ StartAt m0 g W)
    (hm : Match (A.envAt k g st.data) Sy s.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k s (.call qsLabel qr.i)) {p : Nat}
    (hok : callOk2 [] [] [] A qr p Sy (writable A) [] [] = true) (hs : StackKept Sy = true)
    (hcall : Sy.reg .rsp = some (.ptr 0 0) ∧ Sy.reg .rdi = some rightS ∧ Sy.reg .rsi = some (.var 53) ∧
      Sy.reg .rdx = some (.var 3) ∧ Sy.reg .rcx = some (.var 2) ∧
      Sy.reg .r8 = some (limOf (.var 53) (.reg .r8)) ∧ Sy.reg .r9 = some (.lit 0))
    (h1 : CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (g 25) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = true) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 F (Out σ S m0) (Hv m0) qr
      (Pq rt σ S m0 qr (PQr m0 xs eager)) g' st' ∧ KeepM g g') s := by
  have hb := pre_base hpre
  have h14 : xs.length ≤ 2 ^ 14 := hpre.2.2.2.2.2.1
  have e17 := Kit.base17 hA
  rw [and1_eq, decide_eq_true_eq] at h1
  obtain ⟨W, X, Y, N, R, rs, ds, hv, hperm, hW, hhd, hst, hds, hN, hNR, hN49, h23, h50, h52, h53, h54, hY,
    h55⟩ := hM
  obtain ⟨hYk, hlazy⟩ := hY.2 h1
  have hlen := hperm.length_eq
  have hlen' := hlen
  simp only [List.length_append] at hlen'
  obtain ⟨c0, c1, c2, c3, c4, c5, c6⟩ := hcall
  have hv1 := Kit.v_leaf hb hS hA hcA hbn hm (Kit.ww_of_callOk2 hok).1 hlen hv
  have hst1 := stackAt_leaf hm hr0 hs hst hds
  have hp2 : ∀ {Y' : List Ent}, Y'.Perm Y → (W ++ X ++ Y' ++ N ++ R).Perm xs := fun h =>
    (((h.append_left (W ++ X)).append_right N).append_right R).trans hperm
  refine Eventually.mono (qs_at (Q' := fun g' d => PQr m0 xs eager g' d ∧ KeepM g g') hb hS h14 (hqs hlazy)
    hSq hA hcA frameCut_qr (by decide) rfl hbn rfl hm c0 hpc rfl hok (P := W ++ X) (M := Y)
    (R := N ++ R) (by simpa only [List.append_assoc] using hv1)
    (by simp only [List.length_append]; omega)
    (by
      show s.data.regs.get64 .rdi = _
      rw [hm.regs .rdi _ c1, List.length_append]
      exact rightS_eval (E := A.envAt k g st.data) h55 h52 (by omega))
    (by show s.data.regs.get64 .rsi = _; rw [hm.regs .rsi _ c2]; exact ofNat_of_toNat h53)
    (by show s.data.regs.get64 .rdx = _; rw [hm.regs .rdx _ c3]; exact hA.fixed.regs .rdx)
    (by show s.data.regs.get64 .rcx = _; rw [hm.regs .rcx _ c4]; exact hA.fixed.regs .rcx)
    (by
      show (s.data.regs.get64 .r8).toNat % 2 ^ 32 ≤ L
      rw [hm.regs .r8 _ c5]
      exact le_trans (limOf_le28 (E := A.envAt k g st.data) (n := .var 53) h53 (by omega)) hL)
    (by show s.data.regs.get64 .r9 = _; rw [hm.regs .r9 _ c6]; rfl) hYk
    (rs0_regsOk hb (B := qr) (g := gOf [] (A.envAt k g st.data)) rfl rfl rfl e17 e18).1
    (rs0_regsOk hb (B := qr) (g := gOf [] (A.envAt k g st.data)) rfl rfl rfl e17 e18).2 ?_)
    fun _ ⟨g', h⟩ => ⟨g', at2_and h⟩
  intro d2 Y' hY' hv2 hfr
  exact ⟨⟨hmg, h49, W, X, Y', N, R, rs, ds, by simpa only [List.append_assoc] using hv2, hp2 hY', hW, hhd,
    stackAt_frame hb hS hst1 hds hfr, hds, hN, hNR, hN49, by rw [hY'.length_eq]; exact h23, h50, h52,
    by rw [hY'.length_eq]; exact h53, by rw [hY'.length_eq]; exact h54, h55⟩, rfl, rfl⟩

/-- **From `ql`**, the left run sorted by its `quicksort`: the right run's when it is unsorted; else the
physical merge, or, the right run empty, the merge done. -/
theorem ql_step (hp : Placed code k) (hS : F ≤ S) (hpre : DriftPre rt S σ eager xs m0)
    {Sq L : Nat} (hqs : eager = false → QsSpec rt Sq L) (hSq : Sq + F ≤ S) (hL : 28 ≤ L)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) ql (Pq rt σ S m0 ql (PQl m0 xs eager)) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) cp (Pq rt σ S m0 cp (PCp m0 xs eager)) g' st' ∧ KeepM g g') ∨
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) qr (Pq rt σ S m0 qr (PQr m0 xs eager)) g' st' ∧ KeepM g g') ∨
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) mh (Pq rt σ S m0 mh (PMh m0 xs eager)) g' st' ∧ ToMh g g') ∨
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) ps (Pq rt σ S m0 ps (PPs m0 xs eager)) g' st' ∧
        g' 23 = g 23)) st := by
  obtain ⟨-, -, -, -, -, hmg, h49, hM⟩ := hA.p
  have e17 := Kit.base17 hA
  have e18 : g 18 = gotAddr "memcpy" := by
    have := hA.m.labels "memcpy@GOTPCREL" 1 rfl
    rwa [Kit.base_of (B := ql) (r := 1) (j := 18) (n := 8) rfl] at this
  have hr0 : (ql.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 F, 792) := by
    rw [← e17]; rfl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, s0, s1, s2, s3, -⟩ := wMerge_stack
  have h0 : (!(CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 53) (g 53)) (BitVec.ofNat 64 0))) = true →
      (g 53).toNat ≠ 0 := fun h => by
    rwa [and_self_eq0, Bool.not_eq_true', decide_eq_false_iff_not] at h
  have h1 : ∀ {b : Bool}, (!b) = false → b = true := fun h => by simpa using h
  exact At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wQl ⟨trivial, trivial, trivial, rfl, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => .done _ (.inl (to_cp hpre hS hA frameCut_ql rfl hr0 e18 hmg h49 hM
        (fun _ _ _ h => h.2) hm hpc okQlCp s0 (h0 hc.1))),
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inr (.inr (.inr (done_ps hpre hS hA frameCut_ql rfl hr0 e18 hmg h49
        hM.done hm hpc okQlPs s1 (of_decide_eq_true (le1_eq (x := g 50) hc.1).symm))))),
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inr (.inr (.inl (done_mh hpre hS hA frameCut_ql rfl hr0 e18 hmg h49
        hM.done hm hpc okQlMh s2 (Nat.lt_of_not_le (of_decide_eq_false (le1_eq (x := g 50) hc.1).symm)))))),
      fun s ⟨hm, hc, hpc⟩ => (to_qr hS hpre hqs hSq hL hA frameCut_ql rfl hr0 e18 hmg h49 hM hm hpc okQlQr
        s3 wQl_call (h1 hc.1)).mono fun _ h => .inr (.inl h), trivial⟩

/-- **From `ts`**, the left run sorted as it was: as from `ql`. -/
theorem ts_step (hp : Placed code k) (hS : F ≤ S) (hpre : DriftPre rt S σ eager xs m0)
    {Sq L : Nat} (hqs : eager = false → QsSpec rt Sq L) (hSq : Sq + F ≤ S) (hL : 28 ≤ L)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) ts (Pq rt σ S m0 ts (PQl m0 xs eager)) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) cp (Pq rt σ S m0 cp (PCp m0 xs eager)) g' st' ∧ KeepM g g') ∨
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) qr (Pq rt σ S m0 qr (PQr m0 xs eager)) g' st' ∧ KeepM g g') ∨
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) mh (Pq rt σ S m0 mh (PMh m0 xs eager)) g' st' ∧ ToMh g g') ∨
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) ps (Pq rt σ S m0 ps (PPs m0 xs eager)) g' st' ∧
        g' 23 = g 23)) st := by
  obtain ⟨-, -, -, -, -, hmg, h49, hM⟩ := hA.p
  have e17 := Kit.base17 hA
  have e18 : g 18 = gotAddr "memcpy" := by
    have := hA.m.labels "memcpy@GOTPCREL" 1 rfl
    rwa [Kit.base_of (B := ts) (r := 1) (j := 18) (n := 8) rfl] at this
  have hr0 : (ts.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 F, 792) := by
    rw [← e17]; rfl
  obtain ⟨-, -, -, -, -, -, -, s0, s1, s2, s3, -⟩ := wMerge_stack
  have h0 : (!(CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 53) (g 53)) (BitVec.ofNat 64 0))) = true →
      (g 53).toNat ≠ 0 := fun h => by
    rwa [and_self_eq0, Bool.not_eq_true', decide_eq_false_iff_not] at h
  exact At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wTs ⟨rfl, trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => (to_qr hS hpre hqs hSq hL hA frameCut_ts rfl hr0 e18 hmg h49 hM hm hpc okTsQr
        s0 wTs_call hc.1).mono fun _ h => .inr (.inl h),
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inl (to_cp hpre hS hA frameCut_ts rfl hr0 e18 hmg h49 hM
        (fun _ _ _ h => h.2) hm hpc okTsCp s1 (h0 hc.1))),
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inr (.inr (.inr (done_ps hpre hS hA frameCut_ts rfl hr0 e18 hmg h49
        hM.done hm hpc okTsPs s2 (of_decide_eq_true (le1_eq (x := g 50) hc.1).symm))))),
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inr (.inr (.inl (done_mh hpre hS hA frameCut_ts rfl hr0 e18 hmg h49
        hM.done hm hpc okTsMh s3 (Nat.lt_of_not_le (of_decide_eq_false (le1_eq (x := g 50) hc.1).symm)))))), trivial⟩

/-- **From `qr`**, both runs sorted: the physical merge or, the right run empty, the merge done. -/
theorem qr_step (hp : Placed code k) (hS : F ≤ S) (hpre : DriftPre rt S σ eager xs m0)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) qr (Pq rt σ S m0 qr (PQr m0 xs eager)) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) cp (Pq rt σ S m0 cp (PCp m0 xs eager)) g' st' ∧ KeepM g g') ∨
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) mh (Pq rt σ S m0 mh (PMh m0 xs eager)) g' st' ∧ ToMh g g') ∨
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) ps (Pq rt σ S m0 ps (PPs m0 xs eager)) g' st' ∧
        g' 23 = g 23)) st := by
  obtain ⟨-, -, -, -, -, hmg, h49, hM⟩ := hA.p
  have e17 := Kit.base17 hA
  have e18 : g 18 = gotAddr "memcpy" := by
    have := hA.m.labels "memcpy@GOTPCREL" 1 rfl
    rwa [Kit.base_of (B := qr) (r := 1) (j := 18) (n := 8) rfl] at this
  have hr0 : (qr.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 F, 792) := by
    rw [← e17]; rfl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, s0, s1, s2, -⟩ := wMerge_stack
  have h0 : CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (g 53) (g 53)) (BitVec.ofNat 64 0) = false →
      (g 53).toNat ≠ 0 := fun h => by
    rwa [and_self_eq0, decide_eq_false_iff_not] at h
  exact At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wQr ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => .done _ (.inr (.inr (done_ps hpre hS hA frameCut_qr rfl hr0 e18 hmg h49
        hM.done hm hpc okQrPs s0 (of_decide_eq_true (le1_eq (x := g 50) hc.1).symm)))),
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inr (.inl (done_mh hpre hS hA frameCut_qr rfl hr0 e18 hmg h49
        hM.done hm hpc okQrMh s1 (Nat.lt_of_not_le (of_decide_eq_false (le1_eq (x := g 50) hc.1).symm))))),
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inl (to_cp hpre hS hA frameCut_qr rfl hr0 e18 hmg h49 hM
        (fun _ _ _ h => h) hm hpc okQrCp s2 (h0 hc.1))), trivial⟩

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort
