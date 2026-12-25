module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort.QsAt

/-!
# `drift::sort`: a merge's head

`mh2_step`: from `mh2`, the top run `X` and the previous one `Y`: `quicksort` of an unsorted one
(`ql`, `qr`), the physical merge of two sorted ones (`cp`), the top alone when the previous one is the
empty run (`ps`, `mh`), or the logical merge of two unsorted ones that fit the scratch (`ps`, `mh`).
`merged_next`: the loop's state after a merge, the merged run the previous one.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort
open ProverX64V3Clmul.Isa.FieldKClosure03
open ProverX64V3Clmul.Shim.ProgramNew.Coll (Ent)
open ProverAsm.Commit.X64 (ult_toNat eq_toNat sub_toNat)
open ProverAsm.Model.Sort.Drift (add_ofNat shr_ofNat)
open Kit (Base Hv RegsOk BornApart)

set_option Elab.async false

@[expose] public section

/-- **The facts at `ql`**, after `quicksort` of the left run: the right run's kind, the merge's start. -/
def PQl (m0 : MachineData) (xs : List Ent) (eager : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  MgOk m0 g ∧ (g 49).toNat ≤ 64 ∧ Mrg m0 xs eager g d.dmem fun W _ Y =>
    RunOk (reg m0 .rcx).toNat eager (g 25).toNat Y ∧ StartAt m0 g W

/-- **The facts at `qr`**, both runs sorted: the merge's start. -/
def PQr (m0 : MachineData) (xs : List Ent) (eager : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  MgOk m0 g ∧ (g 49).toNat ≤ 64 ∧ Mrg m0 xs eager g d.dmem fun W _ _ => StartAt m0 g W

/-- **The facts at `cp`**, the physical merge: the right run not empty, the merge's start. -/
def PCp (m0 : MachineData) (xs : List Ent) (eager : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  MgOk m0 g ∧ (g 49).toNat ≤ 64 ∧ Mrg m0 xs eager g d.dmem fun W _ Y => 0 < Y.length ∧ StartAt m0 g W

/-- `x & x` tested for zero. -/
theorem and_self_eq0 (x : BitVec 64) :
    CmpOp.apply .eq .W64 (BinOp.apply .and .W64 x x) (BitVec.ofNat 64 0) = decide (x.toNat = 0) := by
  rw [show BinOp.apply .and .W64 x x = x by simp [BinOp.apply, low_W64, ext_W64], eq_toNat]
  simp

/-- **Two runs' low bits**, as the code tests them. -/
theorem bit0_or_eq (x y : BitVec 64) :
    CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BinOp.apply .or .W32 (UnOp.apply .trunc .W32 x) y)
      (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = decide (x.toNat % 2 = 0 ∧ y.toNat % 2 = 0) := by
  simp only [CmpOp.apply, BinOp.apply, UnOp.apply, low, ext, Width.bits]
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj]
  simp [BitVec.toNat_and, Nat.and_one_is_mod]
  have := Nat.testBit_or (x.toNat % 256) (y.toNat % 256) 0
  simp only [Nat.testBit_zero] at this
  rw [Bool.eq_iff_iff] at this
  simp only [Bool.or_eq_true, decide_eq_true_eq] at this
  omega

section
variable [Host] {rt : Runtime} {S : Nat} {σ : RtState} {eager : Bool} {xs : List Ent}
  {m0 : MachineData} {k : Nat}

/-- **The loop's state after a merge**, the merged run `Z` the previous one. -/
theorem merged_next (hb : Base rt S σ xs [] m0) (hS : F ≤ S) {A : Cut2}
    {Q : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st s : MachineState} {Sy : SState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) A (Pq rt σ S m0 A Q) g st) (hcA : FrameCut A) (hbn : A.born = [])
    (hr0 : (A.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 F, 792))
    {W Z N R : List Ent} {rs ds : List Nat}
    (hv : ElemsAt EntAt 32 st.data.dmem (reg m0 .rdi) (W ++ Z ++ N ++ R)) (hp : (W ++ Z ++ N ++ R).Perm xs)
    (hW : RunsAt (reg m0 .rcx).toNat eager rs W) (hhd : rs.head? = some 1)
    (hst : StackAt st.data.dmem (rspOf m0 - BitVec.ofNat 64 F) rs ds) (hds : DepthsOk ds)
    (hm : Match (A.envAt k g st.data) Sy s.data) (hww : writesWithin Sy (writable A) = true)
    (hs : StackKept Sy = true) {g' : Nat → BitVec 64}
    (hZ : RunOk (reg m0 .rcx).toNat eager (g' 25).toNat Z) (hN : RunOk (reg m0 .rcx).toNat eager (g' 33).toNat N)
    (hNR : N = [] → R = []) (h23 : (g' 23).toNat = W.length + Z.length) (h26 : (g' 26).toNat = rs.length)
    {Q' : List Ent → List Nat → Prop} (hQ : Q' N ds) : Next m0 xs eager g' s.data.dmem Q' := by
  have hlen := hp.length_eq
  refine ⟨W ++ Z, N, R, rs, ds, ⟨?_, by simpa only [List.append_assoc] using hp,
    runsAt_append.mpr ⟨W, Z, rfl, hW, runsAt_one.mpr hZ⟩, by rw [List.head?_append, hhd]; rfl,
    stackAt_leaf hm hr0 hs hst hds, hds⟩, hN, hNR, by simp only [List.length_append]; omega, h26, hQ⟩
  have := Kit.v_leaf hb hS hA hcA hbn hm hww hlen hv
  simpa only [List.append_assoc] using this

/-- **From `mh2`**: `quicksort` of an unsorted run, the physical merge, the top alone, or the logical
merge. -/
theorem mh2_step (hp : Placed code k) (hS : F ≤ S) (hpre : DriftPre rt S σ eager xs m0)
    {Sq L : Nat} (hqs : eager = false → QsSpec rt Sq L) (hSq : Sq + F ≤ S) (hL : 28 ≤ L)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 F (Out σ S m0) (Hv m0) mh2 (Pq rt σ S m0 mh2 (PMh2 m0 xs eager)) g st) :
    Eventually (step1 Host.exe) (fun st' =>
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) ql (Pq rt σ S m0 ql (PQl m0 xs eager)) g' st' ∧ KeepM g g') ∨
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) qr (Pq rt σ S m0 qr (PQr m0 xs eager)) g' st' ∧ KeepM g g') ∨
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) cp (Pq rt σ S m0 cp (PCp m0 xs eager)) g' st' ∧ KeepM g g') ∨
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) mh (Pq rt σ S m0 mh (PMh m0 xs eager)) g' st' ∧ ToMh g g') ∨
      (∃ g', At2 k m0 F (Out σ S m0) (Hv m0) ps (Pq rt σ S m0 ps (PPs m0 xs eager)) g' st' ∧
        g' 23 = g 23)) st := by
  have hb := pre_base hpre
  have h14 : xs.length ≤ 2 ^ 14 := hpre.2.2.2.2.2.1
  have hend := hb.v_end
  obtain ⟨-, -, -, -, -, hmg, h49, W, N, R, rs, ds, ⟨hv, hperm, hruns, hhd, hst, hds⟩, hN, hNR, hN49,
    h23, h50, h2⟩ := hA.p
  have hlen : (W ++ (N ++ R)).length = xs.length := hperm.length_eq
  simp only [List.length_append] at hlen
  have e17 := Kit.base17 hA
  have e18 : g 18 = gotAddr "memcpy" := by
    have := hA.m.labels "memcpy@GOTPCREL" 1 rfl
    rwa [Kit.base_of (B := mh2) (r := 1) (j := 18) (n := 8) rfl] at this
  have e5 : g 5 = reg m0 .rdi := hA.fixed.regs .rdi
  have hr0 : (mh2.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 F, 792) := by
    rw [← e17]; rfl
  have hle := hds.length_le
  have hds1 := hst.1
  obtain ⟨W', X, Y, rfl, hW', hhd', hX, hY⟩ := split_top hruns hhd (i := (g 50).toNat) (by omega) (by omega)
  simp only [List.length_append] at hlen h23
  have hXl := hX.1
  have hYl := hY.1
  have hi66 : (g 50).toNat < 66 := by omega
  have e51 : topS.eval (mh2.envAt k g st.data) = BitVec.ofNat 64 (rs[(g 50).toNat]'(by omega)) :=
    load_top hr0 hst (by omega) rfl hi66
  have e25 : g 25 = BitVec.ofNat 64 (g 25).toNat := by simp
  have toN : ∀ {n : Nat}, n < 2 ^ 64 → (BitVec.ofNat 64 n).toNat = n := fun h => by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  have eX : (shr1 topS).eval (mh2.envAt k g st.data) = BitVec.ofNat 64 X.length := by
    show BinOp.apply .shr .W64 (topS.eval (mh2.envAt k g st.data)) (BitVec.ofNat 64 1) = _
    rw [e51, shr_ofNat (by omega) (by decide), hXl]
  have eY : (shr1 (.var 25)).eval (mh2.envAt k g st.data) = BitVec.ofNat 64 Y.length := by
    show BinOp.apply .shr .W64 (g 25) (BitVec.ofNat 64 1) = _
    rw [e25, shr_ofNat (by omega) (by decide), hYl]
  have esum : sumS.eval (mh2.envAt k g st.data) = BitVec.ofNat 64 (X.length + Y.length) := by
    show BinOp.apply .add .W64 ((shr1 topS).eval (mh2.envAt k g st.data))
      ((shr1 (.var 25)).eval (mh2.envAt k g st.data)) = _
    rw [eX, eY, add_ofNat]
  have estart : startS.eval (mh2.envAt k g st.data) = reg m0 .rdi + BitVec.ofNat 64 (32 * W'.length) := by
    show BinOp.apply .add .W64 (g 5) ((shl5 (.bin .sub .W64 (.var 23) sumS)).eval (mh2.envAt k g st.data)) = _
    rw [shl5_eval (E := mh2.envAt k g st.data) (a := .bin .sub .W64 (.var 23) sumS) (i := W'.length) (by
      show (BinOp.apply .sub .W64 (g 23) (sumS.eval (mh2.envAt k g st.data))).toNat = _
      rw [esum, sub_toNat (by rw [toN (by omega)]; omega), toN (by omega)]
      omega) (by omega), e5]
    rfl
  have hst' := hst.take (g 50).toNat
  have hds' := hds.take (g 50).toNat
  have hrsi : (rs.take (g 50).toNat).length = (g 50).toNat := by simp; omega
  have hdsi : (ds.take (g 50).toNat).length = (g 50).toNat := by simp; omega
  -- each leaf keeps the slice and the stack below the top
  have hkeep : ∀ {Sy : SState} {s : MachineState}, Match (mh2.envAt k g st.data) Sy s.data →
      writesWithin Sy (writable mh2) = true → StackKept Sy = true →
      ElemsAt EntAt 32 s.data.dmem (reg m0 .rdi) (W' ++ X ++ Y ++ N ++ R) ∧
        StackAt s.data.dmem (rspOf m0 - BitVec.ofNat 64 F) (rs.take (g 50).toNat) (ds.take (g 50).toNat) := by
    intro Sy s hm hww hs
    refine ⟨?_, stackAt_leaf hm hr0 hs hst' hds'⟩
    have := Kit.v_leaf hb hS hA frameCut_mh2 rfl hm hww (by simp; omega) hv
    simpa only [List.append_assoc] using this
  have hframe : ∀ {d d' : DataMem}, StackAt d (rspOf m0 - BitVec.ofNat 64 F) (rs.take (g 50).toNat)
      (ds.take (g 50).toNat) → (∀ a, Kit.FrameByte F m0 a → d'.get? a = d.get? a) →
      StackAt d' (rspOf m0 - BitVec.ofNat 64 F) (rs.take (g 50).toNat) (ds.take (g 50).toNat) :=
    fun h hfr => stackAt_of_eq h (by rw [← h.1]; exact hds'.length_le) fun o h1 h2 => hfr _ (by
      have hF : F = 784 := rfl
      have hst := hb.stack
      unfold Kit.FrameByte
      rw [toNat_add_ofNat _ _ (by rw [ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]; omega),
        ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)]
      omega)
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13⟩ := wMh2_call
  obtain ⟨-, -, s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, -⟩ := wMerge_stack
  -- `quicksort` of the left run, unsorted
  have toQl : ∀ {Sy : SState} {s : MachineState}, Match (mh2.envAt k g st.data) Sy s.data →
      Stop.Ok (mh2.envAt k g st.data) k s (.call qsLabel ql.i) →
      CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (topS.eval (mh2.envAt k g st.data)) (BitVec.ofNat 64 1))
        (BitVec.ofNat 64 0) = true →
      Sy = wMh2.S0 →
      Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 F (Out σ S m0) (Hv m0) ql
        (Pq rt σ S m0 ql (PQl m0 xs eager)) g' st' ∧ KeepM g g') s := by
    intro Sy s hm hpc h1 hSy
    subst hSy
    rw [and1_eq, e51, toN (by omega), decide_eq_true_eq] at h1
    obtain ⟨hXk, hlazy⟩ := hX.2 h1
    obtain ⟨hv1, hst1⟩ := hkeep hm (Kit.ww_of_callOk2 okMh2Ql).1 s0
    refine Eventually.mono (qs_at hb hS h14 (hqs hlazy) hSq hA frameCut_mh2 frameCut_ql (by decide) rfl rfl rfl hm c0
      hpc rfl okMh2Ql (P := W') (M := X) (R := Y ++ N ++ R) (by simpa only [List.append_assoc] using hv1)
      (by simp; omega) ((hm.regs .rdi _ c1).trans estart) ((hm.regs .rsi _ c2).trans eX)
      ((hm.regs .rdx _ c3).trans (hA.fixed.regs .rdx)) ((hm.regs .rcx _ c4).trans (hA.fixed.regs .rcx))
      (by
        show (s.data.regs.get64 .r8).toNat % 2 ^ 32 ≤ L
        rw [hm.regs .r8 _ c5]
        exact le_trans (limOf_le28 (n := shr1 topS) (by rw [eX, toN (by omega)]) (by omega)) hL)
      (by show s.data.regs.get64 .r9 = _; rw [hm.regs .r9 _ c6]; rfl) hXk
      (rs0_regsOk hb (B := ql) (g := gOf σM (mh2.envAt k g st.data)) rfl rfl rfl e17 e18).1
      (rs0_regsOk hb (B := ql) (g := gOf σM (mh2.envAt k g st.data)) rfl rfl rfl e17 e18).2
      (Q' := fun g' d => PQl m0 xs eager g' d ∧ KeepM g g') ?_)
      fun _ ⟨g', h⟩ => ⟨g', { h with p := ⟨h.p.1, h.p.2.1, h.p.2.2.1, h.p.2.2.2.1, h.p.2.2.2.2.1,
        h.p.2.2.2.2.2.1⟩ }, h.p.2.2.2.2.2.2⟩
    intro d2 X' hX' hv2 hfr
    refine ⟨⟨hmg, h49, W', X', Y, N, R, rs.take (g 50).toNat, ds.take (g 50).toNat,
      by simpa only [List.append_assoc] using hv2, ?_, hW', hhd', hframe hst1 hfr, hds', hN, hNR, hN49,
      by rw [hX'.length_eq]; exact h23, hrsi.symm, ?_, ?_, ?_, hY, estart⟩, rfl, rfl⟩
    · exact (by simpa only [List.append_assoc] using
        (((hX'.append_right (Y ++ N ++ R)).append_left W').trans
          (by simpa only [List.append_assoc] using hperm) : (W' ++ (X' ++ (Y ++ N ++ R))).Perm xs))
    · show ((shr1 topS).eval (mh2.envAt k g st.data)).toNat = _
      rw [eX, toN (by omega), hX'.length_eq]
    · show ((shr1 (.var 25)).eval (mh2.envAt k g st.data)).toNat = _
      rw [eY, toN (by omega)]
    · show (sumS.eval (mh2.envAt k g st.data)).toNat = _
      rw [esum, toN (by omega), hX'.length_eq]
  -- `quicksort` of the right run, unsorted, the left one sorted
  have toQr : ∀ {Sy : SState} {s : MachineState}, Match (mh2.envAt k g st.data) Sy s.data →
      Stop.Ok (mh2.envAt k g st.data) k s (.call qsLabel qr.i) →
      CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (g 25) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0) = true →
      Sy = wMh2.S1 →
      Eventually (step1 Host.exe) (fun st' => ∃ g', At2 k m0 F (Out σ S m0) (Hv m0) qr
        (Pq rt σ S m0 qr (PQr m0 xs eager)) g' st' ∧ KeepM g g') s := by
    intro Sy s hm hpc h1 hSy
    subst hSy
    rw [and1_eq, decide_eq_true_eq] at h1
    obtain ⟨hYk, hlazy⟩ := hY.2 h1
    obtain ⟨hv1, hst1⟩ := hkeep hm (Kit.ww_of_callOk2 okMh2Qr).1 s1
    have hrdi : reg s.data .rdi = reg m0 .rdi + BitVec.ofNat 64 (32 * (W' ++ X).length) := by
      rw [show reg s.data .rdi = _ from hm.regs .rdi _ c8]
      show BinOp.apply .add .W64 (startS.eval (mh2.envAt k g st.data))
        ((shl5 (shr1 topS)).eval (mh2.envAt k g st.data)) = _
      rw [estart, shl5_eval (E := mh2.envAt k g st.data) (a := shr1 topS) (i := X.length)
        (by rw [eX, toN (by omega)]) (by omega)]
      simp only [BinOp.apply, low_W64, ext_W64, List.length_append]
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_add]
    refine Eventually.mono (qs_at hb hS h14 (hqs hlazy) hSq hA frameCut_mh2 frameCut_qr (by decide) rfl rfl rfl hm c7
      hpc rfl okMh2Qr (P := W' ++ X) (M := Y) (R := N ++ R) (by simpa only [List.append_assoc] using hv1)
      (by simp; omega) hrdi ((hm.regs .rsi _ c9).trans eY)
      ((hm.regs .rdx _ c10).trans (hA.fixed.regs .rdx)) ((hm.regs .rcx _ c11).trans (hA.fixed.regs .rcx))
      (by
        show (s.data.regs.get64 .r8).toNat % 2 ^ 32 ≤ L
        rw [hm.regs .r8 _ c12]
        exact le_trans (limOf_le28 (n := shr1 (.var 25)) (by rw [eY, toN (by omega)]) (by omega)) hL)
      (by show s.data.regs.get64 .r9 = _; rw [hm.regs .r9 _ c13]; rfl) hYk
      (rs0_regsOk hb (B := qr) (g := gOf σM (mh2.envAt k g st.data)) rfl rfl rfl e17 e18).1
      (rs0_regsOk hb (B := qr) (g := gOf σM (mh2.envAt k g st.data)) rfl rfl rfl e17 e18).2
      (Q' := fun g' d => PQr m0 xs eager g' d ∧ KeepM g g') ?_)
      fun _ ⟨g', h⟩ => ⟨g', { h with p := ⟨h.p.1, h.p.2.1, h.p.2.2.1, h.p.2.2.2.1, h.p.2.2.2.2.1,
        h.p.2.2.2.2.2.1⟩ }, h.p.2.2.2.2.2.2⟩
    intro d2 Y' hY' hv2 hfr
    refine ⟨⟨hmg, h49, W', X, Y', N, R, rs.take (g 50).toNat, ds.take (g 50).toNat,
      by simpa only [List.append_assoc] using hv2, ?_, hW', hhd', hframe hst1 hfr, hds', hN, hNR, hN49,
      by rw [hY'.length_eq]; exact h23, hrsi.symm, ?_, ?_, ?_, estart⟩, rfl, rfl⟩
    · exact (by simpa only [List.append_assoc] using
        ((((hY'.append_right (N ++ R)).append_left (W' ++ X))).trans
          (by simpa only [List.append_assoc] using hperm) : (W' ++ X ++ (Y' ++ (N ++ R))).Perm xs))
    · show ((shr1 topS).eval (mh2.envAt k g st.data)).toNat = _
      rw [eX, toN (by omega)]
    · show ((shr1 (.var 25)).eval (mh2.envAt k g st.data)).toNat = _
      rw [eY, toN (by omega), hY'.length_eq]
    · show (sumS.eval (mh2.envAt k g st.data)).toNat = _
      rw [esum, toN (by omega), hY'.length_eq]
  -- the physical merge, the right run not empty
  have toCp : ∀ {Sy : SState} {s : MachineState}, Match (mh2.envAt k g st.data) Sy s.data →
      s.pc = Host.addrOf (k + cp.i) → edgeOkF 18 σM mh2 cp 2 Sy (writable mh2) = true →
      StackKept Sy = true → Y.length ≠ 0 →
      ∃ g', At2 k m0 F (Out σ S m0) (Hv m0) cp (Pq rt σ S m0 cp (PCp m0 xs eager)) g' s ∧ KeepM g g' := by
    intro Sy s hm hpc hok hs hY0
    obtain ⟨hv1, hst1⟩ := hkeep hm (Kit.ww_of_edgeOkF hok).1 hs
    refine ⟨_, leaf0 hb hS hA frameCut_mh2 frameCut_cp rfl rfl rfl rfl rfl (by decide) hm hpc hok e17 e18
      ⟨hmg, h49, W', X, Y, N, R, rs.take (g 50).toNat, ds.take (g 50).toNat, hv1,
        by simpa only [List.append_assoc] using hperm, hW', hhd', hst1, hds', hN, hNR, hN49, h23, hrsi.symm,
        ?_, ?_, ?_, by omega, estart⟩, rfl, rfl⟩
    · show ((shr1 topS).eval (mh2.envAt k g st.data)).toNat = _
      rw [eX, toN (by omega)]
    · show ((shr1 (.var 25)).eval (mh2.envAt k g st.data)).toNat = _
      rw [eY, toN (by omega)]
    · show (sumS.eval (mh2.envAt k g st.data)).toNat = _
      rw [esum, toN (by omega)]
  -- the merged run, to the push or the merge loop
  have toPsMh : ∀ {Sy : SState} {s : MachineState} {σ' : List (Nat × Sym)},
      Match (mh2.envAt k g st.data) Sy s.data → writesWithin Sy (writable mh2) = true →
      StackKept Sy = true →
      RunOk (reg m0 .rcx).toNat eager (gOf σ' (mh2.envAt k g st.data) 25).toNat (X ++ Y) →
      gOf σ' (mh2.envAt k g st.data) 23 = g 23 → gOf σ' (mh2.envAt k g st.data) 33 = g 33 →
      gOf σ' (mh2.envAt k g st.data) 49 = g 49 → gOf σ' (mh2.envAt k g st.data) 27 = g 27 →
      ∀ {Q' : List Ent → List Nat → Prop}, (gOf σ' (mh2.envAt k g st.data) 26).toNat = (g 50).toNat →
      Q' N (ds.take (g 50).toNat) →
      Next m0 xs eager (gOf σ' (mh2.envAt k g st.data)) s.data.dmem Q' := by
    intro Sy s σ' hm hww hs hZ e23 e33 e49 _ Q' h26 hQ
    refine merged_next hb hS hA frameCut_mh2 rfl hr0 (W := W') (Z := X ++ Y) (N := N) (R := R)
      (by simpa only [List.append_assoc] using hv) (by simpa only [List.append_assoc] using hperm) hW' hhd'
      hst' hds' hm hww hs hZ (by rw [e33]; exact hN) hNR (by rw [e23]; simp only [List.length_append]; omega)
      (by rw [h26, hrsi]) hQ
  have esorted : ((sorted2 sumS).eval (mh2.envAt k g st.data)).toNat = 2 * (X ++ Y).length + 1 := by
    rw [sorted2_toNat (E := mh2.envAt k g st.data) (x := sumS) (n := X.length + Y.length)
      (by rw [esum, toN (by omega)]) (by omega), List.length_append]
  have hempty : RunOk (reg m0 .rcx).toNat eager ((sorted2 sumS).eval (mh2.envAt k g st.data)).toNat (X ++ Y) := by
    rw [esorted]; exact runOk_sorted _
  have ejoin : ((add64 sumS sumS).eval (mh2.envAt k g st.data)).toNat = 2 * (X.length + Y.length) := by
    show (BinOp.apply .add .W64 (sumS.eval (mh2.envAt k g st.data)) (sumS.eval (mh2.envAt k g st.data))).toNat = _
    rw [esum, add_ofNat, toN (by omega)]
    omega
  have c50 : ∀ b, (CmpOp.apply .ult .W64 (g 50) (BitVec.ofNat 64 1) ||
      CmpOp.apply .eq .W64 (g 50) (BitVec.ofNat 64 1)) = b → b = decide ((g 50).toNat ≤ 1) := by
    intro b h
    rw [← h, ult_toNat, eq_toNat, BitVec.toNat_ofNat]
    by_cases h' : (g 50).toNat ≤ 1 <;> simp [h'] <;> omega
  have c50' : ∀ b, (!(CmpOp.apply .ult .W64 (g 50) (BitVec.ofNat 64 1)) &&
      !(CmpOp.apply .eq .W64 (g 50) (BitVec.ofNat 64 1))) = b → b = decide (1 < (g 50).toNat) := by
    intro b h
    rw [← h, gt_iff, BitVec.toNat_ofNat]
  have cR : ∀ b, (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64 ((shr1 (.var 25)).eval (mh2.envAt k g st.data))
      ((shr1 (.var 25)).eval (mh2.envAt k g st.data))) (BitVec.ofNat 64 0)) = b → b = !decide (Y.length = 0) := by
    intro b h
    rw [← h, and_self_eq0, eY, toN (by omega)]
  -- the push or the merge loop with the merged run `X ++ Y` encoded `enc`
  have toPs : ∀ {Sy : SState} {s : MachineState} {σ' : List (Nat × Sym)},
      Match (mh2.envAt k g st.data) Sy s.data → s.pc = Host.addrOf (k + ps.i) →
      edgeOkF 18 σ' mh2 ps 2 Sy (writable mh2) = true → StackKept Sy = true →
      RunOk (reg m0 .rcx).toNat eager (gOf σ' (mh2.envAt k g st.data) 25).toNat (X ++ Y) →
      gOf σ' (mh2.envAt k g st.data) 23 = g 23 → gOf σ' (mh2.envAt k g st.data) 33 = g 33 →
      gOf σ' (mh2.envAt k g st.data) 49 = g 49 → gOf σ' (mh2.envAt k g st.data) 27 = g 27 →
      gOf σ' (mh2.envAt k g st.data) 26 = BitVec.ofNat 64 1 → gOf σ' (mh2.envAt k g st.data) 17 = g 17 →
      gOf σ' (mh2.envAt k g st.data) 18 = g 18 → (g 50).toNat ≤ 1 →
      ∃ g', At2 k m0 F (Out σ S m0) (Hv m0) ps (Pq rt σ S m0 ps (PPs m0 xs eager)) g' s ∧ g' 23 = g 23 := by
    intro Sy s σ' hm hpc hok hs hZ e23 e33 e49 e27 e26 e17' e18' h1
    refine ⟨_, leaf0b hb hS hA frameCut_mh2 frameCut_ps rfl rfl rfl rfl (by decide) hm hpc hok
      (e17'.trans e17) (e18'.trans e18)
      (fun q hq => ?_) ⟨by unfold MgOk; rw [e27]; exact hmg, by rw [e49]; exact h49,
        toPsMh hm (Kit.ww_of_edgeOkF hok).1 hs hZ e23 e33 e49 e27 (by rw [e26, toN (by omega)]; omega)
          ⟨by rw [e49]; exact hN49, .inl (by omega)⟩⟩, e23⟩
    simp only [ps, mcut, List.mem_singleton] at hq
    subst hq
    show (gOf σ' (mh2.envAt k g st.data) 26).toNat < 66
    rw [e26, toN (by omega)]; omega
  have toMh : ∀ {Sy : SState} {s : MachineState} {σ' : List (Nat × Sym)},
      Match (mh2.envAt k g st.data) Sy s.data → s.pc = Host.addrOf (k + mh.i) →
      edgeOkF 18 σ' mh2 mh 2 Sy (writable mh2) = true → StackKept Sy = true →
      RunOk (reg m0 .rcx).toNat eager (gOf σ' (mh2.envAt k g st.data) 25).toNat (X ++ Y) →
      gOf σ' (mh2.envAt k g st.data) 23 = g 23 → gOf σ' (mh2.envAt k g st.data) 33 = g 33 →
      gOf σ' (mh2.envAt k g st.data) 49 = g 49 → gOf σ' (mh2.envAt k g st.data) 27 = g 27 →
      gOf σ' (mh2.envAt k g st.data) 26 = g 50 → gOf σ' (mh2.envAt k g st.data) 17 = g 17 →
      gOf σ' (mh2.envAt k g st.data) 18 = g 18 → 1 < (g 50).toNat →
      ∃ g', At2 k m0 F (Out σ S m0) (Hv m0) mh (Pq rt σ S m0 mh (PMh m0 xs eager)) g' s ∧ ToMh g g' := by
    intro Sy s σ' hm hpc hok hs hZ e23 e33 e49 e27 e26 e17' e18' h1
    refine ⟨_, leaf0b hb hS hA frameCut_mh2 frameCut_mh rfl rfl rfl rfl (by decide) hm hpc hok
      (e17'.trans e17) (e18'.trans e18)
      (fun q hq => ?_) ⟨by unfold MgOk; rw [e27]; exact hmg, by rw [e49]; exact h49,
        toPsMh hm (Kit.ww_of_edgeOkF hok).1 hs hZ e23 e33 e49 e27 (by rw [e26])
          ⟨by rw [e49]; exact hN49, by omega⟩⟩, e23, e26⟩
    simp only [mh, mcut, List.mem_singleton] at hq
    subst hq
    show (gOf σ' (mh2.envAt k g st.data) 26).toNat < 67
    rw [e26]; omega
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wMh2
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun s ⟨hm, hc, hpc⟩ => (toQl hm hpc hc.1 rfl).mono fun _ h => .inl h,
      fun s ⟨hm, hc, hpc⟩ => (toQr hm hpc hc.1 rfl).mono fun _ h => .inr (.inl h),
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inr (.inr (.inl (toCp hm hpc okMh2Cp s2 (by
        have := cR _ hc.1; simpa using this))))),
      fun s ⟨hm, hc, hpc⟩ => ?_,
      fun s ⟨hm, hc, hpc⟩ => ?_,
      fun s ⟨hm, hc, hpc⟩ => (toQl hm hpc hc.1 rfl).mono fun _ h => .inl h,
      fun s ⟨hm, hc, hpc⟩ => (toQr hm hpc hc.1 rfl).mono fun _ h => .inr (.inl h),
      fun s ⟨hm, hc, hpc⟩ => .done _ (.inr (.inr (.inl (toCp hm hpc okMh2Cp2 s5 (by
        have := cR _ hc.1; simpa using this))))),
      fun s ⟨hm, hc, hpc⟩ => ?_,
      fun s ⟨hm, hc, hpc⟩ => ?_,
      fun s ⟨hm, hc, hpc⟩ => ?_,
      fun s ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the previous run empty, one entry left: the push
    exact .done _ (.inr (.inr (.inr (.inr (toPs hm hpc okMh2Ps s3 hempty rfl rfl rfl rfl rfl rfl rfl
      (of_decide_eq_true (c50 _ hc.1).symm))))))
  · -- the previous run empty, more entries: the merge loop
    exact .done _ (.inr (.inr (.inr (.inl (toMh hm hpc okMh2Mh s4 hempty rfl rfl rfl rfl rfl rfl rfl
      (Nat.lt_of_not_le (of_decide_eq_false (c50 _ hc.1).symm)))))))
  · exact .done _ (.inr (.inr (.inr (.inr (toPs hm hpc okMh2Ps2 s6 hempty rfl rfl rfl rfl rfl rfl rfl
      (of_decide_eq_true (c50 _ hc.1).symm))))))
  · exact .done _ (.inr (.inr (.inr (.inl (toMh hm hpc okMh2Mh2 s7 hempty rfl rfl rfl rfl rfl rfl rfl
      (Nat.lt_of_not_le (of_decide_eq_false (c50 _ hc.1).symm)))))))
  all_goals
    have hc2 : (!(CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BinOp.apply .or .W32
        (UnOp.apply .trunc .W32 (topS.eval (mh2.envAt k g st.data))) (g 25)) (BitVec.ofNat 64 1))
        (BitVec.ofNat 64 0))) = false := hc.2.1
    have hc3 : (!(CmpOp.apply .ult .W64 (sumS.eval (mh2.envAt k g st.data)) (g 2)) &&
      !(CmpOp.apply .eq .W64 (sumS.eval (mh2.envAt k g st.data)) (g 2))) = false := hc.2.2.1
    have h1 := c50' _ hc.1
    rw [bit0_or_eq, e51, toN (by omega)] at hc2
    rw [gt_iff, esum, toN (by omega), show g 2 = reg m0 .rcx from hA.fixed.regs .rcx] at hc3
    simp only [Bool.not_eq_false', decide_eq_true_eq, decide_eq_false_iff_not, Nat.not_lt] at hc2 hc3
    have hjoin := runOk_logical hX hY hc2.1 hc3
    rw [← hXl, ← hYl] at hjoin
    have hZ : RunOk (reg m0 .rcx).toNat eager ((add64 sumS sumS).eval (mh2.envAt k g st.data)).toNat (X ++ Y) := by
      rw [ejoin]; exact hjoin
  · -- two unsorted runs that fit, two entries or more left: the merge loop
    exact .done _ (.inr (.inr (.inr (.inl (toMh hm hpc okMh2Mh3 s8 hZ rfl rfl rfl rfl rfl rfl rfl
      (of_decide_eq_true h1.symm))))))
  · -- one entry left: the push
    exact .done _ (.inr (.inr (.inr (.inr (toPs hm hpc okMh2Ps3 s9 hZ rfl rfl rfl rfl rfl rfl rfl
      (Nat.le_of_not_lt (of_decide_eq_false h1.symm)))))))

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Sort
