module

public import ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body.StepsN

/-!
# `walk::<Segment>`'s `BitDecompose` handler (x86-64), the loop: the own test, `over` and the page

From `ens`: the own test (R14 the not-own flag), the page table's bound (the bounds panic, 9665),
then an own cell's page slot (`pg_leaf`, `pgSlot_cell`) or any other's `Segment::over`
(`over_leaf`), to the slot's cell (`cell`). As `Arith/Put/StepsN.lean`, `StepsO.lean`.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)
open ProverX64V3Clmul.Execute.SegWalk.PutKit
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (below_eval atLeast_eval inRange_eval outFlag_low
  own_false own_true1 own_true2 same_of_nil mapped_sub noWrap_sub apart_sub inRange_add inRange_sub)
open ProverX64V3Clmul.Execute.SegWalk.Arith (slot_own slot_over_eq)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

public section

variable [Host] {k : Nat} {X : PCtx}

/-- **To the page's slot**: a leaf of `wN` at `pgSlot`, an own cell, its page one of the `n`. -/
theorem pg_leaf (H : BPre X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH ens (PN X fr) g st) {S : SState}
    (hok : edgeOk2 (σN S) ens pgSlot 2 S [] = true ∧
      ens.dirty.all (covered (σN S) [] ens pgSlot) = true)
    (hrax : rg S .rax = offT) (hrcx : rg S .rcx = idxT) (hown : X.d.s.own X.t = true)
    (hidx : X.t / 65536 < X.d.n)
    (hfl : ((rg S .r14).eval (ens.envAt k g st.data)).setWidth 8 = 0#8)
    {st' : MachineState} (hm : Match (ens.envAt k g st.data) S st'.data)
    (hpc : st'.pc = Host.addrOf (k + 3003)) : AtP k X pgSlot (PP X fr) st' := by
  obtain ⟨hg, hdf, hst⟩ := hA.p
  have hc : X.t < 2 ^ 28 := H.tlt
  have h33 : (ens.envAt k g st.data).vars 33 = BitVec.ofNat 64 X.t := hg.t
  have hg' : Gh X (gOf (σN S) (ens.envAt k g st.data)) :=
    hg.over H.ex (lookup_none (ks := [21, 34, 36, 37]) rfl (by decide))
  have hmul : BinOp.apply .mul .W64 (BitVec.ofNat 64 (X.t / 65536)) (BitVec.ofNat 64 8) =
      BitVec.ofNat 64 (8 * (X.t / 65536)) := by
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
    rw [Nat.mul_comm, BitVec.ofNat_mul]
  have h37 : gOf (σN S) (ens.envAt k g st.data) 37 = BitVec.ofNat 64 (X.t / 65536) := by
    show (rg S .rcx).eval _ = _
    rw [hrcx]
    exact idxT_eval h33 (by omega)
  have h36 : gOf (σN S) (ens.envAt k g st.data) 36 = BitVec.ofNat 64 (32 * (X.t % 65536)) := by
    show (rg S .rax).eval _ = _
    rw [hrax]
    exact offT_eval h33 (by omega)
  have h21 : gOf (σN S) (ens.envAt k g st.data) 21 =
      X.d.pgt + BitVec.ofNat 64 (8 * (X.t / 65536)) := by
    show (mkAdd64 (.var 45) (mkBin .mul .W64 (rg S .rcx) (.lit 8))).eval _ = _
    have hI : idxT.eval (ens.envAt k g st.data) = BitVec.ofNat 64 (X.t / 65536) :=
      idxT_eval h33 (by omega)
    rw [eval_mkAdd64, eval_mkBin, hrcx, hI]
    show g 45 + BinOp.apply .mul .W64 (BitVec.ofNat 64 (X.t / 65536)) (BitVec.ofNat 64 8) = _
    rw [hg.pgt, hmul]
  have hmemP : (X.d.pgt, 8 * X.d.n) ∈
      segRegions X.d.sa X.d.ga X.d.pgt X.d.n X.d.pg X.d.h X.d.gh X.d.s.mem.g := by
    simp [segRegions]
  have hnwP : NoWrap X.d.pgt (8 * X.d.n) := H.on.held.disj.1 _ hmemP
  have hoff : 8 * (X.t / 65536) + 8 ≤ 8 * X.d.n := by omega
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept X.d.m0.dmem st'.data.dmem := hA.kept.trans hk
  have hmapP : Mapped X.d.m0.dmem X.d.pgt (8 * X.d.n) :=
    H.on.held.mapped (X.d.pgt, 8 * X.d.n) (by simp)
  have hfr : Fresh2 X.d.m0 st'.data (Out X.d) pgSlot (gOf (σN S) (ens.envAt k g st.data)) 2 := by
    refine fresh3 (B := pgSlot) (j := 21) (n := 8) rfl hg' ?_ ?_ ?_ ?_ ?_
      (fun h ↦ absurd h (by simp [pgSlot, mkCut]))
    all_goals rw [h21]
    · exact fun i hi ↦ hk0 _ (mapped_sub hmapP hoff i hi)
    · exact noWrap_sub hnwP hoff (by decide)
    · exact apart_sub hnwP hoff (by decide) (apart_symm (H.frame.seg _ hmemP))
    · exact apart_sub hnwP hoff (by decide)
        (apart_symm ((List.pairwise_cons.1 H.on.held.disj.2).1 (X.d.pgt, 8 * X.d.n) (by simp)))
    · intro _ i hi
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact out_pgt H.toHFrame _ (by omega)
  have hsame := same_of_nil hA.wf hm (FrameAddress.edgeOk2_lim hok.1)
  have hstep : Stepped X fr (s0 X) (fun _ ↦ X.d.s.own X.t = true ∧ X.t / pageCells < X.d.n ∧
      gOf (σN S) (ens.envAt k g st.data) 21 = X.d.pgt + BitVec.ofNat 64 (8 * (X.t / pageCells)) ∧
      gOf (σN S) (ens.envAt k g st.data) 36 = BitVec.ofNat 64 (cellBytes * (X.t % pageCells)) ∧
      gOf (σN S) (ens.envAt k g st.data) 37 = BitVec.ofNat 64 (X.t / pageCells) ∧
      Flag X (gOf (σN S) (ens.envAt k g st.data))) st'.data :=
    stepped_keep H.toHFrame hst (cut_rsp (B := ens) (rest := []) rfl rfl hA hg) hk hsame rfl
      fun _ _ ↦ ⟨hown, hidx, h21, h36, h37, by unfold PutKit.Flag; simp only [hown, ↓reduceIte]; exact hfl⟩
  refine ⟨_, hA.next (B := pgSlot) (P' := PP X fr) (H' := NoH) hm hpc hok.1 hfr ?_
    (bounds_ok H.align (by
      rw [(base_rs (k := k) (B := pgSlot) (rest := [(21, 8)]) rfl).1]; exact hg'.base)
      (os := [56, 200]) (by decide))
    (fun a ha ↦ .inl (covered_all (σ := σN S) (ex := []) (fun _ _ ↦ rfl) hok.2
      (by rw [List.append_nil] at ha; exact ha.elim id False.elim)))
    ⟨hg', hm.df.trans hdf, hstep⟩⟩
  intro q hq'
  simp only [pgSlot, mkCut, List.mem_singleton] at hq'
  subst hq'
  show slotSym.eval _ = _ + BitVec.ofInt 64 0
  rw [base2 (k := k) (B := pgSlot) (j := 21) (n := 8) rfl, h21,
    show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
  show (mkAdd64 (.var 45) (mkBin .mul .W64 (.var 37) (.lit 8))).eval _ = _
  rw [eval_mkAdd64, eval_mkBin]
  show gOf (σN S) (ens.envAt k g st.data) 45 +
    BinOp.apply .mul .W64 (gOf (σN S) (ens.envAt k g st.data) 37) (BitVec.ofNat 64 8) = _
  rw [hg'.pgt, h37, hmul]

/-- **An own cell's place**: from the page's slot, the cell in its page. -/
theorem pgSlot_cell (hp : Placed code k) (H : BPre X) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH pgSlot (PP X fr) g st) :
    Eventually (step1 Host.exe) (AtP k X cell (PC X fr)) st := by
  obtain ⟨hg, hdf, σ2, h2, tb2, hs, hown, hidx, h21, h36, -, hflag⟩ := hA.p
  refine hA.walk hp wP ⟨trivial, trivial⟩ ⟨fun st' hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hown0 : (s0 X).own X.t = true := hown
  obtain ⟨hpgW, hcellA, hs1⟩ := slot_own hs.held hown0 hidx
  have hlt : X.t < pageCells * X.d.n := by
    have := hidx
    rw [Nat.div_lt_iff_lt_mul (by decide)] at this
    rwa [Nat.mul_comm]
  have hg' : Gh X (gOf (σP wP.S0) (pgSlot.envAt k g st.data)) :=
    hg.over H.ex (lookup_none (ks := [22]) rfl (by decide))
  have h22 : gOf (σP wP.S0) (pgSlot.envAt k g st.data) 22 = cellAddr X.d.pg X.t := by
    show (rg wP.S0 .rax).eval _ = _
    rw [ok_P_rax]
    show BinOp.apply .add .W64 ((pgSlot.envAt k g st.data).load 2 0 8) (g 36) = _
    simp only [BinOp.apply, low, ext, Width.bits, BitVec.setWidth_eq]
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf, base2 (k := k) (B := pgSlot) (j := 21) (n := 8) rfl,
      h21, h36, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    show BitVec.ofNat 64 (wordOf st.data.dmem _ 8) + _ = _
    rw [hpgW.2, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    rfl
  have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hk0 : Kept X.d.m0.dmem st'.data.dmem := hA.kept.trans hk
  have hsame := same_of_nil hA.wf hm (FrameAddress.edgeOk2_lim ok_PC.1)
  have hj : X.t / pageCells < X.d.n := hidx
  have hmemP := page_mem (pg := X.d.pg) (sa := X.d.sa) (ga := X.d.ga) (pgt := X.d.pgt)
    (h := X.d.h) (gh := X.d.gh) hj X.d.s.mem.g
  have hnwP := H.on.held.disj.1 _ hmemP
  have hoff : cellBytes * (X.t % pageCells) + 32 ≤ cellBytes * pageCells := by
    show 32 * (X.t % 65536) + 32 ≤ 32 * 65536
    have := Nat.mod_lt X.t (show 0 < 65536 by decide)
    omega
  have hpR : (X.d.pg (X.t / pageCells), cellBytes * pageCells) ∈ pageRegs X.d.pg X.d.n :=
    List.mem_map.2 ⟨_, List.mem_range.2 hj, rfl⟩
  have hmapP : Mapped X.d.m0.dmem (X.d.pg (X.t / pageCells)) (cellBytes * pageCells) :=
    H.on.held.mapped _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ hpR)))
  have hfr : Fresh2 X.d.m0 st'.data (Out X.d) cell
      (gOf (σP wP.S0) (pgSlot.envAt k g st.data)) 2 := by
    refine fresh3 (B := cell) (j := 22) (n := 32) rfl hg' ?_ ?_ ?_ ?_
      (fun h ↦ absurd (by decide) h) ?_
    all_goals rw [h22]
    · exact fun i hi ↦ hk0 _ (mapped_sub hmapP hoff i hi)
    · exact noWrap_sub hnwP hoff (by decide)
    · exact apart_sub hnwP hoff (by decide) (apart_symm (H.frame.seg _ hmemP))
    · exact apart_sub hnwP hoff (by decide)
        (apart_symm ((List.pairwise_cons.1 H.on.held.disj.2).1 _ (List.mem_cons_of_mem _
          (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_append_left _ hpR))))))
    · exact fun _ i hi ↦ .inl (.inr (.inr (.inr (.inl ⟨X.t, hlt, hown, inRange_add hi⟩))))
  have hcell' : CellAt st'.data.dmem (cellAddr X.d.pg X.t) (cx X) :=
    CellAt.agree hcellA fun i _ ↦ hsame _
  have hstep : Stepped X fr (s1 X) (fun h2 ↦
      CellAt st'.data.dmem (gOf (σP wP.S0) (pgSlot.envAt k g st.data) 22) (cx X) ∧
      SlotPlace X h2 (gOf (σP wP.S0) (pgSlot.envAt k g st.data) 22) ∧
      Flag X (gOf (σP wP.S0) (pgSlot.envAt k g st.data))) st'.data := by
    have e1 : s1 X = s0 X := hs1
    rw [e1]
    exact stepped_keep H.toHFrame (Q := fun _ ↦ True) ⟨σ2, h2, tb2, hs, trivial⟩
      (cut_rsp (B := pgSlot) (rest := [(21, 8)]) rfl rfl hA hg) hk hsame rfl
      fun _ _ ↦ ⟨by rw [h22]; exact hcell', .inl ⟨hown, h22, hlt⟩, hflag⟩
  exact .done _ ⟨_, hA.next (B := cell) (P' := PC X fr) (H' := NoH) hm hpc ok_PC.1 hfr
    (fun q hq ↦ by cases hq)
    (bounds_ok H.align (by
      rw [(base_rs (k := k) (B := cell) (rest := [(22, 32)]) rfl).1]; exact hg'.base)
      (os := [56, 200]) (by decide))
    (fun a ha ↦ .inl (covered_all (σ := σP wP.S0) (ex := []) (fun _ _ ↦ rfl) ok_PC.2
      (by rw [List.append_nil] at ha; exact ha.elim id False.elim)))
    ⟨hg', hm.df.trans hdf, hstep⟩⟩

/-- **Through `Segment::over`**: a leaf of `wN` at `over`'s call, a cell not own; `over`'s
contract; at `cell`, the overlay bucket's cell, or a stop entry in `over`. -/
theorem over_leaf (hO : OverSpec X.d.rt X.d.S) (H : BPre X)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH ens (PN X fr) g st) (hown : X.d.s.own X.t = false)
    (hfl : ((rg wN.S0 .r14).eval (ens.envAt k g st.data)).setWidth 8 = 1#8)
    {st1 : MachineState} (hm : Match (ens.envAt k g st.data) wN.S0 st1.data)
    (hpc : Stop.Ok (ens.envAt k g st.data) k st1 (.call overLabel 3010)) :
    Eventually (step1 Host.exe) (fun st' ↦ AtP k X cell (PC X fr) st' ∨ AtStop st') st1 := by
  obtain ⟨hg, hdf, hst⟩ := hA.p
  obtain ⟨-, hlim, -, hrsp, hrdi, hrsi⟩ := ok_NO
  have hc : X.t < 2 ^ 28 := H.tlt
  have hwf := hA.wf
  have hreg := regions_eq (k := k) (B := ens) (rest := []) rfl hg (d := st.data)
  have hb0 : (ens.envAt k g st.data).base 0 = X.d.R - 8#64 := Env.base_eq (by rw [hreg]; rfl)
  have hb1 : (ens.envAt k g st.data).base 1 = X.d.sa := Env.base_eq (by rw [hreg]; rfl)
  have hr0 : rspOf st.data = X.d.R := cut_rsp (B := ens) (rest := []) rfl rfl hA hg
  have hr1 : rspOf st1.data = X.d.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show (ens.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [hb0]
    exact BitVec.add_zero _
  have hrdi1 : reg st1.data .rdi = X.d.sa := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi]
    show (ens.envAt k g st.data).base 1 + BitVec.ofInt 64 0 = _
    rw [hb1]
    exact BitVec.add_zero _
  have hrsi1 : u32Arg st1.data .rsi = X.t := by
    show ((st1.data.regs.get64 .rsi).setWidth 32).toNat = _
    rw [hm.regs .rsi _ hrsi,
      trunc_eval (e := .var 33) (env := ens.envAt k g st.data) hg.t (by omega), BitVec.toNat_setWidth,
      FrameAddress.toNat_ofNat_lt (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
  have hnwF : NoWrap (X.d.R - 8#64) 2808 := H.frame.noWrap
  have hk1 := hm.kept_ro hwf
  have hw1 : SameOutside st.data.dmem st1.data.dmem (InRange (X.d.R - 8#64) 8) := fun p hp ↦
    hm.sameOutside_within hwf hlim p fun ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ hp (by
      simp only [limCall, List.mem_singleton] at hq
      subst hq
      rw [hreg] at hb
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only at h1 h2
      unfold NoWrap at hnwF
      exact (ProverX64V3Clmul.Runtime.inRange_iff (by omega)).2 ⟨by omega, h2⟩)
  obtain ⟨σ2, h2, tb2, -, hPc, hpost⟩ :=
    stepped_call H.toHFrame (frIn_of H.toHFrame (fr := fr) (by decide)) hst hr0 hdf rfl hr1
      (hm.df.trans hdf) hk1 hw1 fun p h ↦ ⟨slot_frame H.toHFrame h, .inr (.inl h)⟩
  have e : (s0 X).slot X.t = (s0 X).over X.t := slot_over_eq (s := s0 X) hown
  have hmap0 : ∀ (r : Nat) (b : BitVec 64) (n : Nat),
      (ens.envAt k g st.data).regions[r]? = some (b, n) → ∀ i < n,
        (X.d.m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome := by
    intro r b n hb i hi
    rw [hreg] at hb
    rcases r with _ | _ | r
    · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact H.frame.mapped i hi
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
        Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      exact H.on.held.mapped _ List.mem_cons_self i hi
    · simp at hb
  have hS := hO σ2 h2 (s0 X) X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh tb2
  unfold SpecOrStop at hS
  have hPc' : SegCallPre X.d.rt X.d.S σ2 (reg st1.data .rdi) h2 (s0 X) X.d.pg X.d.pgt X.d.ga
      X.d.n X.d.gh tb2 st1.data := by rw [hrdi1]; exact hPc
  refine (hA.callS (Stp := AtStop) (B := cell) (σ := σO wN.S0) (res := resOver) (resM := [])
    (p := 2) (cp := []) (H' := NoH) (P' := PC X fr) (lim := limCall) (clim := climSeg)
    (Rc := FrameAddress.RcIns (ens.envAt k g st.data) X.d)
    (Pc := fun m ↦ SegCallPre X.d.rt X.d.S σ2 (reg m .rdi) h2 (s0 X) X.d.pg X.d.pgt X.d.ga X.d.n
      X.d.gh tb2 m)
    (Qc := fun m m' ↦ SegCallPost X.d.rt X.d.S σ2 (reg m .rdi) h2 (s0 X) X.d.pg X.d.pgt X.d.ga
      X.d.n X.d.gh tb2 ((s0 X).over (u32Arg m .rsi)).2 (fun _ ↦ False)
      (fun h' m' ↦ ∃ i ≤ h'.x.over.mask, (h'.x.over.ctrl i).toNat < 0x80 ∧
        h'.x.over.key i = u32Arg m .rsi ∧ reg m' .rax = bucketAt h'.x.overCtrl i + 8#64 ∧
        CellAt m'.dmem (reg m' .rax) ((s0 X).over (u32Arg m .rsi)).1) m m')
    hm hpc hS hPc' rfl ok_NO.1
    ?_).mono
    fun _ h ↦ h.imp (fun h ↦ ⟨_, h⟩) id
  intro st2 hq
  have hq' : SegCallPost X.d.rt X.d.S σ2 X.d.sa h2 (s0 X) X.d.pg X.d.pgt X.d.ga X.d.n X.d.gh tb2
      ((s0 X).over X.t).2 (fun _ ↦ False)
      (fun h' m' ↦ ∃ i ≤ h'.x.over.mask, (h'.x.over.ctrl i).toNat < 0x80 ∧
        h'.x.over.key i = X.t ∧ reg m' .rax = bucketAt h'.x.overCtrl i + 8#64 ∧
        CellAt m'.dmem (reg m' .rax) ((s0 X).over X.t).1) st1.data st2.data := by
    have := hq
    simp only [hrsi1, hrdi1] at this
    exact this
  obtain ⟨hsv, hdf2, ⟨σ3, h3, tb3, hs3, i, hi, hfull, hkey, hrax, hcell⟩, hchg⟩ := hpost hq'
  have hg2 : Gh X (gC (σO wN.S0) resOver [] (ens.envAt k g st.data) st2.data) :=
    hg.overC H.ex (lookup_none (ks := [34]) rfl (by decide))
      (fun q hq ↦ by
        simp only [resOver, List.mem_singleton] at hq
        subst hq
        intro h; rcases (show (22 : Nat) ∈ keptGh ∨ 50 ≤ 22 from h) with h | h
        · simp [keptGh] at h
        · omega)
  have g22 : gC (σO wN.S0) resOver [] (ens.envAt k g st.data) st2.data 22 = reg st2.data .rax :=
    rfl
  obtain ⟨b, hb, o, ho32, hbo⟩ := hs3.held.overCell_at hi hfull
  have hnwb : NoWrap b.1 b.2 := hs3.held.disj.1 _ (mem_segRegions hb)
  have hcellA : reg st2.data .rax = b.1 + BitVec.ofNat 64 o := hrax.trans hbo
  have hF3 := (FrameOk.of_step H.on H.frame H.lookupsOff hs3).1
  have hfr : Fresh2 X.d.m0 st2.data (Out X.d) cell
      (gC (σO wN.S0) resOver [] (ens.envAt k g st.data) st2.data) 2 := by
    refine fresh3 (B := cell) (j := 22) (n := 32) rfl hg2 ?_ ?_ ?_ ?_
      (fun h ↦ absurd (by decide) h) ?_
    all_goals rw [g22, hcellA]
    · exact mapped_sub (hs3.held.live b hb).2.1 ho32
    · exact noWrap_sub hnwb ho32 (by decide)
    · exact apart_sub hnwb ho32 (by decide) (apart_symm (hF3.seg b (mem_segRegions hb)))
    · exact apart_sub hnwb ho32 (by decide)
        (apart_symm ((List.pairwise_cons.1 hs3.held.disj.2).1 b (by simp [hb])))
    · intro _ j hj
      exact (blocks_out hs3 ⟨b, hb, inRange_sub hnwb ho32 (inRange_add hj)⟩).imp_right
        Option.isNone_iff_eq_none.mp
  have chg : ∀ a, st2.data.dmem.get? a ≠ st1.data.dmem.get? a →
      InLim (ens.envAt k g st.data) climSeg a ∨ Out X.d a ∨ Unm X.d.m0 a := fun a hne ↦ by
    rcases hchg a hne with h | h | h
    · have hnwS : NoWrap X.d.sa segBytes := H.on.held.disj.1 _ List.mem_cons_self
      obtain ⟨h1, h2⟩ := (ProverX64V3Clmul.Runtime.inRange_iff hnwS).1 h
      exact .inl (FrameAddress.inLim_of (b := X.d.sa) (sz := 272) (by rw [hreg]; rfl) (by omega)
        (by unfold segBytes at h2; omega))
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  refine ⟨⟨FrameAddress.rc_frame (c := X.d) hA rfl hmap0 chg, fun a h ↦ h.out,
    fun r b n hb i hi ↦ FrameAddress.RcIns.apart hb hi, hsv.2, fun r hr ↦ hsv.1 r hr⟩,
    (fun _ h ↦ by cases h), hfr, (fun q hq ↦ by cases hq),
    fun q hq ↦ bounds_ok H.align (by
      rw [(base_rs (k := k) (B := cell) (rest := [(22, 32)]) rfl).1]; exact hg2.base)
      (os := [56, 200]) (by decide) q hq,
    fun a ha ↦ Or.inl (covered_all (gC_gok _ _ _ _ _) ok_NO.2.2.1 (ha.elim id False.elim)),
    hg2, hdf2, σ3, h3, tb3, ?_, ?_⟩
  · unfold s1
    rw [e]
    exact hs3
  · refine ⟨?_, .inr ⟨hown, i, hi, hfull, hkey, hrax⟩, ?_⟩
    · unfold cx
      rw [e]
      exact hcell
    · unfold PutKit.Flag
      simp only [hown, Bool.false_eq_true, ↓reduceIte]
      exact hfl

/-- **The own test and the slot**: from `ens`, an own cell's page slot (`pgSlot`), any other's
cell through `Segment::over` (`cell`), or a stop entry (the page table's bound, `over`). -/
theorem ens_next (hp : Placed code k) (hO : OverSpec X.d.rt X.d.S) (H : BPre X)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH ens (PN X fr) g st) :
    Eventually (step1 Host.exe)
      (fun st' ↦ AtP k X pgSlot (PP X fr) st' ∨ AtP k X cell (PC X fr) st' ∨ AtStop st') st := by
  have hg : Gh X g := hA.p.1
  have hc : X.t < 2 ^ 28 := H.tlt
  obtain ⟨ho0, ho1, ho2, ho3⟩ := own_lt H.toHFrame
  have hn : X.d.n < 2 ^ 64 := by
    have e : (256 : Nat) ^ 8 = 2 ^ 64 := by norm_num
    exact e ▸ FrameAddress.wordAt_lt H.on.held.full.pages.2
  have h33 : (ens.envAt k g st.data).vars 33 = BitVec.ofNat 64 X.t := hg.t
  have eA : ((SBool.cmp .ult .W32 (.un (.bytes 0 4) .W64 (.var 40)) (.var 33)).not.and
      (SBool.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 40)) (.var 33)).not).eval
      (ens.envAt k g st.data) = decide (X.t < X.d.s.seg.own.1.1) :=
    below_eval h33 hg.own0 (by omega) ho0
  have eB : (SBool.cmp .ult .W32 (.var 33) (.un (.bytes 0 4) .W64 (.var 41))).not.eval
      (ens.envAt k g st.data) = decide (X.d.s.seg.own.1.2 ≤ X.t) :=
    atLeast_eval h33 hg.own1 (by omega) ho1
  have eC : (SBool.cmp .eq .W8 (.bin .and .W8 (.bin .merge .W8 (.reg .rsi)
      (.ite ((SBool.cmp .ult .W32 (.un (.bytes 0 4) .W64 (.var 42)) (.var 33)).or
        (SBool.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 42)) (.var 33))) (.lit 1) (.lit 0)))
      (.bin .merge .W8 (.reg .rdx) (.ite (SBool.cmp .ult .W32 (.var 33)
        (.un (.bytes 0 4) .W64 (.var 43))) (.lit 1) (.lit 0)))) (.lit 0)).eval
      (ens.envAt k g st.data) =
      decide (¬ (X.d.s.seg.own.2.1 ≤ X.t ∧ X.t < X.d.s.seg.own.2.2)) := by
    rw [inRange_eval _ _ h33 hg.own2 hg.own3 (by omega) ho2 ho3]
    by_cases h1 : X.d.s.seg.own.2.1 ≤ X.t <;> by_cases h2 : X.t < X.d.s.seg.own.2.2 <;>
      simp [h1, h2]
  have eI : (SBool.cmp .ult .W64 (.bin .shr .W32 (.un .trunc .W32 (.var 33)) (.lit 16))
      (.var 46)).not.eval (ens.envAt k g st.data) = decide (¬ X.t / 65536 < X.d.n) := by
    show (!(SBool.cmp .ult .W64 idxT (.var 46)).eval _) = _
    have hL : (SBool.cmp .ult .W64 idxT (.var 46)).eval (ens.envAt k g st.data) =
        decide (X.t / 65536 < X.d.n) := pageLtT_eval h33 hg.n (by omega) hn
    rw [hL]
    by_cases h : X.t / 65536 < X.d.n <;> simp [h]
  have fl : low .W8 (flagT.eval (ens.envAt k g st.data)) =
      if decide (X.d.s.seg.own.2.1 ≤ X.t) && decide (X.t < X.d.s.seg.own.2.2) then 0#8 else 1#8 :=
    outFlag_low (.reg .r14) (.reg .rcx) h33 hg.own2 hg.own3 (by omega) ho2 ho3
  have fl0 : X.d.s.seg.own.2.1 ≤ X.t ∧ X.t < X.d.s.seg.own.2.2 →
      ((rg wN.S2 .r14).eval (ens.envAt k g st.data)).setWidth 8 = 0#8 := fun h ↦ by
    rw [ok_N_regs.2.1]
    exact fl.trans (by simp [h.1, h.2])
  have fl1 : ¬ (X.d.s.seg.own.2.1 ≤ X.t ∧ X.t < X.d.s.seg.own.2.2) →
      ((rg wN.S0 .r14).eval (ens.envAt k g st.data)).setWidth 8 = 1#8 := fun h ↦ by
    rw [ok_N_regs.1]
    refine fl.trans ?_
    by_cases h1 : X.d.s.seg.own.2.1 ≤ X.t
    · have h2 : ¬ X.t < X.d.s.seg.own.2.2 := fun h2 ↦ h ⟨h1, h2⟩
      simp [h2]
    · simp [h1]
  have fl4 : ((rg wN.S4 .r14).eval (ens.envAt k g st.data)).setWidth 8 = 0#8 := by
    rw [ok_N_regs.2.2.2.2.1]
    rfl
  have over_ : ∀ st', (X.t < X.d.s.seg.own.1.1 ∨ X.d.s.seg.own.1.2 ≤ X.t) →
      ¬ (X.d.s.seg.own.2.1 ≤ X.t ∧ X.t < X.d.s.seg.own.2.2) →
      Match (ens.envAt k g st.data) wN.S0 st'.data →
      Stop.Ok (ens.envAt k g st.data) k st' (.call overLabel 3010) →
      Eventually (step1 Host.exe)
        (fun st' ↦ AtP k X pgSlot (PP X fr) st' ∨ AtP k X cell (PC X fr) st' ∨ AtStop st') st' :=
    fun st' h1 h2 hm hpc ↦ (over_leaf hO H hA (own_false h1 h2) (fl1 h2) hm hpc).mono
      fun _ h ↦ h.elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr h)
  refine hA.walk hp wN ⟨rfl, trivial, trivial, rfl, trivial, trivial, trivial, trivial, trivial⟩
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩ <;> intro st' ⟨hm, hcd, hpc⟩ <;>
    simp only [CondsOk, AllOf, eA, eB, eC, eI, decide_eq_true_eq, decide_eq_false_iff_not,
      not_not, and_true] at hcd
  · exact over_ st' (by omega) (by omega) hm hpc
  · exact panic_leaf hp H.toHFrame (B := ens) (rest := []) rfl hA hg ok_Npanic.1 hm hpc
      fun _ h ↦ .inr (.inr h)
  · exact .done _ (.inl (pg_leaf H hA ok_NP2 ok_N_regs.2.2.1 ok_N_regs.2.2.2.1
      (own_true2 (by omega)) (by omega) (fl0 (by omega)) hm hpc))
  · exact over_ st' (by omega) (by omega) hm hpc
  · exact panic_leaf hp H.toHFrame (B := ens) (rest := []) rfl hA hg ok_Npanic.1 hm hpc
      fun _ h ↦ .inr (.inr h)
  · exact .done _ (.inl (pg_leaf H hA ok_NP2 ok_N_regs.2.2.1 ok_N_regs.2.2.2.1
      (own_true2 (by omega)) (by omega) (fl0 (by omega)) hm hpc))
  · exact panic_leaf hp H.toHFrame (B := ens) (rest := []) rfl hA hg ok_Npanic.2 hm hpc
      fun _ h ↦ .inr (.inr h)
  · exact .done _ (.inl (pg_leaf H hA ok_NP4 ok_N_regs.2.2.2.2.2.1
      ok_N_regs.2.2.2.2.2.2 (own_true1 (by omega)) (by omega) fl4 hm hpc))

end

end ProverX64V3Clmul.Execute.SegWalk.BitDecompose.Body
