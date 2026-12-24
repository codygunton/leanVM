module

public import ProverX64V3Clmul.Execute.SegWalk.Alloc.Contract
public import ProverX64V3Clmul.Execute.SegWalk.Alloc.Put.Start
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Loop

/-!
# `walk::<Segment>`'s allocation path (x86-64), the put: to the next hint

- `exit_next`: from `exit` (247), `next_free'` to `524(%rsp)`, the hint loop's next hint (250);
- `put_next`: from the put's entry (4328), on a machine the path stepped to `s1` with the handler's
  end so far, `put(cell, v)` done and `next_free'` stored at the next hint (`HandlerNext`,
  `NextFreeAt`), or a stop entry.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.Alloc.Put

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PX AtP LPre Stepped)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open LeanVM.Parameters (E)

public section

variable [Host] {k : Nat} {X : PCtx} {nf' : Nat} {c : HCtx}

/-- **A byte of `next`'s dirty ranges in the frame is one the path writes** (`Alloc.fw`). -/
theorem next_dirty_fw (HX : HFrame X.d) {g : Nat → BitVec 64} (hg : Gh X g) {d : MachineData}
    {p : BitVec 64} (h : InLim (next.envAt k g d) next.dirty p)
    (hp : InRange (frameReg X.d.R).1 (frameReg X.d.R).2 p) : Alloc.fw X.d p := by
  obtain ⟨q, hq, b, sz, hb, h1, h2⟩ := h
  rw [PutKit.regions_eq (k := k) (B := next) (rest := []) rfl hg] at hb
  have hnwF : NoWrap (X.d.R - 8#64) 2808 := HX.frame.noWrap
  have hnwS : NoWrap X.d.sa 272 := HX.on.held.disj.1 _ List.mem_cons_self
  have hpF : (X.d.R - 8#64).toNat ≤ p.toNat ∧ p.toNat < (X.d.R - 8#64).toNat + 2808 :=
    (ProverX64V3Clmul.Runtime.inRange_iff hnwF).1 hp
  simp only [next, mkCut, dirtyRs, List.cons_append, List.nil_append, List.mem_cons,
    List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl <;>
    simp only [List.map_nil, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb <;> obtain ⟨rfl, rfl⟩ := hb <;> dsimp only at h1 h2
  · refine .inl ?_
    rw [ProverX64V3Clmul.Runtime.inRange_iff (by unfold NoWrap at hnwF; omega)]
    omega
  · have := (PutKit.lim0_in HX (lo := 200) (hi := 224) (by decide) (by decide) h1 h2).1
    refine .inr (.inr (.inl (inRange_of_off (o := 0) (k := 24) ?_ (by simp only [errBytes]; omega)
      (by simpa using this))))
    have := ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (a := X.d.R - 8#64) (i := 200)
      (by unfold NoWrap at hnwF; omega)
    unfold NoWrap
    rw [FrameAddress.sub8_add _ _ (by decide)] at this
    rw [show (192#64 : BitVec 64) = BitVec.ofNat 64 (200 - 8) from rfl, this]
    simp only [errBytes]; unfold NoWrap at hnwF; omega
  · have hpS : InRange X.d.sa 272 p := by
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnwS]; omega
    exact (ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnwF hnwS
      (HX.frame.seg _ List.mem_cons_self) hp hpS).elim
  · have := (PutKit.lim0_in HX (lo := 532) (hi := 536) (by decide) (by decide) h1 h2).1
    exact .inr (.inr (.inr (.inl (inRange_of_off (o := 0) (k := 4) (by
      have e := ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (a := X.d.R - 8#64) (i := 532)
        (by unfold NoWrap at hnwF; omega)
      rw [FrameAddress.sub8_add _ _ (by decide)] at e
      unfold NoWrap
      rw [show (524#64 : BitVec 64) = BitVec.ofNat 64 (532 - 8) from rfl, e]
      unfold NoWrap at hnwF; omega) (by decide) (by simpa using this)))))

/-- **From `exit`**: `next_free'` to `524(%rsp)`, at the hint loop's next hint: the piece's end,
`put` done, `next_free'` at `524`. -/
theorem exit_next (hp : Placed code k) (H : LPre X fr []) (S : StartAt X nf')
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH exit (PX X fr) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (k + 250) ∧
      HandlerEnd X.d (Alloc.fw X.d) Alloc.kept st'.data ∧
      Stepped X fr (X.d.s.put X.t X.v) (fun _ ↦ True) st'.data ∧
      WordAt st'.data.dmem (X.d.R + 524#64) 4 nf') st := by
  obtain ⟨hg, hdf, hst⟩ := hA.p
  refine hA.walk hp wX ⟨trivial, trivial⟩ ⟨fun st' hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hg' : Gh X (gOf [] (exit.envAt k g st.data)) := hg
  have hB : At2 k X.d.m0 8 (Out X.d) NoH next (fun g _ ↦ Gh X g)
      (gOf [] (exit.envAt k g st.data)) st' :=
    hA.next (B := next) (σ := []) (p := 2) (lim := limNf) hm hpc ok_XN.1
      (fresh2_none (by decide)) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
      (fun a ha ↦ .inl (covered_all (σ := []) (ex := []) (fun _ _ ↦ rfl) ok_XN.2
        (ha.elim id False.elim))) hg'
  have hdf' : st'.data.df = false := hm.df.trans hdf
  have hb0 : (next.envAt k (gOf [] (exit.envAt k g st.data)) st'.data).base 0 = X.d.R - 8#64 := by
    rw [(PutKit.base_rs (k := k) (B := next) (rest := []) rfl).1, hg'.base]
  have hnf : nf' < 256 ^ 4 := FrameAddress.wordAt_lt S.nfW
  refine .done _ ⟨hpc, exit_endG H.toHFrame hB
    (by rw [PutKit.regions_eq (k := k) (B := next) (rest := []) rfl hg']; rfl) rfl
    (fun r hr ↦ by simp only [Alloc.kept, List.mem_singleton] at hr; subst hr; rfl) hdf'
    fun _ h hp ↦ next_dirty_fw H.toHFrame hg' h hp,
    PutKit.stepped_frame H.toHFrame hst (PutKit.cut_rsp (B := exit) (rest := []) rfl rfl hA hg)
      (hm.kept_ro hA.wf) (hm.sameOutside_within hA.wf (FrameAddress.edgeOk2_lim ok_XN.1))
      (fun p ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ by
        rw [PutKit.regions_eq (k := k) (B := exit) (rest := []) rfl hg] at hb
        simp only [limNf, List.mem_singleton] at hq
        subst hq
        simp only [List.map_nil, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        obtain ⟨hr, hf⟩ := PutKit.lim0_in H.toHFrame (lo := 532) (hi := 536) (by decide)
          (by decide) h1 h2
        exact ⟨hf, .inr (.inr ⟨(524, 4), by simp [fr], hr⟩)⟩)
      (ProverAsm.Model.Segments.SegMem.keeps_put X.d.s X.t X.v).1, ?_⟩
  have hb : Sym.bytesOf (BitVec.ofNat 64 nf') 0 4 = BitVec.ofNat 64 nf' := by
    unfold Sym.bytesOf
    rw [FrameAddress.toNat_ofNat_lt (by omega), Nat.mul_zero, Nat.pow_zero, Nat.div_one,
      Nat.mod_eq_of_lt (show nf' < 2 ^ (8 * 4) by omega)]
  have := PutKit.cut_word hB (r := 0) (off := 532) (n := 4)
    (v := .un (.bytes 0 4) .W64 (.var 50)) (by simp [next, mkCut, frameWords]) (x := nf')
    (by
      show (Sym.bytesOf (gOf [] (exit.envAt k g st.data) 50) 0 4).toNat = _
      rw [show (gOf [] (exit.envAt k g st.data)) 50 = BitVec.ofNat 64 nf' from S.g50 hg', hb]
      exact FrameAddress.toNat_ofNat_lt (by omega)) hnf
  rwa [hb0, FrameAddress.sub8_add _ _ (by decide)] at this

/-- **The put to the next hint**, from its entry (4328): on the machine `m` the path stepped to
`s1` (RSP `R`, the handler's end so far), RBX the cell, R14 the word's first lane (its others
zero), RDI the segment, `next_free'` at `1092(%rsp)`: `put(cell, v)` done, `next_free'` at
`524(%rsp)`, at the next hint; or a stop entry. -/
theorem put_next (hp : Placed code k) (hO : OverSpec c.rt c.S)
    (hG : ProverAsm.Statement.RawVec.GrowOneSpecFor ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S) (hSp : SpreadSpec c.rt c.S) (H : HFrame c) {σ1 : RtState} {h1 : SegHdrs}
    {s1 : SegMem GPow} {tb1 : Option GPowHdr} {m : MachineData}
    (hs : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W σ1 h1 s1 tb1
      c.m0 m) (hown : s1.seg.own = c.s.seg.own) (hr : rspOf m = c.R) (hdf : m.df = false)
    (E1 : HandlerEnd c (Alloc.fw c) Alloc.kept m) {cell : Nat} {v : E} (hcl : cell < 2 ^ 28)
    (hrbx : reg m .rbx = BitVec.ofNat 64 cell) (hr14 : reg m .r14 = v.c0.lane.toBitVec)
    (hv1 : v.c1.lane.toNat = 0) (hv2 : v.c2.lane.toNat = 0) (hrdi : reg m .rdi = c.sa)
    (hseg : WordAt m.dmem c.R 8 c.sa.toNat) (hnf : WordAt m.dmem (c.R + 1092#64) 4 nf') :
    Eventually (step1 Host.exe) (fun st ↦ (st.pc = Host.addrOf (k + 250) ∧
      HandlerNext c (Alloc.fw c) Alloc.kept (s1.put cell v) st.data ∧ NextFreeAt c nf' st.data) ∨
      AtStop st) ⟨m, Host.addrOf (k + 4328)⟩ := by
  let X : PCtx := ⟨c.at σ1 h1 s1 tb1 m, cell, v, nfEx nf'⟩
  have HX : HFrame X.d := HFrame.at H hs hr hdf hown
  have L : LPre X fr [] :=
    { HX with
      ex := fun p hp ↦ by
        simp only [X, nfEx, List.mem_singleton] at hp
        subst hp
        exact ⟨le_rfl, rfl⟩
      tlt := hcl
      frIn := PutKit.frIn_of HX (by decide)
      osOk := fun _ h ↦ by cases h }
  have S : StartAt X nf' :=
    { rbx := hrbx, r14 := hr14, rdi := hrdi, segW := hseg, nfW := hnf, df := hdf, ex := rfl,
      v1 := hv1, v2 := hv2 }
  refine (put_run hp hO hG hSp L S).bind fun st' h ↦ h.elim (fun ⟨g', hB⟩ ↦ ?_)
    fun h ↦ .done _ (.inr h)
  refine (exit_next hp L S hB).mono fun st'' ⟨hpc, E2, hst, hw⟩ ↦ .inl ⟨hpc, ?_, hw⟩
  exact { HandlerEnd.after E1 (c' := X.d) rfl rfl E2 with
    step := PutKit.stepped_trans H hown hs hr X rfl (PutKit.frIn_of HX (by decide)) hst }

end

end ProverX64V3Clmul.Execute.SegWalk.Alloc.Put
