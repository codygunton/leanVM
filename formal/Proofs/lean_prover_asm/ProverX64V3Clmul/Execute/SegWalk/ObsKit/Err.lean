module

public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Leaves
public import ProverX64V3Clmul.Execute.SegWalk.CellAddress.Err
public import ProverX64V3Clmul.Execute.SegWalk.PutEach.Contract

/-!
# A bit or limb hint's error paths (x86-64), over a `PutKit` piece

A bit or limb handler faults on its way to the loop (the value's cell past `MAX_CELLS`, a word
not in `K`, no logarithm, the bits' base): `ExecError::new` from a cut of the piece (`PutKit`'s
convention, region 0 the frame from `R - 8`, region 1 the segment), the machine stepped to `s1`,
then a leaf to one of the error exits (`PutEach.errExits`).

- `err_leaf`: the call of `ExecError::new` from such a cut (`ErrStep.err_call`), to the cut after it
  with `PErr` over the bases (`Base`: the error's result ghosts `40`, `42` are the kit's own
  ranges', so the kit's ghosts are not kept across it);
- `err_exit`: from there to an exit cut over the frame and the segment (`ErrStep.err_out`), the
  handler's end with the error stored, the frame written only in `fwRs` (`DirtyIn`, checked by
  `decide`);
- `wp_W`, `lim_frame`, `dirty_fw`: a piece's writes are the handler's, a walk's writes in region 0
  are frame bytes, an exit cut's dirty frame bytes are the handler's.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.ObsKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF WP FrIn rs regions_rs slot_frame)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **The frame's and the segment's bases**, ghosts `17` and `20`: what an error path keeps. -/
def Base (X : PCtx) (g : Nat → BitVec 64) : Prop := g 17 = X.d.R - 8#64 ∧ g 20 = X.d.sa

/-- **A cut's dirty ranges are the handler's writes `fwRs`** (offsets from `R`): the segment's,
the return slot, or frame ranges `(lo, hi)` of region 0 with `(lo - 8, hi - lo)` in `fwRs`. -/
def DirtyIn (D : List (Nat × Nat × Nat)) (fwRs : List (Nat × Nat)) : Bool :=
  D.all fun q ↦ (q.1 == 1 && decide (q.2.2 ≤ 272)) || (q.1 == 0 && ((q.2.1 == 0 && q.2.2 == 8) ||
    (decide (8 ≤ q.2.1) && decide (q.2.1 ≤ q.2.2) && decide (q.2.2 ≤ 2808) &&
      fwRs.contains (q.2.1 - 8, q.2.2 - q.2.1))))

end

public section

variable [Host] {k : Nat} {X : PCtx} {fr : List (Nat × Nat)}

/-- **A piece's writes are the handler's.** -/
theorem wp_W (H : HFrame X.d) (hfr : FrIn X fr) {p : BitVec 64} (h : WP X fr p) : X.d.W p := by
  rcases h with hs | hs | ⟨q, hq, hin⟩
  · exact .inl hs
  · exact .inr (slot_frame H hs)
  · exact .inr (hfr q hq p hin)

/-- **A walk's writes in region 0** (`(0, lo, hi)`, `hi ≤ 2808`) are frame bytes. -/
theorem lim_frame (H : HFrame X.d) {B : Cut2} {rest : List (Nat × Nat)} (hrs : B.rs = rs ++ rest)
    {g : Nat → BitVec 64} (hg : Gh X g) {d : MachineData} {lim : List (Nat × Nat × Nat)}
    (hl : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 2808) :
    ∀ a, InLim (B.envAt k g d) lim a → InRange (frameReg X.d.R).1 (frameReg X.d.R).2 a := by
  rintro a ⟨q, hq, b, sz, hb, h1, h2⟩
  obtain ⟨hq0, hqh⟩ := hl q hq
  rw [hq0, regions_rs (k := k) hrs, hg.base] at hb
  simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have hT1 := H.on.rt.1.1
  rw [H.rsp] at hT1
  rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)] at h1 h2
  exact FrameAddress.frame_of H (by omega) (by simp only [frameRegBytes]; omega) (by omega)

/-- **A dirty frame byte of a cut over the frame and the segment is one the handler writes**,
its dirty ranges `DirtyIn` `fwRs`. -/
theorem dirty_fw (H : HFrame X.d) {B : Cut2} {g : Nat → BitVec 64} {d : MachineData}
    (hreg : (B.envAt k g d).regions = [(X.d.R - 8#64, 2808), (X.d.sa, 272)])
    {fwRs : List (Nat × Nat)} (hD : DirtyIn B.dirty fwRs = true) {p : BitVec 64}
    (h : InLim (B.envAt k g d) B.dirty p)
    (hp : InRange (frameReg X.d.R).1 (frameReg X.d.R).2 p) : PutEach.frameW X.d fwRs p := by
  obtain ⟨⟨r, lo, hi⟩, hq, b, sz, hb, h1, h2⟩ := h
  have hq' := List.all_eq_true.1 hD _ hq
  rw [hreg] at hb
  have hnwF : NoWrap (X.d.R - 8#64) 2808 := H.frame.noWrap
  have hnwS : NoWrap X.d.sa 272 := H.on.held.disj.1 _ List.mem_cons_self
  have hpF : (X.d.R - 8#64).toNat ≤ p.toNat ∧ p.toNat < (X.d.R - 8#64).toNat + 2808 :=
    (ProverX64V3Clmul.Runtime.inRange_iff hnwF).1 hp
  dsimp only at h1 h2 hq'
  rcases r with _ | _ | r
  · simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp only [show ((0 : Nat) == 1) = false from rfl, Bool.false_and, Bool.false_or,
      beq_self_eq_true, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq, List.contains_iff_mem] at hq'
    rcases hq' with ⟨rfl, rfl⟩ | ⟨⟨⟨hlo, hle⟩, hhi⟩, hmem⟩
    · refine .inl ?_
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by unfold NoWrap at hnwF; omega)]
      omega
    · refine .inr ⟨_, hmem, ?_⟩
      have e := ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (a := X.d.R - 8#64) (i := lo)
        (by unfold NoWrap at hnwF; omega)
      rw [FrameAddress.sub8_add _ _ hlo] at e
      dsimp only
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; unfold NoWrap at hnwF; omega), e]
      omega
  · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hhi : hi ≤ 272 := by simpa using hq'
    have hpS : InRange X.d.sa 272 p := by
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnwS]; omega
    exact absurd hpS (ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnwF hnwS
      (H.frame.seg _ List.mem_cons_self) hp)
  · simp at hb

/-- **`ExecError::new` from a cut of the piece**, the machine stepped to `s1` there: from `A`
(the frame, the segment, then `restA`, each data memory at the entry; RSP `R`; none born) the
call leaf `S` (RSP `R - 8`; RDI the error at `192(%rsp)`, RCX the fault at `528(%rsp)` whose tag
`tag` the leaf stores, RSI the program, ghost `56`), its writes `lim` in the frame, to the cut
after it `B` (over the frame and the segment) with `PErr` over the bases, or a stop entry. -/
theorem err_leaf (hE : ExecErrorNewSpec X.d.rt X.d.S) (H : PieceCore X.d) (hfr : FrIn X fr)
    {A B : Cut2} {restA : List (Nat × Nat)} (hArs : A.rs = rs ++ restA) (hAb : A.born = [])
    (hArsp : A.S.reg .rsp = some (.ptr 0 8))
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A P g st)
    (hmapA : ∀ (r : Nat) (b : BitVec 64) (n : Nat),
      (A.envAt k g st.data).regions[r]? = some (b, n) →
        ∀ i < n, (X.d.m0.dmem.get? (b + BitVec.ofNat 64 i)).isSome)
    {s1 : SegMem GPow} {Q' : SegHdrs → Prop} (hPF : PF X fr s1 Q' g st.data)
    (hso : s1.seg.own = X.d.s.seg.own)
    {ret tag : Nat} {S : SState} {st1 : MachineState}
    (hm : Match (A.envAt k g st.data) S st1.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st1 (.call execErrorNewLabel ret)) (hBi : B.i = ret)
    {lim : List (Nat × Nat × Nat)}
    (hok : callOk2 [] [] errRes A B 2 S lim errClim [] = true) (hlim : writesWithin S lim = true)
    (hl : ∀ q ∈ lim, q.1 = 0 ∧ q.2.2 ≤ 2808)
    (hcov : (A.dirty ++ lim ++ errClim).all (covered [] (exOf [] errRes) A B) = true)
    (hrsp : S.reg .rsp = some (.ptr 0 0)) (hrdi : S.reg .rdi = some (.ptr 0 200))
    (hrcx : S.reg .rcx = some (.ptr 0 536)) (hrsi : S.reg .rsi = some (.var 56))
    (h56 : g 56 = BitVec.ofNat 64 X.d.prog)
    (htag : ∀ i < 4, findWrite 0 (536 + i) S.mem = some (.lit tag, i)) (htagLt : tag < 2 ^ 32)
    (htag5 : tag ≠ 5) (hBrs : B.rs = rs) (hBal : B.aliases = []) (hBbd : B.bounds = []) :
    Eventually (step1 Host.exe) (fun st2 ↦
      At2 k X.d.m0 8 (Out X.d) NoH B (PErr X.d s1 tag (Base X))
        (gC [] [] errRes (A.envAt k g st.data) st2.data) st2 ∨ AtStop st2) st1 := by
  obtain ⟨hg, hdf, σ1, h1, tb1, hs, -⟩ := hPF
  have hreg := regions_rs (k := k) (B := A) hArs (g := g) (d := st.data)
  refine err_call (tag := tag) (Q := Base X) hE H hA hAb (by rw [hreg, hg.base]; rfl) hmapA
    (hs.mono fun p hp ↦ wp_W H.toHFrame hfr hp) hso (PutKit.cut_rsp hArs hArsp hA hg) hdf hm hpc
    hBi hok hlim (lim_frame H.toHFrame hArs hg hl) hcov hrsp hrdi hrcx
    ((hm.regs .rsi _ hrsi).trans h56) htag ?_ htagLt htag5 (by rw [hBrs]; decide) hBal
    (fun _ q hq ↦ by rw [hBbd] at hq; cases hq)
    (fun _ ↦ ⟨(CellAddress.gC_err (by decide) (by decide)).trans hg.base,
      (CellAddress.gC_err (by decide) (by decide)).trans hg.sa⟩)
  show (BitVec.ofNat 64 tag).toNat % 2 ^ 32 = tag
  rw [BitVec.toNat_ofNat]
  omega

/-- **From the cut after `ExecError::new` to an error exit `E`** (over the frame and the segment,
RSP `R`, R15 the entry's, its dirty ranges in `fwRs`): a leaf that writes nothing; there the
handler ends with the error stored, the machine at `s1`. -/
theorem err_exit (H : HFrame X.d) {fwRs : List (Nat × Nat)} {s1 : SegMem GPow} {tag : Nat}
    {A E : Cut2} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A (PErr X.d s1 tag (Base X)) g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + E.i))
    (hok : edgeOk2 [] A E 2 S [] = true) (hcov : A.dirty.all (covered [] [] A E) = true)
    (hErs : E.rs = rs) (hEal : E.aliases = []) (hEbd : E.bounds = [])
    (hErsp : E.S.reg .rsp = some (.ptr 0 8)) (hE15 : E.S.reg .r15 = some (.var 15))
    (hD : DirtyIn E.dirty fwRs = true) :
    At2 k X.d.m0 8 (Out X.d) NoH E (fun g _ ↦ Base X g) (gOf [] (A.envAt k g st.data)) st' ∧
      ErrOut X.d (PutEach.frameW X.d fwRs) PutEach.kept s1 (ErrStored X.d tag) st'.data := by
  have e : ∀ j, gOf [] (A.envAt k g st.data) j = g j := fun j ↦ by
    simp only [gOf, sv, List.lookup, Option.getD_none]; rfl
  have hQ : Base X (gOf [] (A.envAt k g st.data)) :=
    ⟨(e 17).trans hA.p.1.1, (e 20).trans hA.p.1.2⟩
  have hreg : (E.envAt k (gOf [] (A.envAt k g st.data)) st'.data).regions =
      [(X.d.R - 8#64, 2808), (X.d.sa, 272)] := by
    rw [regions_rs (k := k) (B := E) (rest := []) (by rw [hErs, List.append_nil]), hQ.1, hQ.2]
    rfl
  exact err_out (E := E) (p := 2) (kept := PutEach.kept) H hA hm hpc hok hcov
    (by rw [hErs]; decide) hEal (fun q hq ↦ by rw [hEbd] at hq; cases hq) hQ
    (by rw [hreg]; rfl) hErsp
    (fun r hr ↦ by simp only [PutEach.kept, List.mem_singleton] at hr; subst hr; exact hE15)
    (fun _ hd hp ↦ dirty_fw H hreg hD hd hp)

end

end ProverX64V3Clmul.Execute.SegWalk.ObsKit
