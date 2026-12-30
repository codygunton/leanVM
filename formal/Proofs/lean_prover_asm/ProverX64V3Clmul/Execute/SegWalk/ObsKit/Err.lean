module

public import ProverX64V3Clmul.Execute.SegWalk.ObsKit.Bits

/-!
# A bit or limb hint's error paths (x86-64), over a `PutKit` piece: the literal tag

A bit or limb handler faults on its way to the loop (the value's cell past `MAX_CELLS`, a word
not in `K`, no logarithm, the bits' base): `ExecError::new` from a cut of the piece (`PutKit`'s
convention, region 0 the frame from `R - 8`, region 1 the segment), the machine stepped to `s1`,
then a leaf to one of the error exits (`PutEach.errExits`). `Bits.lean` states both steps for any
tag and aligned frame words (`err_leafG`, `err_exitG`); here their common case:

- `err_leaf`: the call of `ExecError::new` from a cut with no frame bounds, the fault's tag a
  literal, every region of the cut mapped at the entry;
- `err_exit`: from there to an exit cut with no frame bounds, its dirty ranges in the handler's
  writes `fwRs` (`DirtyIn`, checked by `decide`);
- `dirty_fw`: a dirty byte of a cut over the frame and the segment `DirtyIn` `fwRs` is one the
  handler writes.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.ObsKit

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF WP FrIn rs)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)

@[expose] public section

/-- **A cut's dirty ranges are the handler's writes `fwRs`** (offsets from `R`): the segment's,
the return slot, or frame ranges `(lo, hi)` of region 0 inside a range of `fwRs` (shifted by the
region's `8`) that lies in the frame. -/
def DirtyIn (D : List (Nat × Nat × Nat)) (fwRs : List (Nat × Nat)) : Bool :=
  D.all fun q ↦ (q.1 == 1 && decide (q.2.2 ≤ 272)) || (q.1 == 0 && ((q.2.1 == 0 && q.2.2 == 8) ||
    (decide (8 ≤ q.2.1) && decide (q.2.1 ≤ q.2.2) && decide (q.2.2 ≤ 2808) &&
      fwRs.any fun r ↦ decide (r.1 + 8 ≤ q.2.1 ∧ q.2.2 ≤ r.1 + r.2 + 8 ∧ r.1 + r.2 + 8 ≤ 2808))))

end

public section

variable [Host]

/-- **A dirty frame byte of a cut over the frame and the segment is one the handler writes**,
its dirty ranges `DirtyIn` `fwRs`. -/
theorem dirty_fw {c : HCtx} (H : HFrame c) {fwRs : List (Nat × Nat)} {D : List (Nat × Nat × Nat)}
    (hD : DirtyIn D fwRs = true) {env : Env}
    (h0 : env.regions[0]? = some (c.R - 8#64, 2808)) (h1 : env.regions[1]? = some (c.sa, 272))
    {p : BitVec 64} (h : InLim env D p) (hp : InRange (frameReg c.R).1 (frameReg c.R).2 p) :
    PutEach.frameW c fwRs p := by
  obtain ⟨⟨r, lo, hi⟩, hq, b, sz, hb, h1', h2⟩ := h
  have hq' := List.all_eq_true.1 hD _ hq
  have hnwF : NoWrap (c.R - 8#64) 2808 := H.frame.noWrap
  have hnwS : NoWrap c.sa 272 := H.on.held.disj.1 _ List.mem_cons_self
  have hpF : (c.R - 8#64).toNat ≤ p.toNat ∧ p.toNat < (c.R - 8#64).toNat + 2808 :=
    (ProverX64V3Clmul.Runtime.inRange_iff hnwF).1 hp
  dsimp only at h1' h2 hq'
  rcases r with _ | _ | r
  · rw [h0] at hb
    obtain ⟨rfl, rfl⟩ := Option.some.inj hb |> Prod.mk.inj
    simp only [show ((0 : Nat) == 1) = false from rfl, Bool.false_and, Bool.false_or,
      beq_self_eq_true, Bool.true_and, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
      decide_eq_true_eq, List.any_eq_true] at hq'
    rcases hq' with ⟨rfl, rfl⟩ | ⟨⟨⟨hlo, hle⟩, hhi⟩, r, hmem, hr1, hr2, hr3⟩
    · refine .inl ?_
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by unfold NoWrap at hnwF; omega)]
      omega
    · refine .inr ⟨r, hmem, ?_⟩
      have e := ProverX64V3Clmul.KeccakGkr.toNat_add_of_lt (a := c.R - 8#64) (i := r.1 + 8)
        (by unfold NoWrap at hnwF; omega)
      rw [FrameAddress.sub8_add _ _ (by omega), Nat.add_sub_cancel] at e
      rw [ProverX64V3Clmul.Runtime.inRange_iff (by rw [e]; unfold NoWrap at hnwF; omega), e]
      omega
  · rw [h1] at hb
    obtain ⟨rfl, rfl⟩ := Option.some.inj hb |> Prod.mk.inj
    have hhi : hi ≤ 272 := by simpa using hq'
    have hpS : InRange c.sa 272 p := by
      rw [ProverX64V3Clmul.Runtime.inRange_iff hnwS]; omega
    exact absurd hpS (ProverX64V3Clmul.KeccakGkr.not_inRange_of_apart' hnwF hnwS
      (H.frame.seg _ List.mem_cons_self) hp)
  · simp at hq'

variable {k : Nat} {X : PCtx} {fr : List (Nat × Nat)}

/-- **`ExecError::new` from a cut of the piece** (`err_leafG`), the fault's tag the literal
`tag`, the cut after it `B` with no frame bounds, every region of `A` mapped at the entry. -/
theorem err_leaf {E : RunCfg} (hR : E.Ok) (hF : E.Full) (hI : HIn E X.d) (hE : ExecErrorNewE E X.d.rt X.d.S) (H : PieceCore X.d) (hfr : FrIn X fr)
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
    Eventually E.tr (fun st2 ↦
      At2 k X.d.m0 8 (Out X.d) NoH B (PErr X.d s1 tag (QE X.d))
        (gC [] [] errRes (A.envAt k g st.data) st2.data) st2 ∨ E.Stp st2) st1 := by
  subst hBi
  refine err_leafG (os := []) hR hF hI hE H hfr hArs hAb hArsp hA hPF hso (fun r b n hb _ ↦ hmapA r b n hb)
    h56 hm hpc hok hlim hl hcov hrsp hrdi hrcx hrsi htag ?_ htagLt htag5 hBrs hBal
    (by rw [hBbd]; rfl) (fun _ h ↦ by cases h)
  show (BitVec.ofNat 64 tag).toNat % 2 ^ 32 = tag
  rw [BitVec.toNat_ofNat]
  omega

/-- **From the cut after `ExecError::new` to an error exit `E`** (`err_exitG`), `E` with no frame
bounds, its dirty ranges `DirtyIn` the handler's writes `fwRs`. -/
theorem err_exit (H : HFrame X.d) {fwRs : List (Nat × Nat)} {s1 : SegMem GPow} {tag : Nat}
    {A E : Cut2} {g : Nat → BitVec 64} {st st' : MachineState}
    (hA : At2 k X.d.m0 8 (Out X.d) NoH A (PErr X.d s1 tag (QE X.d)) g st) {S : SState}
    (hm : Match (A.envAt k g st.data) S st'.data) (hpc : st'.pc = Host.addrOf (k + E.i))
    (hok : edgeOk2 [] A E 2 S [] = true) (hcov : A.dirty.all (covered [] [] A E) = true)
    (hErs : E.rs = rs) (hEal : E.aliases = []) (hEbd : E.bounds = [])
    (hErsp : E.S.reg .rsp = some (.ptr 0 8)) (hE15 : E.S.reg .r15 = some (.var 15))
    (hD : DirtyIn E.dirty fwRs = true) :
    At2 k X.d.m0 8 (Out X.d) NoH E (fun g _ ↦ QE X.d g) (gOf [] (A.envAt k g st.data)) st' ∧
      ErrOut X.d (PutEach.frameW X.d fwRs) PutEach.kept s1 (ErrStored X.d tag) st'.data :=
  err_exitG (os := []) H hA hm hpc hok hcov hErs hEal (by rw [hEbd]; rfl) (fun _ h ↦ by cases h)
    hErsp hE15 fun _ h0 h1 _ hd hp ↦ dirty_fw H hD h0 h1 hd hp

end

end ProverX64V3Clmul.Execute.SegWalk.ObsKit
