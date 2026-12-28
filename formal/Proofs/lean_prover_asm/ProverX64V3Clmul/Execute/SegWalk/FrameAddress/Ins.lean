module

public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Call
public import ProverX64V3Clmul.Execute.SegWalk.FrameAddress.Exit
public import ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert.Confined
public import ProverX64V3Clmul.Pool.Basic

/-!
# `walk::<Segment>`'s `FrameAddress` handler (x86-64): the cache insert

`ins_at`: from the product (the cut `cov`, the table covering `k`), the call of the cache's
`insert` (`cacheInsert_seg`) with the key `g^k` (the product of the stride and the first power,
`pow_of_words`) and the exponent `k`, then the walk to the next hint (`ins_next`): the machine
stepped to `gNote k`, or a stop entry in the insert.

The call's effect at the cut after it (`afterIns`): what the insert changes outside the segment is
the callees' outer memory (`Out`) or unmapped at the entry (`chg`), so in none of `cov`'s other
regions; the step from the entry is the call's return slot (`SegStep.of_writes`) then the
insert's `SegCallPost` (`SegStep.of_post`), the stack of the second inside the first's (`hfr`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.FrameAddress

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.KeccakGkr (not_inRange_of_apart' isNone_of_kept
  not_isNone_of_isSome)
open ProverAsm.Model.Execute (maxCells)

public section

variable [Host] {k : Nat} {c : HCtx} {o : Nat}

/-- **A load of a word the entry holds**, the cut's memory the entry's. -/
theorem load_entry {E : Env} {r : Nat} {b : BitVec 64} {v : Nat}
    (hsame : ∀ p, E.mem0.get? p = c.m0.dmem.get? p) (hb : E.base r = b)
    (hw : WordAt c.m0.dmem b 8 v) : (Sym.load r 0 8).eval E = BitVec.ofNat 64 v := by
  show E.load r 0 8 = _
  rw [ProverX64V3Clmul.Pool.load_eq_wordOf, hb, show BitVec.ofNat 64 0 = 0#64 from rfl,
    BitVec.add_zero, ← hw.2]
  congr 1
  unfold wordOf
  simp only [hsame]

/-- **The insert's key and exponent are `g^k` and `k`**: the cache after the insert is
`gNote k`'s. -/
theorem ins_model (H : HandlerPre c) (hh : HintAt c.m0.dmem c.q o) (hk : c.fp + o < 268435456)
    (hj : (c.fp + o) / 64 < c.s.mem.g.strides.size) {E : Env} {d : MachineData}
    (hsame : ∀ p, E.mem0.get? p = c.m0.dmem.get? p) (hg : Gh c o E.vars)
    (h5 : E.base 5 = strideA c o) (h6 : E.base 6 = firstA c o)
    (hrsi : reg d .rsi =
      (ProverX64V3Clmul.Field.Inv.mulT (.load 5 0 8) (.load 6 0 8)).eval E)
    (hrdx : reg d .rdx = kSym.eval E) :
    cacheNote c.s (cacheArgs d).1 (cacheArgs d).2 = c.s.gNote (c.fp + o) := by
  obtain ⟨hfp, ho, -⟩ := nums H hh
  have hwS := (CovKit.stride_facts H.toHFrame hj).1
  have hwF := (CovKit.first_facts H.toHFrame (c.fp + o)).1
  have hkey : ProverAsm.FieldE.kOf (reg d .rsi) = c.s.mem.g.pow (c.fp + o) := by
    rw [hrsi, ProverX64V3Clmul.Field.Inv.eval_mulT, load_entry hsame h5 hwS,
      load_entry hsame h6 hwF]
    refine pow_of_words ?_ ?_
    · rw [getElem!_pos c.s.mem.g.strides _ hj, toNat_ofNat_lt (UInt64.toNat_lt_size _)]
    · rw [toNat_ofNat_lt (UInt64.toNat_lt_size _)]
  have hx : c.fp + o < 2 ^ 32 := Nat.lt_trans hk (by decide)
  have he : (cacheArgs d).2.toNat = c.fp + o := by
    show ((reg d .rdx).setWidth 32).toNat = _
    rw [hrdx, kSym_eval hg.fp hg.o hfp ho, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (Nat.lt_trans hx (by decide)), Nat.mod_eq_of_lt hx]
  have hcov : c.s.mem.g.covers (c.fp + o) = true := (covers_iff _ _).2 hj
  rw [gNote_covered hcov, ← hkey, ← he]
  rfl

/-- **The cache insert, then the next hint**: from the product, `HandlerNext` with `gNote k`, or
a stop entry in the insert. -/
theorem ins_at (hp : Placed code k) {E : RunCfg} (hR : E.Ok) (hF : E.Full) (hI : HIn E c) (hq : Reads E (InRange c.q hintBytes))
    (hC : CacheInsertE E c.rt c.S) (hcs : CacheSound c.s) (H : HandlerPre c)
    (hh : HintAt c.m0.dmem c.q o) (hk : c.fp + o < 268435456)
    (hj : (c.fp + o) / 64 < c.s.mem.g.strides.size) {st : MachineState}
    (hA : At2 k c.m0 8 (Out c) NoH cov (P0 c o) (gC1 k c o) st) :
    Eventually E.tr (fun st' ↦
      (st'.pc = Host.addrOf (k + 250) ∧ HandlerNext c (fw c) kept (c.s.gNote (c.fp + o)) st'.data) ∨
        E.Stp st') st := by
  obtain ⟨hg, hsame, hdf⟩ := hA.p
  have hreg := cov_regions (k := k) (d := st.data) H hh hk
  have hwf := hA.wf
  have hT1 := H.on.rt.1.1
  have hT2 := H.on.rt.1.2.1
  rw [H.rsp] at hT1 hT2
  refine At2.walkE hR hp hA (cut_cov (k := k) hR hI hq H hh hk hj _) wCov ⟨rfl, trivial⟩ ⟨fun st1 hl ↦ ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hb0 : (cov.envAt k (gC1 k c o) st.data).base 0 = c.R - 8#64 :=
    Env.base_eq (by rw [hreg]; rfl)
  have hb1 : (cov.envAt k (gC1 k c o) st.data).base 1 = c.sa := Env.base_eq (by rw [hreg]; rfl)
  have hb5 : (cov.envAt k (gC1 k c o) st.data).base 5 = strideA c o :=
    Env.base_eq (by rw [hreg]; rfl)
  have hb6 : (cov.envAt k (gC1 k c o) st.data).base 6 = firstA c o :=
    Env.base_eq (by rw [hreg]; rfl)
  obtain ⟨-, hlim, -, hrsp, hrdi, hrdx, hrsi⟩ := ok_cov
  have hr1 : rspOf st1.data = c.R - 8#64 := by
    show st1.data.regs.get64 .rsp = _
    rw [hm.regs .rsp _ hrsp]
    show (cov.envAt k (gC1 k c o) st.data).base 0 + BitVec.ofInt 64 0 = _
    rw [hb0]
    exact BitVec.add_zero _
  have hk01 : Kept c.m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hwf)
  -- The walk wrote only the call's return slot, in the frame.
  have hw01 : SameOutside c.m0.dmem st1.data.dmem
      (InRange (frameReg c.R).1 (frameReg c.R).2) := fun p hp ↦
    (hm.sameOutside_within hwf hlim p fun ⟨q, hq, b, sz, hb, h1, h2⟩ ↦ hp (by
      simp only [limIns, List.mem_singleton] at hq
      subst hq
      rw [hreg] at hb
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      dsimp only at h1 h2
      exact frame_of H.toHFrame (by rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)] at h1; omega)
        (by rw [ProverX64V3Clmul.KeccakGkr.toNat_sub_of_le (S := 8) (by omega)] at h2; simp only [frameRegBytes]; omega)
        (by omega))).trans (hsame p)
  have hPc : SegCallPre c.rt c.S c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb st1.data :=
    SegOn.call H.on H.frame H.rsp H.align hr1 (hm.df.trans hdf) hk01 hw01
  have hrdi1 : reg st1.data .rdi = c.sa + 192#64 := by
    show st1.data.regs.get64 .rdi = _
    rw [hm.regs .rdi _ hrdi]
    show (cov.envAt k (gC1 k c o) st.data).base 1 + BitVec.ofInt 64 192 = _
    rw [hb1]
    rfl
  have hmodel := ins_model (E := cov.envAt k (gC1 k c o) st.data) (d := st1.data) H hh hk hj (fun p ↦ hsame p) hg hb5 hb6
    (hm.regs .rsi _ hrsi) (hm.regs .rdx _ hrdx)
  -- The return slot is a step of the machine to itself.
  have hs1 : SegStep c.rt (c.S + 8) c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb c.W c.σ c.h
      c.s c.tb c.m0 st1.data :=
    SegStep.of_writes (X := InRange (frameReg c.R).1 (frameReg c.R).2) H.on.rt.2.1
      H.on.rt.2.2.1 H.on.rt.2.2.2.2.1 H.on.held.live hk01 hw01 (fun p hp ↦ Or.inr (Or.inr hp))
      (fun p hp ho ↦ H.frame.notOwned p ⟨_, List.mem_singleton_self _, hp⟩ ho)
      (fun l hl i hi hp ↦ H.frame.got l hl i hi hp) hPc.held rfl
      fun p hp ↦ mapped_byte H.frame.mapped hp
  refine Eventually.bindR (At2.callSR hA (Stp := E.Stp) (B := afterIns) (σ := []) (res := [])
    (resM := []) (p := 5) (cp := []) (H' := NoH) (P' := PS c o (c.s.gNote (c.fp + o)))
    (Rc := RcIns (cov.envAt k (gC1 k c o) st.data) c) hm hpc
    (cacheInsert_segE hC c.σ c.sa c.h c.s c.pg c.pgt c.ga c.n c.gh c.tb)
    ⟨⟨hPc, hrdi1⟩, hI.cacheIn (H.on.held.disj.1 _ List.mem_cons_self) hr1 hrdi1 hPc.toSegOn rfl, hcs⟩ rfl
    ok_cov.1 ?_) ?_
  · intro st2 hpo
    have hg2 : Gh c o (gC [] [] [] (cov.envAt k (gC1 k c o) st.data) st2.data) := hg
    obtain ⟨σ'', h'', tb'', -, -, hs2, -⟩ := SegStep.of_post hpo
    obtain ⟨hdf2, -, σ', h', tb', hrt, -, -, -, hts, -, -, hth, -, -⟩ := hpo
    have hkr : Kept st1.data.dmem st2.data.dmem := hF.kept (hI.rt ▸ hPc.rt.2.1) (hI.rt ▸ hrt.2.1) hrt.2.2.1 (G := InRegions c.h.blocks)
      (fun _ ⟨b, hb, hin⟩ ↦ ⟨b, (H.on.held.live b hb).1, hin⟩) hrt.1.2
    -- What the insert changes: the segment, the callees' outer memory, unmapped bytes.
    have chg : ∀ a, st2.data.dmem.get? a ≠ st1.data.dmem.get? a →
        InLim (cov.envAt k (gC1 k c o) st.data) climIns a ∨ Out c a ∨ Unm c.m0 a := by
      intro a hne
      have hnwS : NoWrap c.sa 272 := H.on.held.disj.1 _ List.mem_cons_self
      have hc : c.σ.own a ∨ scratch st1.data c.S a ∨
          (SegW c.sa c.h c.s.seg c.pg c.n a ∨ False ∨ TableMem tb' a) ∨
          (st1.data.dmem.get? a).isNone := by
        by_contra hn
        exact hne (hrt.2.2.2.1 a hn)
      have hunm : (st1.data.dmem.get? a).isNone → Unm c.m0 a := fun h ↦ isNone_of_kept hk01 h
      rcases hc with h | h | ((h | h | h) | h | h | ⟨x, hx, hin⟩) | h
      · exact .inr (.inl (.inl h))
      · unfold scratch at h
        rw [hr1] at h
        exact .inr (.inl (.inr (.inl h)))
      · have hS : InRange c.sa 272 a := h
        rw [ProverX64V3Clmul.Runtime.inRange_iff hnwS] at hS
        exact .inl (inLim_of (by rw [hreg]; rfl) (by omega) (by omega))
      · exact .inr (.inl (.inr (.inr (.inl h))))
      · exact .inr (.inl (.inr (.inr (.inr (.inl h)))))
      · exact h.elim
      · exact .inr (.inl (.inr (.inr (.inr (.inr (.inl h))))))
      · cases htb : c.tb with
        | some y =>
          have ht : tb' = c.tb := hts (by rw [htb]; rfl)
          exact .inr (.inl (.inr (.inr (.inr (.inr (.inr ⟨x, by rw [← ht]; exact hx, hin⟩))))))
        | none =>
          obtain ⟨b, hb, hinb⟩ := hin
          have hbn : b ∈ tableNew c.tb tb' := by rw [htb, hx]; exact hb
          rcases (handed_byte (hth b hbn) hinb).1 with h | h | h
          · exact .inr (.inl (.inl h))
          · exact .inr (.inr (hunm h))
          · exact .inr (.inl (.inr (.inr (.inl h))))
      · exact .inr (.inr (hunm h))
    refine ⟨⟨rc_frame hA rfl (fun r b n hb i hi ↦ by
      rw [← hsame]; exact hA.wf.mapped r b n hb i hi) chg, fun a h ↦ h.out, fun r b n hb i hi ↦ RcIns.apart hb hi, hkr,
      fun r hr ↦ hrt.1.1 r hr⟩, (fun _ h ↦ by cases h), fresh2_none (by decide),
      (fun q hq ↦ by cases hq), fun q hq ↦ ?_, fun a ha ↦ ?_, hg2, hdf2, σ'', h'', tb'', ?_⟩
    · rw [show afterIns.bounds = [alignFact 4 16] from rfl, List.mem_singleton] at hq
      subst hq
      exact lk_bound H (Env.base_eq (by rw [regions_rs (k := k) rfl, hg2.lk]; rfl))
    · exact .inl (covered_all (gC_gok [] [] [] _ _) ok_cov.2.2.1 (ha.elim id False.elim))
    · rw [← hmodel]
      exact (SegStep.trans H.on.rt.2.2.1 H.on.held.live hs1 hs2 rfl fun p h1 h2 ↦ out_window H.toHFrame hr1 h1 h2).mono fun p hp ↦
        hp.elim id fun h ↦ h.elim (scratch_W H.toHFrame hr1) False.elim
  · intro st2 h2
    rcases h2 with h2 | h2
    · exact (ins_next hp hR hI hq H h2).monoR fun _ h ↦ .inl h
    · exact .done _ (.inr h2)

end

end ProverX64V3Clmul.Execute.SegWalk.FrameAddress
