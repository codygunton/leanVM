module

import ProverAsm.Runtime.X64.CallRuleTac
public import ProverX64V3Clmul.Shim.Start.Callees.HintsRehash.Facts
public import ProverAsm.Heavy
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.Start.Callees.HintsRehash.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Isa.IsaRHintClosure0
import Elf.X64.Sym.Cfg.RtPost
import Elf.X64.Sym.ReplaceLow

/-!
# `reserve_rehash` (the hint map's copy) meets `StartK.HintsRehashSpec`

On the call `start` makes (the empty table, `add ≥ 1`, `Fallible`), `reserve_rehash` sizes a new
table (`Arith.lean`: `buckets`, a power of two holding `add`), takes its block from `malloc`, fills
its control bytes with `EMPTY` (`memset`) and writes the header: the table at RDI is a fresh one of
`EMPTY` bytes in the new block, holding the empty map (`rep_fresh`), the old map (the empty table
holds none). A capacity overflow returns `Err(CapacityOverflow)` (RAX `0`), a failed `malloc`
`Err(AllocError)` (RAX `16`), the runtime giving nothing; their `Infallible` panics (`panic_fmt`,
`handle_alloc_error`) are dead under R8 `0`. The proof holds for every hasher: no bucket is hashed.

The cuts and walks are `Cuts.lean`'s; their facts `HintsRehash/Facts.lean`'s.
-/

namespace ProverX64V3Clmul.Shim.Start.HintsRehash

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Shim.Callees (FPre Out Ent RtAt OldOk oldOk_nil frameRs objAddrs NoH
  wordAt_leaf handed_kept inRange_exists' apart_of_disj)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub add_ofNat_sub inRange_nat toNat_off unm_of_kept
  wfro_of cZero cZero_spec rtpost_mono)
open ProverAsm.Commit.X64 (shl5_toNat add_toNat sub_toNat ult_toNat eq_toNat)
open ProverX64V3Clmul.Shim.Start (Hasher VecWords hintE)
open ProverX64V3Clmul.Isa.IsaRHintClosure0 (code)

set_option Elab.async false

@[expose] public section

/-! ## The walks -/

sym_walk wEntry := run code (jumpTable code) [42, 79, 91] entry.i entry.S
sym_walk wOv := run code (jumpTable code) [] ov.i ov.S
sym_walk wB := run code (jumpTable code) [91] b10.i b10.S
sym_walk wP := run code (jumpTable code) [490] pm.i pm.S
sym_walk wA := run code (jumpTable code) [] ae.i ae.S
sym_walk wZ := run code (jumpTable code) [] pz.i pz.S

end

public section
variable [Host] {k : Nat} {rt : Runtime} {S Sc : Nat} {σ0 : RtState} {m0 : MachineData}
  {H : Hasher} {k0 k1 ctrl : BitVec 64} {t : RawTable UInt32 VecWords}
  {mp : UInt32 → Option VecWords}

/-- **The entry's walk**: a capacity overflow goes to `ov`; the bucket count to `b10`. The in-place
rehash needs `add = 0`. -/
theorem entry_step (h : Pre H rt S σ0 k0 k1 ctrl t mp m0) (hS : 112 ≤ S) (hp : Placed code k) :
    Eventually (step1 Host.exe) (fun st ↦
      (∃ g, At2 k m0 112 (Out σ0 S 112 m0 []) NoH ov (Povf rt σ0 m0) g st (rtRel σ0.own)) ∨
      ∃ g, At2 k m0 112 (Out σ0 S 112 m0 []) NoH b10 (Pb rt σ0 m0) g st (rtRel σ0.own)) ⟨m0, Host.addrOf k⟩ := by
  have hA := entry_at (k := k) h hS
  have he : (entry.envAt k (g0 m0) m0).regions = rsAll m0 := entry_regions m0
  have hP0 : Pov rt σ0 m0 (g0 m0) m0 := ⟨h.1.df, h.2.1.2.1, h.2.1.2.2.2.2.1, fun _ _ hu ↦ hu⟩
  have hadd : 1 ≤ (reg m0 .rsi).toNat := h.2.2.2.2.2.2.2.2.2.2.1
  have hx4 : (entry.envAt k (g0 m0) m0).vars 4 = reg m0 .rsi := hA.fixed.regs .rsi
  have hxS : xS.eval (entry.envAt k (g0 m0) m0) = reg m0 .rsi := by
    rw [xS_eval _ (by rw [hx4]; exact hadd), hx4]
  have to_ov : ∀ {S' : SState} {st' : MachineState}, Match (entry.envAt k (g0 m0) m0) S' st'.data →
      st'.pc = Host.addrOf (k + ov.i) → edgeOk2 [] entry ov 4 S' [(0, 0, 112)] = true →
      2 ^ 32 ≤ (reg m0 .rsi).toNat →
      writesWithin S' [(0, 0, 112)] = true →
      ∃ g, At2 k m0 112 (Out σ0 S 112 m0 []) NoH ov (Povf rt σ0 m0) g st' (rtRel σ0.own) := fun hm hpc hok h32 hwl ↦
    ⟨_, hA.next hm hpc (σ := []) (p := 4) (lim := [(0, 0, 112)]) hok (fresh2_none (by decide))
      (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
      (fun a ha ↦ .inl (covered_all (ex := []) (l := entry.dirty ++ [(0, 0, 112)]) (fun _ _ ↦ rfl)
        (by decide +kernel) (ha.elim id False.elim)))
      ⟨pov_walk h hS he (by decide) hP0 (hm.df.trans hA.p) (hm.sameOutside_within hA.wf hwl), h32⟩⟩
  have to_b10 : ∀ {S' : SState} {st' : MachineState} {X : Sym},
      Match (entry.envAt k (g0 m0) m0) S' st'.data → st'.pc = Host.addrOf (k + b10.i) →
      edgeOk2 [(20, X)] entry b10 4 S' [(0, 0, 112)] = true →
      writesWithin S' [(0, 0, 112)] = true →
      (entry.dirty ++ [(0, 0, 112)]).all (covered [(20, X)] [] entry b10) = true →
      BOk (reg m0 .rsi).toNat (X.eval (entry.envAt k (g0 m0) m0)) →
      ∃ g, At2 k m0 112 (Out σ0 S 112 m0 []) NoH b10 (Pb rt σ0 m0) g st' (rtRel σ0.own) := fun hm hpc hok hwl hcv hb ↦
    ⟨_, hA.next hm hpc (σ := [(20, _)]) (p := 4) (lim := [(0, 0, 112)]) hok (fresh2_none (by decide))
      (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
      (fun a ha ↦ .inl (covered_all (ex := []) (l := entry.dirty ++ [(0, 0, 112)]) (fun _ _ ↦ rfl)
        hcv (ha.elim id False.elim)))
      ⟨pov_walk h hS he (by decide) hP0 (hm.df.trans hA.p) (hm.sameOutside_within hA.wf hwl), hb⟩⟩
  refine At2.walk hp hA (cuts := [42, 79, 91]) (jt := jumpTable code) wEntry
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inl (to_ov hm hpc (by decide +kernel) (by
        have h := hc.1
        simp [SBool.eval, Sym.eval, CmpOp.apply] at h
        exact absurd rfl h) (by decide +kernel))),
      fun st' ⟨_, hc, _⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inl (to_ov hm hpc (by decide +kernel) (by
        have hc61 : ((SBool.cmp .ult .W64 xS (.lit 2305843009213693951)).not.and (SBool.cmp .eq .W64 xS (.lit 2305843009213693951)).not).eval
            (entry.envAt k (g0 m0) m0) = true := hc.1
        have h := gt_true (by decide) hc61
        rw [hxS] at h
        omega) (by decide +kernel))),
      fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inl (to_ov hm hpc (by decide +kernel) (by
        have hc59 : ((SBool.cmp .ult .W64 (rS xS) (.lit 576460752303423486)).not.and (SBool.cmp .eq .W64 (rS xS) (.lit 576460752303423486)).not).eval
            (entry.envAt k (g0 m0) m0) = true := hc.1
        have hc61 : ((SBool.cmp .ult .W64 xS (.lit 2305843009213693951)).not.and (SBool.cmp .eq .W64 xS (.lit 2305843009213693951)).not).eval
            (entry.envAt k (g0 m0) m0) = false := hc.2.1
        have hc15 : (SBool.cmp .ult .W64 xS (.lit 15)).not.eval (entry.envAt k (g0 m0) m0) = true := hc.2.2.1
        have h59 := gt_true (by decide) hc59
        have h61 := gt_false (by decide) hc61
        have h15 := nult_true (by decide) hc15
        rw [rS_eval, hxS] at h59
        rw [hxS] at h61 h15
        obtain ⟨L, e, -, -, h16⟩ := rB_core h15 h61
        rw [e] at h59
        omega) (by decide +kernel))),
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- the in-place rehash: `add = 0`
    exfalso
    have hc1 : ((SBool.cmp .ult .W64 (.var 4) (.lit 0)).or (SBool.cmp .eq .W64 (.var 4) (.lit 0))).eval
        (entry.envAt k (g0 m0) m0) = true := hc.1
    have := le0_true hc1
    simp only [Sym.eval] at this
    rw [hx4] at this
    omega
  · -- `add ≥ 15`
    have hc59 : ((SBool.cmp .ult .W64 (rS xS) (.lit 576460752303423486)).not.and
        (SBool.cmp .eq .W64 (rS xS) (.lit 576460752303423486)).not).eval
        (entry.envAt k (g0 m0) m0) = false := hc.1
    have hc61 : ((SBool.cmp .ult .W64 xS (.lit 2305843009213693951)).not.and
        (SBool.cmp .eq .W64 xS (.lit 2305843009213693951)).not).eval
        (entry.envAt k (g0 m0) m0) = false := hc.2.1
    have hc15 : (SBool.cmp .ult .W64 xS (.lit 15)).not.eval (entry.envAt k (g0 m0) m0) = true :=
      hc.2.2.1
    have hr := gt_false (by decide) hc59
    have h61 := gt_false (by decide) hc61
    have h15 := nult_true (by decide) hc15
    rw [rS_eval, hxS] at hr
    rw [hxS] at h61 h15
    refine .done _ (.inr (to_b10 (X := bigS xS) hm hpc (by decide +kernel) (by decide +kernel)
      (by decide +kernel) ?_))
    rw [bigS_eval, hxS]
    exact bOk_big h15 h61 hr
  · -- `add < 15`
    have hc15 : (SBool.cmp .ult .W64 xS (.lit 15)).not.eval (entry.envAt k (g0 m0) m0) = false :=
      hc.1
    have h15 := nult_false (by decide) hc15
    rw [hxS] at h15
    refine .done _ (.inr (to_b10 (X := smallS xS) hm hpc (by decide +kernel) (by decide +kernel)
      (by decide +kernel) ?_))
    rw [smallS_eval, hxS]
    exact bOk_small hadd h15

/-- **The capacity overflow**: `Err(CapacityOverflow)`, RAX `0`; `panic_fmt` needs R8 `≠ 0`. -/
theorem ov_step (h : Pre H rt S σ0 k0 k1 ctrl t mp m0) (hS : 112 ≤ S) (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 112 (Out σ0 S 112 m0 []) NoH ov (Povf rt σ0 m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (Done H rt S σ0 k0 k1 ctrl t mp m0) st := by
  have he : (ov.envAt k g st.data).regions = rsAll m0 := mid_regions hA
  have hg8 : g 8 = 0#64 := (hA.fixed.regs .r8).trans h.2.2.2.2.2.2.2.2.2.2.2.2.2
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wOv ⟨rfl, trivial, trivial⟩
    ⟨fun st' ⟨_, hc, _⟩ ↦ ?_, fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  · exfalso
    have hc1 : (SBool.cmp .eq .W8 (.bin .and .W8 (.var 8) (.var 8)) (.lit 0)).not.eval
        (ov.envAt k g st.data) = true := hc.1
    revert hc1
    simp only [SBool.eval, Sym.eval]
    rw [show (ov.envAt k g st.data).vars 8 = 0#64 from hg8]
    decide
  · have hrt0 : RtAt rt σ0 m0 [] σ0 st.data :=
      ⟨hA.p.1.2.1, h.2.1.2.2.1.kept_rt hA.kept, .refl hA.p.1.2.2.1,
        fun a ha ↦ .inl ha⟩
    obtain ⟨h1, h2, hdf', -, hpost, hsoE, -⟩ := exit_gen h hS hA he hm hpc (lim := [])
      (by decide +kernel) (by decide) (G := fun _ ↦ False)
      (fun a ha ↦ scr_of h hS he (by decide) ha) hA.p.1.1 hrt0
    refine .done _ ⟨h1, h2, .inr ⟨?_, hdf', σ0, hpost, fun a ha ↦ .inl ha, rfl, fun hlt ↦ absurd hA.p.2 (by omega)⟩,
      holeKept_frame hA.p.1.2.2.2 hsoE fun _ he' ↦ .inl he'.1⟩
    rw [show reg st'.data .rax = _ from hm.regs .rax (.lit 0) rfl]
    simp only [Sym.eval]
    decide

omit [Host] in
/-- The low byte of a value with the byte `0` merged in. -/
theorem merge0 (x : BitVec 64) : low .W8 (BinOp.apply .merge .W8 x (BitVec.ofNat 64 0)) = 0#8 :=
  setWidth_replaceLow x 0#8

/-- **The block's size does not overflow** for at most `2 ^ 36` buckets. -/
theorem nb_small {env : Env} (hb : (env.vars 20).toNat ≤ 2 ^ 36)
    (hc : (SBool.cmp .eq .W8 (.bin .or .W8
      (.bin .merge .W8 (.lit 9223372036854775792) (.ite ((SBool.cmp .ult .W64 nb (.lit 9223372036854775792)).not.and
        (SBool.cmp .eq .W64 nb (.lit 9223372036854775792)).not) (.lit 1) (.lit 0)))
      (.bin .merge .W8 (.reg .rax) (.ite (SBool.cmp .addC .W64 (.bin .shl .W64 (.var 20) (.lit 5))
        (.bin .add .W64 (.var 20) (.lit 16))) (.lit 1) (.lit 0)))) (.lit 0)).eval env = false) : False := by
  have hN : (nb.eval env).toNat = nbN (env.vars 20) := nb_b (b := env.vars 20) (by omega)
  have h1 : ((SBool.cmp .ult .W64 nb (.lit 9223372036854775792)).not.and
      (SBool.cmp .eq .W64 nb (.lit 9223372036854775792)).not).eval env = false := by
    simp only [SBool.eval, Sym.eval, ult_toNat, eq_toNat, BitVec.toNat_ofNat]
    rw [hN]
    unfold nbN
    rw [decide_eq_true (by omega)]
    rfl
  have h2 : (SBool.cmp .addC .W64 (.bin .shl .W64 (.var 20) (.lit 5))
      (.bin .add .W64 (.var 20) (.lit 16))).eval env = false := by
    have e1 := shl5_b (b := env.vars 20) (by omega)
    have e2 := add16_b (b := env.vars 20) (by omega)
    simp only [SBool.eval, Sym.eval, CmpOp.apply, low_W64, bne_eq_false_iff_eq]
    unfold BitVec.unsigned
    rw [BitVec.toNat_add, e1, e2, Nat.mod_eq_of_lt (show 32 * (env.vars 20).toNat + ((env.vars 20).toNat + 16) < 2 ^ 64 by omega)]
    norm_cast
  have h3 : ∀ {x y : BitVec 64}, low .W8 x = 0#8 → low .W8 y = 0#8 →
      CmpOp.apply .eq .W8 (BinOp.apply .or .W8 x y) (BitVec.ofNat 64 0) = true := fun hx hy ↦ by
    simp only [CmpOp.apply, BinOp.apply, hx, hy]
    decide
  have key : ∀ p q : Bool, p = false → q = false → ∀ x y : BitVec 64, CmpOp.apply .eq .W8 (BinOp.apply .or .W8
      (BinOp.apply .merge .W8 x (if p = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
      (BinOp.apply .merge .W8 y (if q = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))) (BitVec.ofNat 64 0) = true := by
    rintro _ _ rfl rfl x y
    exact h3 (merge0 x) (merge0 y)
  exact Bool.false_ne_true (hc.symm.trans (key _ _ h1 h2 _ _))

/-- **The buckets**: a size overflow goes to `ov`; else `malloc` of `33 · buckets + 16` bytes. -/
theorem b10_step (h : Pre H rt S σ0 k0 k1 ctrl t mp m0) (hS : Sc + 120 ≤ S) (hp : Placed code k)
    (hmal : MallocSpec rt Sc) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 112 (Out σ0 S 112 m0 []) NoH b10 (Pb rt σ0 m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k m0 112 (Out σ0 S 112 m0 []) NoH ov (Povf rt σ0 m0) g' st' (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 112 (Out σ0 S 112 m0 []) NoH pm (Ppm rt σ0 S m0) g' st' (rtRel σ0.own)) st := by
  have hS' : 112 ≤ S := by omega
  have hF := pre_fpre h
  have he : (b10.envAt k g st.data).regions = rsAll m0 := mid_regions hA
  obtain ⟨hpov, hbok⟩ := hA.p
  refine At2.walk hp hA (cuts := [91]) (jt := jumpTable code) wB ⟨rfl, trivial, trivial⟩
    ⟨fun st1 ⟨hm, _, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `malloc`
    have hb0 : (b10.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 112, 120) := by
      rw [he]; rfl
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 112 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
      show (b10.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq hb0]
      exact BitVec.add_zero _
    have hk1 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
    have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, 112)]) (by decide +kernel)
    have hp1 : Pov rt σ0 m0 g st1.data := pov_walk h hS' he (by decide) hpov (hm.df.trans hpov.1) hso1
    have hPc := ProverX64V3Clmul.Shim.Callees.rtpre_callee_off hF (by omega : Sc + 112 ≤ S) (by decide)
      hrsp hk1 hp1.2.1 hp1.2.2.1
    have h58 := hbok.2.1
    have hrdi : (reg st1.data .rdi).toNat = nbN (g 20) := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi nb rfl]
      exact nb_b h58
    refine Eventually.mono (At2.call hA hm hpc (hmal σ0) ⟨hPc, by rw [hrdi]; unfold nbN; omega, by call_rule hp1.1⟩
      rfl (σ := []) (res := [(.rax, 21)]) (resM := []) (p := 4) (lim := [(0, 0, 112)]) (clim := [])
      (cp := []) (Rc := fun a ↦ σ0.own a ∨ scratch st1.data Sc a ∨ False ∨ (st1.data.dmem.get? a).isNone)
      (by decide +kernel) ?_) fun st2 h2 ↦ .inr ⟨_, h2⟩
    intro st2 ⟨⟨σ1, hal⟩, hdf2⟩
    have hpost := hal.1
    refine ⟨CallEff.of_rt hpost hk1 (fun a hx ↦ .inl hx) (fun a hx ↦ .inl (.inl hx))
        (fun a hx ↦ .inl (ProverX64V3Clmul.Shim.Callees.scratch_out hF (by omega) hrsp hx))
        (fun a hx ↦ hx.elim) (fun r b n hr i hi ↦ hm.kept_ro hA.wf _ (hA.wf.mapped r b n hr i hi))
        (fun r b n hr i hi hx ↦ ?_), (fun c hc ↦ by cases hc), fresh2_none (by decide),
      (fun q hq ↦ by cases hq), (fun q hq ↦ by cases hq),
      fun a ha ↦ .inl (covered_all (ex := exOf [(.rax, 21)] []) (gC_gok _ _ _ _ _)
        (by decide +kernel) (ha.elim id False.elim)), ?_⟩
    · have hent := (regions_ent h hS' he hr).2 i hi
      rcases hx with hx | hx | hx
      · exact hent.2 (.inl hx)
      · exact hent.2 (ProverX64V3Clmul.Shim.Callees.scratch_out hF (by omega) hrsp hx)
      · exact hx.elim
    · show Ppm rt σ0 S m0 (gC [] [(.rax, 21)] [] (b10.envAt k g st.data) st2.data) st2.data
      have hg20 : gC [] [(.rax, 21)] [] (b10.envAt k g st.data) st2.data 20 = g 20 := rfl
      have hg21 : gC [] [(.rax, 21)] [] (b10.envAt k g st.data) st2.data 21 = reg st2.data .rax := rfl
      unfold Ppm
      rw [hg20, hg21]
      refine ⟨hdf2, holeKept_trans hp1.2.2.2 hal.2.2, hbok, σ1,
        ⟨hpost.2.1, hpost.2.2.1, ⟨hpost.got, hpost.threads⟩, fun a ha ↦ ?_⟩, ?_⟩
      · rcases hpost.2.2.2.2.1 a ha with hx | hx | hx
        · exact .inl hx
        · exact (hk1.isNoneRt hx).elim .inl fun hx ↦ .inr (.inl hx)
        · exact hx.elim
      · have hal2 := hal.2.1
        rw [hrdi] at hal2
        rcases hal2 with ⟨h0, hl⟩ | ⟨h0, hH, hal', hl⟩
        · exact .inl ⟨h0, hl⟩
        · exact .inr ⟨h0, ProverX64V3Clmul.Shim.Callees.handed_up_off hF (oldOk_nil S objs m0)
            (G := fun _ ↦ False) (G' := fun _ ↦ False) (fun _ hx ↦ hx) (fun _ hx ↦ hx.elim) hk1 hH,
            hal', hl⟩
  · -- the size overflows
    exact .done _ (.inl ⟨_, next_mid (A := b10) (B := ov) (P' := Povf rt σ0 m0) hA hm hpc (σ := [])
      (by decide +kernel) (by decide +kernel) (by decide) rfl rfl (by decide +kernel) fun hso _ hdf' ↦
        ⟨pov_walk h hS' he (by decide) hpov (hdf'.trans hpov.1) hso, by
          by_contra hlt
          exact nb_small (env := b10.envAt k g st.data) (by have := hbok.2.2.2; show (g 20).toNat ≤ 2 ^ 36; omega) hc.1⟩⟩)

/-- **After `malloc`**: its failure goes to `ae`; else `memset(ctrl, 0xFF, buckets + 16)`. -/
theorem pm_step (h : Pre H rt S σ0 k0 k1 ctrl t mp m0) (hS : Sc + 120 ≤ S) (hp : Placed code k)
    (hms : MemsetSpec rt Sc) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 112 (Out σ0 S 112 m0 []) NoH pm (Ppm rt σ0 S m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (fun st' ↦
      (∃ g', At2 k m0 112 (Out σ0 S 112 m0 []) NoH ae (Pae rt σ0 m0) g' st' (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 112 (Out σ0 S 112 m0 []) NoH pz (Ppz rt σ0 S m0) g' st' (rtRel σ0.own)) st := by
  have hS' : 112 ≤ S := by omega
  have hF := pre_fpre h
  have he : (pm.envAt k g st.data).regions = rsAll m0 := mid_regions hA
  obtain ⟨hdf, hhole, hbok, σ1, hrt, hcase⟩ := hA.p
  have h58 := hbok.2.1
  refine At2.walk hp hA (cuts := [490]) (jt := jumpTable code) wP ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `malloc` failed
    have h0 : g 21 = 0 := of_decide_eq_true (cZero_spec (x := .var 21) hc.1).symm
    have hlv : σ1.live = σ0.live ∧ Host.refuses := by
      rcases hcase with ⟨-, hl⟩ | ⟨h21, -⟩
      · exact hl
      · exact absurd h0 h21
    exact .done _ (.inl ⟨_, next_mid (A := pm) (B := ae) (P' := Pae rt σ0 m0) hA hm hpc (σ := [])
      (by decide +kernel) (by decide +kernel) (by decide) rfl rfl (by decide +kernel) fun hso hk hdf' ↦
        ⟨hdf'.trans hdf, holeKept_walk h hS' he (by decide) hhole hso, σ1,
          rtAt_walk h hS' he (by decide) hrt hso hk, hlv⟩⟩)
  · -- `memset`
    have h21 : g 21 ≠ 0 := of_decide_eq_false (cZero_spec (x := .var 21) hc.1).symm
    obtain ⟨hH, hal, hlv⟩ : Handed S σ0 σ1 (fun _ ↦ False) m0 st.data (g 21) (nbN (g 20)) ∧
        MallocAligned (nbN (g 20)) (g 21) ∧ σ1.live = (g 21, nbN (g 20)) :: σ0.live := by
      rcases hcase with ⟨h0, -⟩ | ⟨-, hH, hal, hlv⟩
      · exact absurd h0 h21
      · exact ⟨hH, hal, hlv⟩
    have hnw : (g 21).toNat + nbN (g 20) ≤ 2 ^ 64 := hH.2.1
    obtain ⟨hct, hcp⟩ := ctrl_eq h58 hnw
    have hadr : ∀ j, ctrlOf g + BitVec.ofNat 64 j = g 21 + BitVec.ofNat 64 (32 * (g 20).toNat + j) := by
      intro j; rw [hcp, BitVec.add_assoc, ← BitVec.ofNat_add]
    have hb0 : (pm.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 112, 120) := by
      rw [he]; rfl
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 112 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
      show (pm.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq hb0]
      exact BitVec.add_zero _
    have hk0 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hk1 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk0
    have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, 112)]) (by decide +kernel)
    have hrt1 := rtAt_walk h hS' he (by decide) hrt hso1 hk0
    have hrdi : reg st1.data .rdi = ctrlOf g := hm.regs .rdi ctrlS rfl
    have hrdx : (reg st1.data .rdx).toNat = (g 20).toNat + 16 := by
      rw [show reg st1.data .rdx = _ from hm.regs .rdx (.bin .add .W64 (.var 20) (.lit 16)) rfl]
      exact add16_b h58
    have hrsi : reg st1.data .rsi = BitVec.ofNat 64 255 := hm.regs .rsi (.lit 255) rfl
    -- the control bytes are bytes of the block
    have hin : ∀ {q : BitVec 64}, InRange (ctrlOf g) ((g 20).toNat + 16) q →
        ∃ i < nbN (g 20), q = g 21 + BitVec.ofNat 64 i := by
      intro q hq
      obtain ⟨j, hj, rfl⟩ := inRange_exists' (by unfold NoWrap; rw [hct]; unfold nbN at hnw; omega) hq
      exact ⟨32 * (g 20).toNat + j, by unfold nbN; omega, hadr j⟩
    have hrc_ne : ∀ {q : BitVec 64}, InRange (ctrlOf g) ((g 20).toNat + 16) q →
        ¬Ent σ0 S 112 m0 [] q := by
      intro q hq
      obtain ⟨i, hi, rfl⟩ := hin hq
      exact blk_ne hH hi
    have hst0 := stackOk_at h (n := 0) (by omega) hrsp hk1
    have hstS := stackOk_at h (n := Sc) (by omega) hrsp hk1
    have hpre : MemsetPre st1.data := by
      show StackOk st1.data 0 ∧ Mapped st1.data.dmem (reg st1.data .rdi) (reg st1.data .rdx).toNat ∧
        NoWrap (reg st1.data .rdi) (reg st1.data .rdx).toNat ∧
        Apart (reg st1.data .rdi) (reg st1.data .rdx).toNat (rspOf st1.data) 8
      rw [hrdi, hrdx]
      refine ⟨hst0, fun j hj ↦ ?_, by unfold NoWrap; rw [hct]; unfold nbN at hnw; omega, ?_⟩
      · rw [hadr j]
        exact hk0 _ (hH.1 _ (by unfold nbN; omega))
      · have hS0 := h.2.1.1.1
        have hS1 := h.2.1.1.2.1
        have hnwr : NoWrap (rspOf st1.data) 8 := by
          unfold NoWrap; rw [hrsp, rsp_sub (by omega)]; omega
        refine apart_of_disj hnwr (by omega) (by decide) fun j hj hx ↦ ?_
        refine hrc_ne (q := ctrlOf g + BitVec.ofNat 64 j) ?_ (frame_ent h hS' ?_)
        · unfold InRange; rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]; exact hj
        · rw [hrsp] at hx; unfold InRange at hx ⊢; omega
    refine Eventually.mono (At2.call hA hm hpc hms ⟨hpre, hstS, .of_rt (by call_rule hm.df.trans hdf)
        (ProverX64V3Clmul.Shim.Callees.rtpre_off hF (by omega : Sc + 112 ≤ S) (by decide) hrsp hk1 hrt1) fun q hq ho ↦ by
          rw [hrdi, hrdx] at hq
          obtain ⟨i, hi, rfl⟩ := hin hq
          exact hrt1.2.1.1 _ (by rw [hlv]; exact List.mem_cons_self) i hi ho⟩ rfl (σ := [(22, capS)])
      (res := []) (resM := []) (p := 4) (lim := [(0, 0, 112)]) (clim := []) (cp := [])
      (Rc := fun a ↦ InRange (ctrlOf g) ((g 20).toNat + 16) a ∨ scratch st1.data Sc a)
      (by decide +kernel) ?_) fun st2 h2 ↦ .inr ⟨_, h2⟩
    intro st2 ⟨⟨⟨dd, hpost, hsod⟩, hkept⟩, hdf2⟩
    obtain ⟨-, hby, hso, hsv⟩ := hpost
    simp only [hrdi, hrdx] at hby hso
    have hfr : SameOutside st1.data.dmem st2.data.dmem
        (fun a ↦ InRange (ctrlOf g) ((g 20).toNat + 16) a ∨ scratch st1.data Sc a) :=
      fun a ha ↦ (hsod a fun hx ↦ ha (.inr hx)).trans (hso a fun hx ↦ ha (.inl hx))
    have hscr_ne : ∀ {q : BitVec 64}, scratch st1.data Sc q → ¬σ1.own q := by
      intro q hq hown
      obtain ⟨hmq, hoq, -⟩ := scr_facts h (by omega) hrsp hq
      rcases hrt1.2.2.2 q hown with hx | hx | ⟨_, hr, _⟩
      · exact hoq hx
      · unfold Unm at hx; rw [Option.isNone_iff_eq_none.mp hx] at hmq; cases hmq
      · cases hr
    have hrc_own : ∀ {q : BitVec 64}, InRange (ctrlOf g) ((g 20).toNat + 16) q → ¬σ1.own q := by
      intro q hq
      obtain ⟨i, hi, rfl⟩ := hin hq
      exact (hH.2.2 i hi).2.1
    refine ⟨⟨fun a ha ↦ hfr a fun hx ↦ ha (.inr (.inl hx)), fun a hx ↦ ?_, fun r b n hr i hi hx ↦ ?_,
        Kept.toRel hkept, hsv.1⟩, (fun c hc ↦ by cases hc), fresh2_none (by decide), (fun q hq ↦ by cases hq),
      (fun q hq ↦ by cases hq),
      fun a ha ↦ .inl (covered_all (ex := exOf [] []) (gC_gok _ _ _ _ _) (by decide +kernel)
        (ha.elim id False.elim)), ?_⟩
    · rcases hx with hx | hx
      · obtain ⟨i, hi, rfl⟩ := hin hx
        rcases (hH.2.2 i hi).1 with hx | hx | hx
        · exact .inl (.inl hx)
        · exact .inr hx
        · exact hx.elim
      · exact .inl (ProverX64V3Clmul.Shim.Callees.scratch_out hF (by omega) hrsp hx)
    · have hent := (regions_ent h hS' he hr).2 i hi
      rcases hx with hx | hx
      · exact hrc_ne hx hent
      · exact hent.2 (ProverX64V3Clmul.Shim.Callees.scratch_out hF (by omega) hrsp hx)
    · show Ppz rt σ0 S m0 (gC [(22, capS)] [] [] (pm.envAt k g st.data) st2.data) st2.data
      have hg20 : gC [(22, capS)] [] [] (pm.envAt k g st.data) st2.data 20 = g 20 := rfl
      have hg21 : gC [(22, capS)] [] [] (pm.envAt k g st.data) st2.data 21 = g 21 := rfl
      have hg22 : gC [(22, capS)] [] [] (pm.envAt k g st.data) st2.data 22 = capB (g 20) := rfl
      have hctl : ctrlOf (gC [(22, capS)] [] [] (pm.envAt k g st.data) st2.data) = ctrlOf g := rfl
      unfold Ppz
      rw [hg20, hg21, hg22, hctl]
      have hgot2 : GotSlots σ1 st2.data.dmem :=
        ProverX64V3Clmul.Runtime.GotSlots.of_sameOutside hrt1.2.2.1.1 hfr fun l hl i hi hx ↦ by
          rcases hx with hx | hx
          · obtain ⟨j, hj, hq⟩ := hin hx
            refine hrt1.2.2.1.1.2.1 _ (by rw [hlv]; exact List.mem_cons_self ..) l hl i hi ?_
            rw [hq]
            unfold InRange; rw [add_ofNat_sub, Nat.mod_eq_of_lt (by unfold nbN at hnw hj; omega)]
            exact hj
          · exact h.2.1.2.2.2.2.2 l hl i hi (scr_facts h (by omega) hrsp hx).2.2
      have hhole2 : HoleKept m0 st2.data :=
        holeKept_frame (holeKept_walk h hS' he (by decide) hhole hso1) hfr fun p hx ↦ .inr (by
          rcases hx with hx | hx
          · obtain ⟨i, hi, rfl⟩ := hin hx
            exact hk0 _ (hH.1 i hi)
          · have hf := scr_facts h (by omega) hrsp hx
            exact hk1.getRt hf.2.1 hf.1)
      refine ⟨hdf2, hhole2, hbok, h21, σ1,
        ⟨rt.inv_frame σ1 _ _ hrt1.1 fun a ha ↦ hfr a fun hx ↦ hx.elim (hrc_own · ha) (hscr_ne · ha),
          ProverX64V3Clmul.Runtime.LiveApart.of_kept hrt1.2.1 hkept, ⟨hgot2, hrt1.2.2.1.2⟩, hrt1.2.2.2⟩,
        handed_kept hH (hk0.trans hkept), hal, hlv, fun j hj ↦ ?_, rfl⟩
      simp only [List.length_replicate] at hj
      have hnot : ¬scratch st1.data Sc (ctrlOf g + BitVec.ofNat 64 j) := fun hx ↦ by
        obtain ⟨hmq, hoq, hret⟩ := scr_facts h (by omega) hrsp hx
        rw [hadr j] at hret
        exact (hH.2.2 _ (by unfold nbN; omega)).2.2 hret
      rw [hsod _ hnot, hby j (by simpa using hj), hrsi]
      simp

/-- **`malloc` failed**: `Err(AllocError)`, RAX `16`; `handle_alloc_error` needs R8 `≠ 0`. -/
theorem ae_step (h : Pre H rt S σ0 k0 k1 ctrl t mp m0) (hS : 112 ≤ S) (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 112 (Out σ0 S 112 m0 []) NoH ae (Pae rt σ0 m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (Done H rt S σ0 k0 k1 ctrl t mp m0) st := by
  have he : (ae.envAt k g st.data).regions = rsAll m0 := mid_regions hA
  have hg8 : g 8 = 0#64 := (hA.fixed.regs .r8).trans h.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨hdf, hhole, σ1, hrt, hlv⟩ := hA.p
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wA ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, fun st' ⟨_, hc, _⟩ ↦ ?_, trivial⟩
  · obtain ⟨h1, h2, hdf', hrt', hpost, hsoE, -⟩ := exit_gen h hS hA he hm hpc (lim := [])
      (by decide +kernel) (by decide) (G := fun _ ↦ False)
      (fun a ha ↦ scr_of h hS he (by decide) ha) hdf hrt
    refine .done _ ⟨h1, h2, .inr ⟨?_, hdf', σ1, hpost, fun a ha ↦ ?_, hlv.1, fun _ ↦ hlv.2⟩,
      holeKept_frame hhole hsoE fun _ he' ↦ .inl he'.1⟩
    · rw [show reg st'.data .rax = _ from hm.regs .rax (.lit 16) rfl]
      simp only [Sym.eval]
      decide
    · rcases hrt'.2.2.2 a ha with hx | hx | ⟨_, hr, _⟩
      · exact .inl hx
      · exact .inr hx
      · cases hr
  · exfalso
    have hc1 : (SBool.cmp .eq .W8 (.un (.bytes 0 1) .W64 (.un .trunc .W32 (.var 8))) (.lit 0)).eval
        (ae.envAt k g st.data) = false := hc.1
    revert hc1
    simp only [SBool.eval, Sym.eval]
    rw [show (ae.envAt k g st.data).vars 8 = 0#64 from hg8]
    decide

/-- **After `memset`**: the header's writes; the table at RDI is the fresh one. -/
theorem pz_step (h : Pre H rt S σ0 k0 k1 ctrl t mp m0) (hS : 112 ≤ S) (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 112 (Out σ0 S 112 m0 []) NoH pz (Ppz rt σ0 S m0) g st (rtRel σ0.own)) :
    Eventually (step1 Host.exe) (Done H rt S σ0 k0 k1 ctrl t mp m0) st := by
  have he : (pz.envAt k g st.data).regions = rsAll m0 := mid_regions hA
  have hmask : t.mask = 0 := h.2.2.2.2.2.2.2.2.2.1
  have hrep := h.2.2.2.1
  have hat := h.2.2.1
  have hdisj := h.2.2.2.2.2.2.1
  obtain ⟨hdf, hhole, hbok, h21, σ1, hrt, hH, hal, hlv, hby, hg22⟩ := hA.p
  obtain ⟨⟨e, he20, he2⟩, h58, hadd, h16⟩ := hbok
  have hnw : (g 21).toNat + nbN (g 20) ≤ 2 ^ 64 := hH.2.1
  obtain ⟨hct, hcp⟩ := ctrl_eq h58 hnw
  have hadr : ∀ j, ctrlOf g + BitVec.ofNat 64 j = g 21 + BitVec.ofNat 64 (32 * (g 20).toNat + j) := by
    intro j; rw [hcp, BitVec.add_assoc, ← BitVec.ofNat_add]
  have hb4 : 4 ≤ (g 20).toNat := by
    rw [he20]; calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he2
  have hb1 : (pz.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 32) := by rw [he]; rfl
  refine At2.walk hp hA (cuts := []) (jt := jumpTable code) wZ ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨h1, h2, hdf', hrt', hpost, hsoE, hk⟩ := exit_gen h hS hA he hm hpc
    (lim := [(0, 16, 24), (1, 0, 24)]) (by decide +kernel) (by decide)
    (G := InRange (reg m0 .rdi) 32) (fun a ha ↦ (inLim_out h hS he (by decide) ha).2 (by decide))
    hdf hrt
  have hw0 := wordAt_leaf hm (r := 1) (off := 0) (v := ctrlS) hb1 (by decide) (by decide +kernel)
  have hw8 := wordAt_leaf hm (r := 1) (off := 8)
    (v := .bin .add .W64 (.var 20) (.lit 18446744073709551615)) hb1 (by decide) (by decide +kernel)
  have hw16 := wordAt_leaf hm (r := 1) (off := 16) (v := .var 22) hb1 (by decide) (by decide +kernel)
  have hcap := capB_eq (add := (reg m0 .rsi).toNat) ⟨⟨e, he20, he2⟩, h58, hadd, h16⟩
  rw [BitVec.add_zero] at hw0
  rw [show (Sym.eval (pz.envAt k g st.data) (.bin .add .W64 (.var 20) (.lit 18446744073709551615))).toNat =
    (g 20).toNat - 1 from hcap.2] at hw8
  rw [show (Sym.var 22).eval (pz.envAt k g st.data) = g 22 from rfl, hg22, hcap.1] at hw16
  -- the items word, untouched since the entry
  have hitems : WordAt st'.data.dmem (reg m0 .rdi + 24#64) 8 0 := by
    refine ProverAsm.Runtime.WordAt.of_agree ((hrep.empty hmask).1 ▸ hat.items) fun i hi ↦ ?_
    have hent : Ent σ0 S 112 m0 [] (reg m0 .rdi + 24#64 + BitVec.ofNat 64 i) := by
      refine hdr_ent h hS ?_
      unfold InRange
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]
      omega
    rw [hm.sameOutside_within hA.wf (lim := [(0, 16, 24), (1, 0, 24)]) (by decide +kernel) _
      (items_not_inLim h hS he (by decide) hi)]
    refine hA.frame _ fun hx ↦ ?_
    rcases hx with hx | hx | hx | hx
    · exact items_not_inLim h hS he (L := pz.dirty) (by decide) hi hx
    · exact hx
    · exact hent.2 hx
    · have h1 := hent.1; unfold Unm at hx; rw [Option.isNone_iff_eq_none.mp hx] at h1; cases h1
  -- the control bytes
  have hctrlB : ∀ j < (g 20).toNat - 1 + 16,
      st'.data.dmem.get? (ctrlOf g + BitVec.ofNat 64 j) = some ctrlEmpty := by
    intro j hj
    have hne : ¬Ent σ0 S 112 m0 [] (ctrlOf g + BitVec.ofNat 64 j) := by
      rw [hadr j]; exact blk_ne hH (by unfold nbN; omega)
    rw [hsoE _ hne, hby j (by simp only [List.length_replicate]; omega)]
    simp [ctrlEmpty]
  -- the new table
  let t' : RawTable UInt32 VecWords :=
    ⟨(g 20).toNat - 1, 0, capOf ((g 20).toNat - 1), fun _ ↦ ctrlEmpty, fun _ ↦ 0, fun _ ↦ (0, 0, 0)⟩
  have hne : t'.mask ≠ 0 := by show (g 20).toNat - 1 ≠ 0; omega
  have hblock : block 32 (ctrlOf g) t'.mask = [(g 21, nbN (g 20))] := by
    simp only [block, hne, ↓reduceIte]
    show [(ctrlOf g - BitVec.ofNat 64 (ctrlOff 32 ((g 20).toNat - 1 + 1)),
      ctrlOff 32 ((g 20).toNat - 1 + 1) + ((g 20).toNat - 1) + 1 + 16)] = _
    rw [Nat.sub_add_cancel (by omega), ctrlOff32, hcp, BitVec.add_sub_cancel]
    unfold nbN; congr 2; omega
  have hregs : regions 32 (ctrlOf g) t'.mask = [(g 21, nbN (g 20))] := by
    simp only [regions, hne, ↓reduceIte]; exact hblock
  have hold : block 32 ctrl t.mask = [] := by simp only [block, hmask, ↓reduceIte]
  have hmp : mp = fun _ ↦ none := funext fun key ↦ mp_none hrep hmask key
  have hrep' : t'.Rep (H k0 k1) mp := by
    rw [hmp]
    exact RawTable.rep_fresh (hash := H k0 k1) (t := t')
      ⟨e, by show (g 20).toNat - 1 + 1 = 2 ^ e; omega⟩ (.inr (by show 3 ≤ (g 20).toNat - 1; omega))
      rfl rfl fun _ _ ↦ rfl
  have hat' : RawTableAtBy 32 hintE st'.data.dmem (reg m0 .rdi) (ctrlOf g) t' :=
    ⟨hw0, hw8, hw16, hitems, by
      rw [hct]
      have := hal 4 (by decide) (by unfold nbN; omega)
      omega, hctrlB, fun _ _ hf ↦ (RawTable.empty_not_full hf).elim⟩
  have hblk_ne : ∀ i < nbN (g 20), ¬Ent σ0 S 112 m0 [] (g 21 + BitVec.ofNat 64 i) :=
    fun i hi ↦ blk_ne hH hi
  have hnwo : NoWrap (reg m0 .rdi) 32 := hdisj.1 _ (List.mem_cons_self ..)
  have hrax : reg st'.data .rax = BitVec.ofNat 64 (2 ^ 64 - 1) := by
    rw [show reg st'.data .rax = _ from hm.regs .rax (.lit 18446744073709551615) rfl]; rfl
  have hhole' : HoleKept m0 st'.data := holeKept_frame hhole hsoE fun _ he' ↦ .inl he'.1
  refine .done _ ⟨h1, h2, .inl ⟨hrax, hdf', σ1, ctrlOf g, t', (rtpost_mono hpost fun _ hx ↦ .inl hx).give _,
    fun a ha ↦ ?_, hat', hrep', hadd, ?_, ?_, ?_, ?_, ?_⟩, hhole'⟩
  · rcases hrt'.2.2.2 a ha with hx | hx | ⟨_, hr, _⟩
    · exact .inl hx
    · exact .inr (.inl hx)
    · cases hr
  · rw [hblock]
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨by rw [hlv]; exact List.mem_cons_self .., fun i hi ↦ hk _ (hH.1 i hi), hH.2.1⟩
  · rw [hblock, hold]
    exact .of_eq hlv
  · rw [hblock, hold]
    refine .inr fun x hx ↦ ?_
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨fun i hi ↦ hk _ (hH.1 i hi), hH.2.1,
      fun i hi ↦ ⟨(hH.2.2 i hi).1.imp_right (Or.imp_right False.elim), (hH.2.2 i hi).2⟩⟩
  · intro q ⟨r, hr, hq⟩ hown
    rw [List.mem_singleton] at hr
    subst hr
    have hent := hdr_ent h hS hq
    rcases hrt'.2.2.2 q hown with hx | hx | ⟨_, hr, _⟩
    · exact hent.2 (.inl hx)
    · have h1 := hent.1; unfold Unm at hx; rw [Option.isNone_iff_eq_none.mp hx] at h1; cases h1
    · cases hr
  · rw [hregs]
    have hd2 := List.pairwise_cons.mp hdisj.2
    have hstk : NoWrap (stackRegion m0 S).1 (stackRegion m0 S).2 :=
      hdisj.1 _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    refine ⟨fun x hx ↦ ?_, ?_⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact hnwo
      · exact hstk
      · exact hH.2.1
    · refine List.Pairwise.cons ?_ (List.Pairwise.cons ?_ (List.pairwise_singleton _ _))
      · intro y hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
        rcases hy with rfl | rfl
        · exact hd2.1 _ (List.mem_cons_self ..)
        · exact apart_symm (apart_of_disj hnwo (by unfold nbN; omega) (Nat.succ_pos _) fun i hi hx ↦
            hblk_ne i hi (hdr_ent h hS hx))
      · intro y hy
        obtain rfl := List.mem_singleton.mp hy
        exact apart_symm (apart_of_disj hstk (by unfold nbN; omega) (by unfold stackRegion; omega)
          fun i hi hx ↦ (hH.2.2 i hi).2.2 hx)

/-- **`reserve_rehash` (the hint map's copy) meets `StartK.HintsRehashSpec`**, for every hasher, given
`malloc`'s and `memset`'s contracts with 120 bytes less of stack. -/
theorem hintsRehash_spec (hp : Placed code k) (hmal : MallocSpec rt Sc) (hms : MemsetSpec rt Sc)
    (hS : Sc + 120 ≤ S) :
    StartK.HintsRehashSpec H rt S := by
  intro k0 k1 σ0 ctrl t mp m0 h
  rw [show Kraken.label! ProverX64V3Clmul.Isa.IsaRHintClosure0.entryLabel = Host.addrOf k from
    hp.label (j := 0) rfl]
  have hS' : 112 ≤ S := by omega
  refine Eventually.bind (entry_step h hS' hp) fun st hst ↦ ?_
  rcases hst with ⟨g, hA⟩ | ⟨g, hA⟩
  · exact ov_step h hS' hp hA
  refine Eventually.bind (b10_step h hS hp hmal hA) fun st hst ↦ ?_
  rcases hst with ⟨g, hA⟩ | ⟨g, hA⟩
  · exact ov_step h hS' hp hA
  refine Eventually.bind (pm_step h hS hp hms hA) fun st hst ↦ ?_
  rcases hst with ⟨g, hA⟩ | ⟨g, hA⟩
  · exact ae_step h hS' hp hA
  · exact pz_step h hS' hp hA

end

#guard_axioms hintsRehash_spec

end ProverX64V3Clmul.Shim.Start.HintsRehash
