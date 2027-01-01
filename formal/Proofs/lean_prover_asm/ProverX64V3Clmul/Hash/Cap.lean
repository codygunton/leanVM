module

public import ProverX64V3Clmul.Hash.Cap.Facts
import ProverX64V3Clmul.KeccakGkr.Frame
public import ProverX64V3Clmul.Runtime.Ghost.Fns
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Runtime.X64.CallRule
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Hash.Cap.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Std.AllocGlobal
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `fallible_with_capacity` meets `FallibleFor`, x86v3clmul

`hashbrown`'s `RawTableInner::fallible_with_capacity::<Global>` sizes a table (`Facts.lean`: a power of
two of buckets that holds the capacity), takes its block from `malloc`, fills its control bytes with
`EMPTY` (`memset`) and writes the header. A size overflow ends at `panic_fmt`, a failed `malloc` at
`handle_alloc_error`, stop entries both. The layout has more than 16 bytes, so the branches for a layout
of 0 bytes and for `posix_memalign` are dead.
-/

namespace ProverX64V3Clmul.HashCap

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Runtime.HashTable ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Shim.Callees (FPre Out Ent RtAt OldOk oldOk_nil frameRs objAddrs NoH
  wordAt_leaf handed_kept inRange_exists' apart_of_disj)
open ProverAsm.Runtime.X64.FinishGrow (rsp_sub add_ofNat_sub toNat_off unm_of_kept
  wfro_of cZero cZero_spec rtpost_mono)
open ProverX64V3Clmul.Std.AllocGlobal (code)

open ProverX64V3Clmul.Hash (add64 and64 sub64 toNat_add_of toNat_sub_ofNat toNat_sub_le toNat_lt64 ofNat_self
  eq_ofNat and_high shr_nat le_eval BkOk M7 quot7 pow_ok ones_clz FalliblePre FalliblePost FallibleFor inRange_add)

set_option Elab.async false

@[expose] public section

/-! ## The walks -/

sym_walk wEntry := run code (jumpTable code) [34, 51] entry.i entry.S
sym_walk wOv := run code (jumpTable code) [] ov.i ov.S
sym_walk wB := run code (jumpTable code) [51, 67, 70, 109] bk.i bk.S
sym_walk wP := run code (jumpTable code) [109] pm.i pm.S
sym_walk wA := run code (jumpTable code) [] ae.i ae.S
sym_walk wZ := run code (jumpTable code) [] pz.i pz.S

end

public section
variable [Host] {k : Nat} {E : RunCfg} {S Sc : Nat} {σ0 : RtState} {m0 : MachineData}

/-- **The entry's walk**: a capacity overflow goes to `ov`; the bucket count to `bk`. -/
theorem entry_step (hE : E.Ok) (hU : Use E σ0 S m0) (h : FalliblePre E.rt S σ0 m0) (hS : 64 ≤ S) (hp : Placed code k) :
    Eventually E.tr (fun st ↦
      (¬Small m0 ∧ ∃ g, At2 k m0 64 (Out σ0 S 64 m0 []) NoH ov (Pov E.rt σ0 m0) g st (rtRel σ0.own)) ∨
      ∃ g, At2 k m0 64 (Out σ0 S 64 m0 []) NoH bk (Pb E.rt σ0 m0) g st (rtRel σ0.own)) ⟨m0, Host.addrOf k⟩ := by
  have hA := entry_at (k := k) h hS
  have he : (entry.envAt k (g0 m0) m0).regions = rsAll m0 := entry_regions m0
  have hP0 : Pov E.rt σ0 m0 (g0 m0) m0 := ⟨h.1.df, h.2.1.2.1, h.2.1.2.2.2.2.1, fun _ _ hu ↦ hu, .refl _⟩
  have hx3 : (entry.envAt k (g0 m0) m0).vars 3 = reg m0 .rdx := hA.fixed.regs .rdx
  have to_bk : ∀ {S' : SState} {st' : MachineState} {X : Sym},
      Match (entry.envAt k (g0 m0) m0) S' st'.data → st'.pc = Host.addrOf (k + bk.i) →
      edgeOk2 [(20, X)] entry bk 4 S' [(0, 0, 64)] = true →
      writesWithin S' [(0, 0, 64)] = true →
      (entry.dirty ++ [(0, 0, 64)]).all (covered [(20, X)] [] entry bk) = true →
      BkOk (reg m0 .rdx).toNat (X.eval (entry.envAt k (g0 m0) m0)).toNat →
      ∃ g, At2 k m0 64 (Out σ0 S 64 m0 []) NoH bk (Pb E.rt σ0 m0) g st' (rtRel σ0.own) := fun hm hpc hok hwl hcv hb ↦
    ⟨_, hA.next hm hpc (σ := [(20, _)]) (p := 4) (lim := [(0, 0, 64)]) hok (fresh2_none (by decide))
      (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
      (fun a ha ↦ .inl (covered_all (ex := []) (l := entry.dirty ++ [(0, 0, 64)]) (fun _ _ ↦ rfl)
        hcv (ha.elim id False.elim)))
      ⟨pov_walk h hS he (by decide) hP0 (hm.df.trans hA.p) (hm.sameOutside_within hA.wf hwl)
        (hm.kept_ro hA.wf), hb⟩⟩
  have big : (SBool.cmp .eq .W64 (.bin .shr .W64 (.var 3) (.lit 61)) (.lit 0)).not.eval
      (entry.envAt k (g0 m0) m0) = true → ¬Small m0 := fun hc hs ↦ by
    have h2 : (!CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 ((entry.envAt k (g0 m0) m0).vars 3)
        (BitVec.ofNat 64 61)) (BitVec.ofNat 64 0)) = true := hc
    rw [Bool.not_eq_true', ProverAsm.Commit.X64.eq_toNat, decide_eq_false_iff_not, shr_nat _ (by decide),
      hx3] at h2
    refine h2 ?_
    show _ = 0
    have := hs.1
    omega
  refine At2.walkE hE hp hA (cap_in hE hU h hS (entry_regions m0) rfl _) (cuts := [34, 51]) (jt := jumpTable code) wEntry ⟨trivial, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inl ⟨big hc.1, _, hA.next hm hpc (B := ov) (σ := []) (p := 4)
        (lim := [(0, 0, 64)]) (by decide +kernel) (fresh2_none (by decide)) (fun q hq ↦ by cases hq)
        (fun q hq ↦ by cases hq)
        (fun a ha ↦ .inl (covered_all (ex := []) (l := entry.dirty ++ [(0, 0, 64)]) (fun _ _ ↦ rfl)
          (by decide +kernel) (ha.elim id False.elim)))
        (pov_walk h hS he (L := [(0, 0, 64)]) (by decide) hP0 (hm.df.trans hA.p)
          (hm.sameOutside_within hA.wf (by decide +kernel)) (hm.kept_ro hA.wf))⟩),
      fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `x ≥ 15`
    have hc61 : (SBool.cmp .eq .W64 (.bin .shr .W64 (.var 3) (.lit 61)) (.lit 0)).not.eval
        (entry.envAt k (g0 m0) m0) = false := hc.1
    have hc15 : (SBool.cmp .ult .W64 (.var 3) (.lit 15)).not.eval (entry.envAt k (g0 m0) m0) = true :=
      hc.2.1
    have h15 := nult_true (by decide) hc15
    have h61 : (reg m0 .rdx).toNat < 2 ^ 61 := by
      have h1 : ((SBool.cmp .eq .W64 (.bin .shr .W64 (.var 3) (.lit 61)) (.lit 0)).eval
          (entry.envAt k (g0 m0) m0)) = true := by simpa [SBool.eval] using hc61
      have h2 : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 ((entry.envAt k (g0 m0) m0).vars 3)
          (BitVec.ofNat 64 61)) (BitVec.ofNat 64 0) = true := h1
      rw [ProverAsm.Commit.X64.eq_toNat, decide_eq_true_eq, shr_nat _ (by decide), hx3] at h2
      have h3 : (BitVec.ofNat 64 0).toNat = 0 := rfl
      rw [h3] at h2
      omega
    have h15' : 15 ≤ ((entry.envAt k (g0 m0) m0).vars 3).toNat := h15
    refine .done _ (.inr (to_bk (X := bigS) hm hpc (by decide +kernel) (by decide +kernel)
      (by decide +kernel) ?_))
    rw [← hx3] at h61 ⊢
    exact big_ok h15' h61
  · -- `x < 15`
    have hc15 : (SBool.cmp .ult .W64 (.var 3) (.lit 15)).not.eval (entry.envAt k (g0 m0) m0) = false :=
      hc.1
    have h15 : ((entry.envAt k (g0 m0) m0).vars 3).toNat < 15 := nult_false (by decide) hc15
    refine .done _ (.inr (to_bk (X := smallS) hm hpc (by decide +kernel) (by decide +kernel)
      (by decide +kernel) ?_))
    rw [← hx3]
    exact small_ok (by rw [hx3]; exact h.2.2.2.2.2.2) h15

/-- **The capacity overflow** ends at `panic_fmt`. -/
theorem ov_step (hE : E.Ok) (hU : Use E σ0 S m0) (h : FalliblePre E.rt S σ0 m0) (hS : 64 ≤ S) (hp : Placed code k) (hns : ¬Small m0) {g : Nat → BitVec 64} {st : MachineState}
    {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 64 (Out σ0 S 64 m0 []) NoH ov P g st (rtRel σ0.own)) :
    Eventually E.tr (Done E.rt S σ0 m0) st :=
  At2.walkE hE hp hA (cap_in hE hU h hS (mid_regions hA) rfl _) (cuts := []) (jt := jumpTable code) wOv ⟨rfl, trivial⟩
    ⟨fun _ ⟨_, _, hpc⟩ ↦ .done _ (.inr (.inr ⟨hns, _, by simp [stopEntries], hpc.1⟩)), trivial⟩

/-- **`malloc` failed**: `handle_alloc_error`. -/
theorem ae_step (href : Host.refuses) (hE : E.Ok) (hU : Use E σ0 S m0) (h : FalliblePre E.rt S σ0 m0) (hS : 64 ≤ S) (hp : Placed code k) {g : Nat → BitVec 64} {st : MachineState}
    {P : (Nat → BitVec 64) → MachineData → Prop}
    (hA : At2 k m0 64 (Out σ0 S 64 m0 []) NoH ae P g st (rtRel σ0.own)) :
    Eventually E.tr (Done E.rt S σ0 m0) st :=
  At2.walkE hE hp hA (cap_in hE hU h hS (mid_regions hA) rfl _) (cuts := []) (jt := jumpTable code) wA ⟨rfl, trivial⟩
    ⟨fun _ ⟨_, _, hpc⟩ ↦ .done _ (.inr (.inl ⟨.inl hpc.1, href⟩)), trivial⟩

/-- **The buckets**: a size overflow goes to `ov`; else `malloc` of the block. -/
theorem bk_step (hE : E.Ok) (hU : Use E σ0 S m0) (h : FalliblePre E.rt S σ0 m0) (hS : Sc + 72 ≤ S) (hp : Placed code k)
    (hmal : ∀ σ, MallocFn E E.rt Sc σ) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 64 (Out σ0 S 64 m0 []) NoH bk (Pb E.rt σ0 m0) g st (rtRel σ0.own)) :
    Eventually E.tr (fun st' ↦
      (¬Small m0 ∧ ∃ g', At2 k m0 64 (Out σ0 S 64 m0 []) NoH ov (Pov E.rt σ0 m0) g' st' (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 64 (Out σ0 S 64 m0 []) NoH pm (Ppm E.rt σ0 S m0) g' st' (rtRel σ0.own)) st := by
  have hS' : 64 ≤ S := by omega
  have hF := pre_fpre h
  have he : (bk.envAt k g st.data).regions = rsAll m0 := mid_regions hA
  obtain ⟨hpov, hbok⟩ := hA.p
  have hv4 : (bk.envAt k g st.data).vars 4 = reg m0 .rsi := hA.fixed.regs .rsi
  have hs : ((bk.envAt k g st.data).vars 4).toNat = (reg m0 .rsi).toNat := by rw [hv4]
  have hn : ((bk.envAt k g st.data).vars 20).toNat = (g 20).toNat := rfl
  have hn62 : (g 20).toNat ≤ 2 ^ 62 := by
    obtain ⟨⟨e, h1, -, h2⟩, -⟩ := hbok
    rw [h1]; exact Nat.pow_le_pow_right (by decide) h2
  have hto_ov : ∀ {S' : SState} {st' : MachineState}, Match (bk.envAt k g st.data) S' st'.data →
      st'.pc = Host.addrOf (k + ov.i) → edgeOk2 [] bk ov 4 S' [(0, 0, 64)] = true →
      writesWithin S' [(0, 0, 64)] = true →
      ∃ g', At2 k m0 64 (Out σ0 S 64 m0 []) NoH ov (Pov E.rt σ0 m0) g' st' (rtRel σ0.own) := fun hm hpc hok hwl ↦
    ⟨_, next_mid (A := bk) (B := ov) (P' := Pov E.rt σ0 m0) hA hm hpc (σ := []) hok hwl (by decide) rfl rfl
      (by decide +kernel) fun hso hkd hdf' ↦ pov_walk h hS' he (by decide) hpov (hdf'.trans hpov.1) hso hkd⟩
  -- the size, on the branches past the product's and the layout's checks
  have hsz : (SBool.cmp .mulC .W64 (.var 4) (.var 20)).eval (bk.envAt k g st.data) = false →
      mulGt.eval (bk.envAt k g st.data) = false → layC.eval (bk.envAt k g st.data) = true →
      SzOk (reg m0 .rsi).toNat (g 20).toNat ∧
        (tS.eval (bk.envAt k g st.data)).toNat = nbN (reg m0 .rsi).toNat (g 20).toNat := by
    intro h1 h2 h3
    have h1' : ((bk.envAt k g st.data).vars 4).toNat * ((bk.envAt k g st.data).vars 20).toNat < 2 ^ 64 :=
      mulC_false h1
    rw [hs, hn] at h1'
    have h2' := gt_false (by decide) h2
    rw [mul_val hs hn h1'] at h2'
    have hx := x_val hs hn h2'
    have hn' := n_val hn (by omega)
    obtain ⟨h4, h5⟩ := layout h3
    have h5' := addC_false h5
    rw [hx, hn'] at h5'
    have ht := t_val hs hn h2' (by omega) h5'
    have h4' := gt_false (by decide) h4
    rw [ht] at h4'
    exact ⟨⟨h2', h4'⟩, ht⟩
  -- small sizes do not overflow
  have hsm : Small m0 → (SBool.cmp .mulC .W64 (.var 4) (.var 20)).eval (bk.envAt k g st.data) = false ∧
      mulGt.eval (bk.envAt k g st.data) = false ∧ layC.eval (bk.envAt k g st.data) = true := by
    intro hsm
    have hb := hbok.2.2
    have h1 : (reg m0 .rsi).toNat * (g 20).toNat ≤ 64 * (2 ^ 36 + 8) :=
      Nat.mul_le_mul hsm.2 (by have := hsm.1; omega)
    have hoff : ctrlOff (reg m0 .rsi).toNat (g 20).toNat ≤ (reg m0 .rsi).toNat * (g 20).toNat + 15 := by
      unfold ctrlOff; omega
    have h2 : (g 20).toNat ≤ 2 ^ 36 + 8 := by have := hsm.1; omega
    have hx := x_val hs hn (by omega)
    have hn' := n_val hn (by omega)
    have ht := t_val hs hn (by omega) (by omega) (by omega)
    refine ⟨mulC_of (show ((bk.envAt k g st.data).vars 4).toNat * ((bk.envAt k g st.data).vars 20).toNat < 2 ^ 64 by
      rw [hs, hn]; omega), gt_of (by decide) (by rw [mul_val hs hn (by omega)]; omega),
      layout_of (gt_of (by decide) ?_) (addC_of ?_)⟩
    · rw [ht]; unfold nbN; omega
    · show (xS.eval _).toNat + (nS.eval _).toNat < _
      rw [hx, hn']; omega
  have hns : ∀ {b : SBool} {v : Bool}, b.eval (bk.envAt k g st.data) = v →
      (Small m0 → b.eval (bk.envAt k g st.data) = !v) → ¬Small m0 := fun {_ v} h1 h2 h3 ↦
    absurd (h1.symm.trans (h2 h3)) (by cases v <;> decide)
  have hnb : 16 < nbN (reg m0 .rsi).toNat (g 20).toNat := by
    obtain ⟨⟨e, h1, -⟩, -⟩ := hbok
    have := Nat.one_le_two_pow (n := e)
    unfold nbN; omega
  refine At2.walkE hE hp hA (cap_in hE hU h hS' (mid_regions hA) rfl _) (cuts := [51, 67, 70, 109]) (jt := jumpTable code) wB
    ⟨trivial, trivial, trivial, trivial, rfl, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inl ⟨hns hc.1 fun h ↦ (hsm h).1,
        hto_ov hm hpc (by decide +kernel) (by decide +kernel)⟩),
      fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inl ⟨hns hc.1 fun h ↦ (hsm h).2.1,
        hto_ov hm hpc (by decide +kernel) (by decide +kernel)⟩),
      fun st' ⟨_, hc, _⟩ ↦ ?_, fun st' ⟨_, hc, _⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inl ⟨hns hc.1 fun h ↦ (hsm h).2.2,
        hto_ov hm hpc (by decide +kernel) (by decide +kernel)⟩), trivial⟩
  · -- a layout of 0 bytes
    exfalso
    obtain ⟨-, ht⟩ := hsz hc.2.2.2.1 hc.2.2.1 hc.2.1
    have h0 : tS.eval (bk.envAt k g st.data) = 0 := of_decide_eq_true (cZero_spec (x := tS) hc.1).symm
    rw [h0] at ht
    have : 0 = nbN (reg m0 .rsi).toNat (g 20).toNat := ht
    omega
  · -- a layout below 16 bytes
    exfalso
    obtain ⟨-, ht⟩ := hsz hc.2.2.2.2.1 hc.2.2.2.1 hc.2.2.1
    have h15 : (SBool.or (.cmp .ult .W64 tS (.lit 15)) (.cmp .eq .W64 tS (.lit 15))).eval
        (bk.envAt k g st.data) = true := hc.1
    rw [le_eval, decide_eq_true_eq, ht] at h15
    have : nbN (reg m0 .rsi).toNat (g 20).toNat ≤ 15 := h15
    omega
  · -- `malloc`
    obtain ⟨hsok, ht⟩ := hsz hc.2.2.2.2.1 hc.2.2.2.1 hc.2.2.1
    have hb0 : (bk.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 64, 72) := by
      rw [he]; rfl
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 64 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
      show (bk.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq hb0]
      exact BitVec.add_zero _
    have hk1 : Kept m0.dmem st1.data.dmem := hpov.2.2.2.2.trans (hm.kept_ro hA.wf)
    have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, 64)]) (by decide +kernel)
    have hp1 : Pov E.rt σ0 m0 g st1.data := pov_walk h hS' he (by decide) hpov (hm.df.trans hpov.1) hso1 (hm.kept_ro hA.wf)
    have hPc := ProverX64V3Clmul.Shim.Callees.rtpre_callee hF (by omega : Sc + 64 ≤ S) (by decide)
      hrsp hk1 hp1.2.1 hp1.2.2.1
    have hrdi : (reg st1.data .rdi).toNat = nbN (reg m0 .rsi).toNat (g 20).toNat := by
      rw [show reg st1.data .rdi = _ from hm.regs .rdi tS rfl]
      exact ht
    refine Eventually.monoR (At2.callR hA hm hpc (hmal σ0).spec ⟨⟨hPc, by rw [hrdi]; omega, (by call_rule hp1.1)⟩, onStk_at hU h (by omega) hrsp⟩
      rfl (σ := []) (res := [(.rax, 21)]) (resM := []) (p := 4) (lim := [(0, 0, 64)]) (clim := [])
      (cp := []) (Rc := fun a ↦ σ0.own a ∨ scratch st1.data Sc a ∨ False ∨ (st1.data.dmem.get? a).isNone)
      (by decide +kernel) ?_) fun st2 h2 ↦ .inr ⟨_, h2⟩
    intro st2 ⟨⟨σ1, hal⟩, hdf2⟩
    have hpost := hal.1
    refine ⟨CallEff.of_rt hpost (Kept.toRel hk1) (fun a hx ↦ .inl hx) (fun a hx ↦ .inl (.inl hx))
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
    · show Ppm E.rt σ0 S m0 (gC [] [(.rax, 21)] [] (bk.envAt k g st.data) st2.data) st2.data
      have hg20 : gC [] [(.rax, 21)] [] (bk.envAt k g st.data) st2.data 20 = g 20 := rfl
      have hg21 : gC [] [(.rax, 21)] [] (bk.envAt k g st.data) st2.data 21 = reg st2.data .rax := rfl
      unfold Ppm
      rw [hg20, hg21]
      refine ⟨hdf2, holeKept_trans hp1.2.2.2.1 hal.2.2, hbok, hsok, σ1,
        ⟨hpost.2.1, hpost.2.2.1, hpost.2.2.2.2.2, fun a ha ↦ ?_⟩, ?_⟩
      · rcases hpost.2.2.2.2.1 a ha with hx | hx | hx
        · exact .inl hx
        · exact .inr (.inl (ProverAsm.Runtime.X64.FinishGrow.unm_of_kept hk1 hx))
        · exact hx.elim
      · have hal2 := hal.2.1
        rw [hrdi] at hal2
        rcases hal2 with ⟨h0, hl⟩ | ⟨h0, hH, hal', hl⟩
        · exact .inl ⟨h0, hl.1⟩
        · exact .inr ⟨h0, ProverX64V3Clmul.Shim.Callees.handed_up hF (oldOk_nil S objs m0)
            (G := fun _ ↦ False) (G' := fun _ ↦ False) (fun _ hx ↦ hx) (fun _ hx ↦ hx.elim) hk1 hH,
            hal', hl⟩

omit [Host] in
/-- The control bytes in the block. -/
theorem ctrl_eq {s : Nat} {g : Nat → BitVec 64} (hnw : (g 21).toNat + nbN s (g 20).toNat ≤ 2 ^ 64) :
    (ctrlOf s g).toNat = (g 21).toNat + ctrlOff s (g 20).toNat ∧
      ∀ j, ctrlOf s g + BitVec.ofNat 64 j = g 21 + BitVec.ofNat 64 (ctrlOff s (g 20).toNat + j) := by
  refine ⟨toNat_add_ofNat _ _ (by unfold nbN at hnw; omega), fun j ↦ ?_⟩
  unfold ctrlOf
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- **After `malloc`**: its failure goes to `ae`; else `memset(ctrl, 0xFF, buckets + 16)`. -/
theorem pm_step (hE : E.Ok) (hU : Use E σ0 S m0) (h : FalliblePre E.rt S σ0 m0) (hS : Sc + 72 ≤ S) (hp : Placed code k)
    (hms : MemsetFn E Sc) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 64 (Out σ0 S 64 m0 []) NoH pm (Ppm E.rt σ0 S m0) g st (rtRel σ0.own)) :
    Eventually E.tr (fun st' ↦
      (∃ g', At2 k m0 64 (Out σ0 S 64 m0 []) NoH ae (fun _ _ ↦ Host.refuses) g' st' (rtRel σ0.own)) ∨
      ∃ g', At2 k m0 64 (Out σ0 S 64 m0 []) NoH pz (Ppz E.rt σ0 S m0) g' st' (rtRel σ0.own)) st := by
  have hS' : 64 ≤ S := by omega
  have hF := pre_fpre h
  have he : (pm.envAt k g st.data).regions = rsAll m0 := mid_regions hA
  obtain ⟨hdf, hhole, hbok, hsok, σ1, hrt, hcase⟩ := hA.p
  have hv4 : (pm.envAt k g st.data).vars 4 = reg m0 .rsi := hA.fixed.regs .rsi
  have hs : ((pm.envAt k g st.data).vars 4).toNat = (reg m0 .rsi).toNat := by rw [hv4]
  have hn : ((pm.envAt k g st.data).vars 20).toNat = (g 20).toNat := rfl
  have hn63 : (g 20).toNat + 16 ≤ 2 ^ 63 - 16 := by have := hsok.2; unfold nbN at this; omega
  refine At2.walkE hE hp hA (cap_in hE hU h hS' (mid_regions hA) rfl _) (cuts := [109]) (jt := jumpTable code) wP ⟨trivial, rfl, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ ?_, fun st1 ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · -- `malloc` failed
    have href : Host.refuses := (hcase.resolve_right fun h ↦ h.1 (of_decide_eq_true (cZero_spec (x := .var 21) hc.1).symm)).2.2
    exact .done _ (.inl ⟨_, next_mid (A := pm) (B := ae) (P' := fun _ _ ↦ Host.refuses) hA hm hpc (σ := [])
      (by decide +kernel) (by decide +kernel) (by decide) rfl rfl (by decide +kernel) fun _ _ _ ↦ href⟩)
  · -- `memset`
    have h21 : g 21 ≠ 0 := of_decide_eq_false (cZero_spec (x := .var 21) hc.1).symm
    obtain ⟨hH, hal, hlv⟩ : Handed S σ0 σ1 (fun _ ↦ False) m0 st.data (g 21)
          (nbN (reg m0 .rsi).toNat (g 20).toNat) ∧
        MallocAligned (nbN (reg m0 .rsi).toNat (g 20).toNat) (g 21) ∧
        σ1.live = (g 21, nbN (reg m0 .rsi).toNat (g 20).toNat) :: σ0.live := by
      rcases hcase with ⟨h0, -⟩ | ⟨-, hH, hal, hlv⟩
      · exact absurd h0 h21
      · exact ⟨hH, hal, hlv⟩
    have hnw : (g 21).toNat + nbN (reg m0 .rsi).toNat (g 20).toNat ≤ 2 ^ 64 := hH.2.1
    obtain ⟨hct, hadr⟩ := ctrl_eq hnw
    have hb0 : (pm.envAt k g st.data).regions[0]? = some (rspOf m0 - BitVec.ofNat 64 64, 72) := by
      rw [he]; rfl
    have hrsp : rspOf st1.data = rspOf m0 - BitVec.ofNat 64 64 := by
      rw [show rspOf st1.data = _ from hm.regs .rsp (.ptr 0 0) rfl]
      show (pm.envAt k g st.data).base 0 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq hb0]
      exact BitVec.add_zero _
    have hk0 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
    have hk1 : KeptRel (rtRel σ0.own) m0.dmem st1.data.dmem := hA.kept.trans hk0
    have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, 64)]) (by decide +kernel)
    have hrt1 := rtAt_walk h hS' he (by decide) hrt hso1 hk0
    have hrdi : reg st1.data .rdi = ctrlOf (reg m0 .rsi).toNat g :=
      (hm.regs .rdi ctrlS rfl).trans (ctrl_val hs hn hsok.1)
    have hrdx : (reg st1.data .rdx).toNat = (g 20).toNat + 16 := by
      rw [show reg st1.data .rdx = _ from hm.regs .rdx nS rfl]
      exact n_val hn (by omega)
    have hrsi : reg st1.data .rsi = BitVec.ofNat 64 255 := hm.regs .rsi (.lit 255) rfl
    -- the control bytes are bytes of the block
    have hcnw : NoWrap (ctrlOf (reg m0 .rsi).toNat g) ((g 20).toNat + 16) := by
      unfold NoWrap; rw [hct]; unfold nbN at hnw; omega
    have hin : ∀ {q : BitVec 64}, InRange (ctrlOf (reg m0 .rsi).toNat g) ((g 20).toNat + 16) q →
        ∃ i < nbN (reg m0 .rsi).toNat (g 20).toNat, q = g 21 + BitVec.ofNat 64 i := by
      intro q hq
      obtain ⟨j, hj, rfl⟩ := inRange_exists' hcnw hq
      exact ⟨ctrlOff (reg m0 .rsi).toNat (g 20).toNat + j, by unfold nbN; omega, hadr j⟩
    have hrc_ne : ∀ {q : BitVec 64}, InRange (ctrlOf (reg m0 .rsi).toNat g) ((g 20).toNat + 16) q →
        ¬Ent σ0 S 64 m0 [] q := by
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
      refine ⟨hst0, fun j hj ↦ ?_, hcnw, ?_⟩
      · rw [hadr j]
        exact hk0 _ (hH.1 _ (by unfold nbN; omega))
      · have hS0 := h.2.1.1.1
        have hS1 := h.2.1.1.2.1
        have hnwr : NoWrap (rspOf st1.data) 8 := by
          unfold NoWrap; rw [hrsp, rsp_sub (by omega)]; omega
        refine apart_of_disj hnwr (by omega) (by decide) fun j hj hx ↦ ?_
        refine hrc_ne (q := ctrlOf (reg m0 .rsi).toNat g + BitVec.ofNat 64 j) ?_ (frame_ent h hS' ?_)
        · unfold InRange; rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]; exact hj
        · rw [hrsp] at hx; unfold InRange at hx ⊢; omega
    have hwr1 : ∀ q, InRange (reg st1.data .rdi) (reg st1.data .rdx).toNat q → E.Wr st1.data.dmem q := fun q hq ↦ by
      rw [hrdi, hrdx] at hq
      obtain ⟨i, hi, rfl⟩ := hin hq
      refine (hE.live σ1 _ hrt1.1 hrt1.2.1 _ ⟨_, by rw [hlv]; exact List.mem_cons_self .., inRange_add _ hi⟩).2 (hU.2.2 _ ?_ _ ?_)
      · refine (hA.frame.trans hso1).mono fun a ha ↦ ?_
        rcases ha with (ha | ha | ha | ha) | ha
        · exact ((inLim_out h hS' he (L := pm.dirty) (by decide) ha).2 (by decide)).elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inl h))
        · exact ha.elim
        · rcases ha with ha | ha | ⟨_, hr, _⟩
          · exact .inl ha
          · refine .inr (.inl ?_)
            have hS0 := h.2.1.1.1
            have hS1 := h.2.1.1.2.1
            unfold scratch
            rw [inRange_iff (by rw [rsp_sub hS0]; omega), rsp_sub hS0] at ha ⊢
            omega
          · cases hr
        · exact .inr (.inr (.inr ha))
        · exact ((inLim_out h hS' he (L := [(0, 0, 64)]) (by decide) ha).2 (by decide)).elim (fun h ↦ .inr (.inl h)) fun h ↦ .inr (.inr (.inl h))
      · rcases (hH.2.2 i hi).1 with hx | hx | hx
        · exact .inl hx
        · exact .inr (.inr (.inr hx))
        · exact hx.elim
    have hsS : ∀ q, scratchRet st1.data Sc q → scratchRet m0 S q := fun q hq ↦ by
      have hS0 := h.2.1.1.1
      have hS1 := h.2.1.1.2.1
      have e : (rspOf st1.data).toNat = (rspOf m0).toNat - 64 := by rw [hrsp]; exact rsp_sub (by omega)
      rw [ProverX64V3Clmul.KeccakGkr.scratchRet_iff (by omega) (by omega), e] at hq
      rw [ProverX64V3Clmul.KeccakGkr.scratchRet_iff hS0 hS1]
      omega
    have hrule : DataRule E.rt (CopyMem Sc st1.data) st1.data := .of_inv (h.1.sub hrsp (by decide) (hm.df.trans hdf)) hrt1.1 fun q hq ↦ hq.elim
      (fun hq ↦ by
        rw [hrdi, hrdx] at hq
        obtain ⟨i, hi, rfl⟩ := hin hq
        exact hrt1.2.1.1 _ (by rw [hlv]; exact List.mem_cons_self) i hi) fun hq ho ↦ (hrt1.2.2.2 q ho).elim (h.2.1.2.2.2.1 q (hsS q hq)) fun hu ↦ by
          have h1 := ProverX64V3Clmul.KeccakGkr.stackOk_mapped h.2.1.1 (hsS q hq)
          have h2 : m0.dmem.get? q = none := Option.isNone_iff_eq_none.mp (hu.resolve_right fun ⟨_, h, _⟩ ↦ nomatch h)
          rw [h2] at h1
          cases h1
    refine Eventually.monoR (At2.callR hA hm hpc hms.spec ⟨⟨⟨hpre, hstS, hrule⟩, hwr1⟩, onStk_at hU h (by omega) hrsp⟩ rfl (σ := [(22, capS)])
      (res := []) (resM := []) (p := 4) (lim := [(0, 0, 64)]) (clim := []) (cp := [])
      (Rc := fun a ↦ InRange (ctrlOf (reg m0 .rsi).toNat g) ((g 20).toNat + 16) a ∨ scratch st1.data Sc a)
      (by decide +kernel) ?_) fun st2 h2 ↦ .inr ⟨_, h2⟩
    intro st2 ⟨⟨⟨dd, hpost, hsod⟩, hkept⟩, hdf2⟩
    obtain ⟨-, hby, hso, hsv⟩ := hpost
    simp only [hrdi, hrdx] at hby hso
    have hfr : SameOutside st1.data.dmem st2.data.dmem
        (fun a ↦ InRange (ctrlOf (reg m0 .rsi).toNat g) ((g 20).toNat + 16) a ∨ scratch st1.data Sc a) :=
      fun a ha ↦ (hsod a fun hx ↦ ha (.inr hx)).trans (hso a fun hx ↦ ha (.inl hx))
    have hscr_ne : ∀ {q : BitVec 64}, scratch st1.data Sc q → ¬σ1.own q := by
      intro q hq hown
      obtain ⟨hmq, hoq, -⟩ := scr_facts h (by omega) hrsp hq
      rcases hrt1.2.2.2 q hown with hx | hx | ⟨_, hr, _⟩
      · exact hoq hx
      · unfold Unm at hx; rw [Option.isNone_iff_eq_none.mp hx] at hmq; cases hmq
      · cases hr
    have hrc_own : ∀ {q : BitVec 64}, InRange (ctrlOf (reg m0 .rsi).toNat g) ((g 20).toNat + 16) q →
        ¬σ1.own q := by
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
    · show Ppz E.rt σ0 S m0 (gC [(22, capS)] [] [] (pm.envAt k g st.data) st2.data) st2.data
      have hg20 : gC [(22, capS)] [] [] (pm.envAt k g st.data) st2.data 20 = g 20 := rfl
      have hg21 : gC [(22, capS)] [] [] (pm.envAt k g st.data) st2.data 21 = g 21 := rfl
      have hg22 : gC [(22, capS)] [] [] (pm.envAt k g st.data) st2.data 22 = capB (g 20) := rfl
      have hctl : ∀ s, ctrlOf s (gC [(22, capS)] [] [] (pm.envAt k g st.data) st2.data) = ctrlOf s g :=
        fun _ ↦ rfl
      unfold Ppz
      rw [hg20, hg21, hg22, hctl]
      have hgot2 : RtTail σ0 σ1 m0.dmem st2.data.dmem :=
        RtTail.frame hrt1.2.2.1 hfr fun l hl i hi hx ↦ by
          rcases hx with hx | hx
          · obtain ⟨j, hj, hq⟩ := hin hx
            refine hrt1.2.2.1.1.2.1 _ (by rw [hlv]; exact List.mem_cons_self ..) l hl i hi ?_
            rw [hq]
            unfold InRange; rw [add_ofNat_sub, Nat.mod_eq_of_lt (by omega)]
            exact hj
          · exact h.2.1.2.2.2.2.2 l hl i hi (scr_facts h (by omega) hrsp hx).2.2
      have hhole2 : HoleKept m0 st2.data :=
        holeKept_frame (holeKept_walk h hS' he (by decide) hhole hso1) hfr fun p hx ↦ .inr (by
          rcases hx with hx | hx
          · obtain ⟨i, hi, rfl⟩ := hin hx
            exact hk0 _ (hH.1 i hi)
          · exact hk1.getRt (scr_facts h (by omega) hrsp hx).2.1 (scr_facts h (by omega) hrsp hx).1)
      refine ⟨hdf2, hhole2, hbok, hsok, h21, σ1,
        ⟨E.rt.inv_frame σ1 _ _ hrt1.1 fun a ha ↦ hfr a fun hx ↦ hx.elim (hrc_own · ha) (hscr_ne · ha),
          ProverX64V3Clmul.Runtime.LiveApart.of_kept hrt1.2.1 hkept, hgot2, hrt1.2.2.2⟩,
        handed_kept hH (hk0.trans hkept), hal, hlv, fun j hj ↦ ?_, rfl⟩
      simp only [List.length_replicate] at hj
      have hnot : ¬scratch st1.data Sc (ctrlOf (reg m0 .rsi).toNat g + BitVec.ofNat 64 j) := fun hx ↦ by
        obtain ⟨hmq, hoq, hret⟩ := scr_facts h (by omega) hrsp hx
        rw [hadr j] at hret
        exact (hH.2.2 _ (by unfold nbN; omega)).2.2 hret
      rw [hsod _ hnot, hby j (by simpa using hj), hrsi]
      simp

/-- **After `memset`**: the header's writes and the return. -/
theorem pz_step (hE : E.Ok) (hU : Use E σ0 S m0) (h : FalliblePre E.rt S σ0 m0) (hS : 64 ≤ S) (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 64 (Out σ0 S 64 m0 []) NoH pz (Ppz E.rt σ0 S m0) g st (rtRel σ0.own)) :
    Eventually E.tr (Done E.rt S σ0 m0) st := by
  have he : (pz.envAt k g st.data).regions = rsAll m0 := mid_regions hA
  obtain ⟨hdf, hhole, hbok, hsok, h21, σ1, hrt, hH, hal, hlv, hby, hg22⟩ := hA.p
  have hnw : (g 21).toNat + nbN (reg m0 .rsi).toNat (g 20).toNat ≤ 2 ^ 64 := hH.2.1
  obtain ⟨hct, hadr⟩ := ctrl_eq hnw
  have hv4 : (pz.envAt k g st.data).vars 4 = reg m0 .rsi := hA.fixed.regs .rsi
  have hs : ((pz.envAt k g st.data).vars 4).toNat = (reg m0 .rsi).toNat := by rw [hv4]
  have hn : ((pz.envAt k g st.data).vars 20).toNat = (g 20).toNat := rfl
  obtain ⟨⟨e, he20, he2, he62⟩, hadd, -⟩ := id hbok
  have hb4 : 4 ≤ (g 20).toNat := by
    rw [he20]; calc 4 = 2 ^ 2 := rfl
      _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he2
  have hb1 : (pz.envAt k g st.data).regions[1]? = some (reg m0 .rdi, 32) := by rw [he]; rfl
  refine At2.walkE hE hp hA (cap_in hE hU h hS (mid_regions hA) rfl _) (cuts := []) (jt := jumpTable code) wZ ⟨trivial, trivial⟩
    ⟨fun st' ⟨hm, _, hpc⟩ ↦ ?_, trivial⟩
  obtain ⟨h1, h2, hdf', hrt', hpost, hsoE, hk⟩ := exit_gen h hS hA he hm hpc
    (lim := [(1, 0, 32)]) (by decide +kernel) (by decide)
    (G := InRange (reg m0 .rdi) 32) (fun a ha ↦ (inLim_out h hS he (by decide) ha).2 (by decide))
    hdf hrt
  have hw0 := wordAt_leaf hm (r := 1) (off := 0) (v := ctrlS) hb1 (by decide) (by decide +kernel)
  have hw8 := wordAt_leaf hm (r := 1) (off := 8) (v := mS) hb1 (by decide) (by decide +kernel)
  have hw16 := wordAt_leaf hm (r := 1) (off := 16) (v := .var 22) hb1 (by decide) (by decide +kernel)
  have hw24 := wordAt_leaf hm (r := 1) (off := 24) (v := .lit 0) hb1 (by decide) (by decide +kernel)
  have hcap := cap_val hbok
  rw [BitVec.add_zero, show ctrlS.eval (pz.envAt k g st.data) = ctrlOf (reg m0 .rsi).toNat g from
    ctrl_val hs hn hsok.1] at hw0
  rw [show (mS.eval (pz.envAt k g st.data)).toNat = (g 20).toNat - 1 from hcap.2] at hw8
  rw [show (Sym.var 22).eval (pz.envAt k g st.data) = g 22 from rfl, hg22, hcap.1] at hw16
  have h16 := hal 4 (by decide) (by unfold nbN; omega)
  have hsub : (g 20).toNat - 1 + 1 = (g 20).toNat := by omega
  have hp0 : (g 21).toNat ≠ 0 := fun h0 ↦ h21 (BitVec.eq_of_toNat_eq h0)
  have hoff : ctrlOff (reg m0 .rsi).toNat (g 20).toNat % 16 = 0 := by unfold ctrlOff; omega
  have hblk1 : ctrlOf (reg m0 .rsi).toNat g -
      BitVec.ofNat 64 (ctrlOff (reg m0 .rsi).toNat ((g 20).toNat - 1 + 1)) = g 21 := by
    rw [hsub]; exact BitVec.add_sub_cancel _ _
  have hblk2 : ctrlOff (reg m0 .rsi).toNat ((g 20).toNat - 1 + 1) + ((g 20).toNat - 1) + 1 + 16 =
      nbN (reg m0 .rsi).toNat (g 20).toNat := by
    rw [hsub]; unfold nbN; omega
  refine .done _ (.inl ⟨h1, h2, hdf', holeKept_frame hhole hsoE fun _ he' ↦ .inl he'.1, σ1,
    ctrlOf (reg m0 .rsi).toNat g, (g 20).toNat - 1, hpost, fun a ha ↦ ?_, hw0, hw8, hw16, hw24,
    ⟨e, by omega⟩, by omega, hadd, fun h0 ↦ ?_, ?_, fun j hj ↦ ?_, ?_, ?_⟩)
  · rcases hrt'.2.2.2 a ha with hx | hx | ⟨_, hr, _⟩
    · exact .inl hx
    · exact .inr hx
    · cases hr
  · rw [h0] at hct
    have : 0 = (g 21).toNat + ctrlOff (reg m0 .rsi).toNat (g 20).toNat := hct
    omega
  · rw [hct]; omega
  · have hne : ¬Ent σ0 S 64 m0 [] (ctrlOf (reg m0 .rsi).toNat g + BitVec.ofNat 64 j) := by
      rw [hadr j]; exact blk_ne hH (by unfold nbN; omega)
    rw [hsoE _ hne, hby j (by simp only [List.length_replicate]; omega)]
    simp [ctrlEmpty]
  · show Handed S σ0 σ1 _ m0 st'.data (_ - _) _
    rw [hblk1, hblk2]
    exact handed_kept hH hk
  · show σ1.live = (_ - _, _) :: _
    rw [hblk1, hblk2]
    exact hlv

/-- **The run**: the return, an allocation failure, or, the sizes not small, a stop. -/
theorem fallible_run (hp : Placed code k) (hE : E.Ok) (hmal : ∀ σ, MallocFn E E.rt Sc σ) (hms : MemsetFn E Sc)
    (hS : Sc + 72 ≤ S) (hU : Use E σ0 S m0) (h : FalliblePre E.rt S σ0 m0) :
    Eventually E.tr (Done E.rt S σ0 m0) ⟨m0, Kraken.label! fallibleCapLabel⟩ := by
  rw [show Kraken.label! fallibleCapLabel = Host.addrOf k from hp.label (j := 0) rfl]
  have hS' : 64 ≤ S := by omega
  refine Eventually.bindR (entry_step hE hU h hS' hp) fun st hst ↦ ?_
  rcases hst with ⟨hns, g, hA⟩ | ⟨g, hA⟩
  · exact ov_step hE hU h hS' hp hns hA
  refine Eventually.bindR (bk_step hE hU h hS hp hmal hA) fun st hst ↦ ?_
  rcases hst with ⟨hns, g, hA⟩ | ⟨g, hA⟩
  · exact ov_step hE hU h hS' hp hns hA
  refine Eventually.bindR (pm_step hE hU h hS hp hms hA) fun st hst ↦ ?_
  rcases hst with ⟨g, hA⟩ | ⟨g, hA⟩
  · exact ae_step hA.p hE hU h hS' hp hA
  · exact pz_step hE hU h hS' hp hA

/-- **`fallible_with_capacity` meets its contract under the run `E`**, the hole left alone, given `malloc`'s and
`memset`'s contracts with 72 bytes less of stack; its stops any stop, so for any capacity. -/
theorem fallible_stop (hp : Placed code k) (hE : E.Ok) (hmal : ∀ σ, MallocFn E E.rt Sc σ) (hms : MemsetFn E Sc)
    (hS : Sc + 72 ≤ S) (lim : Nat) : FallibleFor E AtStop lim E.rt S := fun _ _ h ↦
  Eventually.monoR (fallible_run hp hE hmal hms hS ⟨h.2, h.1.2.1, h.1.2.2⟩ h.1.1.1) fun _ h ↦ h.imp_right fun h ↦
    h.elim AllocStop.atStop And.right

/-- **For a capacity of at most `2^34` and entries of at most 64 bytes it stops only at a failed allocation.** -/
theorem fallible_alloc (hp : Placed code k) (hE : E.Ok) (hmal : ∀ σ, MallocFn E E.rt Sc σ) (hms : MemsetFn E Sc)
    (hS : Sc + 72 ≤ S) : FallibleFor E AllocStop (2 ^ 34) E.rt S := fun _ _ h ↦
  Eventually.monoR (fallible_run hp hE hmal hms hS ⟨h.2, h.1.2.1, h.1.2.2⟩ h.1.1.1) fun _ h' ↦ h'.imp_right fun h' ↦
    h'.elim id fun h' ↦ absurd h.1.1.2 h'.1

#guard_axioms fallible_stop
#guard_axioms fallible_alloc

end

end ProverX64V3Clmul.HashCap
