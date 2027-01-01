module

import ProverAsm.Runtime.X64.CallRuleTac
public import ProverX64V3Clmul.Shim.ProgramNew.Err.Facts
public import ProverX64V3Clmul.Shim.ProgramNew.Err.Walk
public import ProverAsm.Heavy

/-!
# `Program::new`'s failures (P9): `ErrStep` and `Err87Step`

- `err_step`: from `err`, the slot's two words and `drop_glue::<CompiledProgram>` (`At2.call`, the
  outer memory widened to `OutE` first, `err_widen`), then `from_errD`: the return when the
  stacked buffer's capacity is `0`, else the tail call of `free` of its buffer.
- `err87_step`: from `err87`, the slot's two words and `free` of the stacked buffer (its capacity
  `16 n`, `n > 0`: the branch past it is dead), then `from_errF`: the tail call of the drop.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Err

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverAsm.Commit.X64 (toNat_sub_ofNat)

set_option Elab.async false

@[expose] public section

section
variable [Host] {rt : Runtime} {S Sc : Nat}

/-- The failure paths' test at a cut, true: the capacity is `0`. -/
theorem cap_true {c : Cut} {k : Nat} {g : Nat → BitVec 64} {d : MachineData}
    (h : (SBool.cmp .eq .W64 (.var 36) (.lit 0)).eval (c.envAt k g d) = true) : g 36 = 0 := by
  have : (low .W64 (g 36) == low .W64 (BitVec.ofNat 64 0)) = true := h
  simpa using this

/-- The failure paths' test at a cut, false: the capacity is not `0`. -/
theorem cap_false {c : Cut} {k : Nat} {g : Nat → BitVec 64} {d : MachineData}
    (h : (SBool.cmp .eq .W64 (.var 36) (.lit 0)).eval (c.envAt k g d) = false) : g 36 ≠ 0 := by
  have : (low .W64 (g 36) == low .W64 (BitVec.ofNat 64 0)) = false := h
  simpa using this

/-- The slot's bytes: the function's to read, none of `cbl`'s. -/
theorem slot_safe {σ0 : RtState} {cbs : List UInt8} {prog : List ProverAsm.Model.Execute.Op}
    {hints : List (Nat × List ProverAsm.Model.Execute.RHint)} {cbl : List HeapBlock}
    {m0 : MachineData} (hpre : ProgramNewPre rt S σ0 cbs prog hints cbl m0) {i : Nat}
    (hi : i < 216) : Safe σ0 S m0 cbl (reg m0 .rdi + BitVec.ofNat 64 i) :=
  ⟨res_mine hpre hi, obj_not_cbl hpre (q := (reg m0 .rdi, 216)) (.inl rfl) hi⟩

/-- **What a tail-called runtime function keeps of the entry's**, its gift among what the failure may release. -/
theorem saved_step {σ0 : RtState} {cbl : List HeapBlock} {m0 d d' : MachineData} {σ σ' : RtState} {G : BitVec 64 → Prop}
    (h : SavedRel (rtRel (RlsE σ0 cbl)) m0 d) (hpost : RtPostFree rt Sc σ σ' G d d')
    (hown : ∀ a, σ.own a → σ0.own a ∨ Unm m0 a ∨ InRegions cbl a)
    (hG : ∀ a, G a → σ0.own a ∨ Unm m0 a ∨ InRegions cbl a) : SavedRel (rtRel (RlsE σ0 cbl)) m0 d' :=
  .of (fun r hr => (hpost.regs r hr).trans (h.regs r hr))
    (h.kept.trans_rt hpost.keepFree (fun _ h => h) fun a h => relE (h.elim (hown a) (hG a)))

/-- **From `errD`**: the capacity `0`, the return; else the tail call of `free` of the stacked
buffer. -/
theorem from_errD (hF : FreeSpec rt Sc) (hS : Sc + fsz ≤ S) {r : Run} (hr : r.Ok rt S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 r.k r.m0 fsz (OutE r.σ0 S r.m0 r.cbl) (Hp r.σ0 r.m0) errD (PErrD rt r) g st (rtRel (RlsE r.σ0 r.cbl))) :
    Eventually (step1 Host.exe) (r.Done rt S) st := by
  obtain ⟨hp, hpre⟩ := hr
  obtain ⟨herr, hdf, σ, hE⟩ := hA.p
  have hS0 : fsz ≤ S := by omega
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wErrD ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the capacity `0`: the return
    have h36 := cap_true hc.1
    have hnb : vecBlock 8 (g 36).toNat (g 31).toNat = [] := by simp [vecBlock, h36]
    rw [hnb] at hE
    have hdm := dmem_eq hm hA.wf wrD0
    obtain ⟨hpc', hrsp', hsv', hso'⟩ := hA.exit hm hpc exitD
    refine .done _ (.inl ⟨hpc', hrsp', post_of herr (by rw [hdm]; exact hE)
      (hm.df.trans hdf) hsv' (frame_base hpre hS0 hA rfl rfl (by decide) (fun _ h => h) hso')
      (fields_of hA rfl (fun _ hw => List.mem_append_right _ (List.mem_append_right _ hw))
        fun i _ => by rw [hdm]; rfl)⟩)
  · -- the tail call of `free`
    have h36 := cap_false hc.1
    have h36' : (g 36).toNat ≠ 0 := fun h => h36 (BitVec.eq_of_toNat_eq (by simpa using h))
    let x : HeapBlock := (g 31, 8 * (g 36).toNat)
    have hnb : vecBlock 8 (g 36).toNat (g 31).toNat = [x] := by simp [vecBlock, h36']; rfl
    rw [hnb] at hE
    have hdm := dmem_eq hm hA.wf wrD1
    obtain ⟨hrsp', hret', hsv', hso'⟩ := ProverAsm.Commit.X64.Finish.At2.tail_rt hA hm tailD
    have hrdi : reg st'.data .rdi = g 31 := hm.regs .rdi _ rdiD
    obtain ⟨d', pc'⟩ := st'
    simp only [Stop.Ok] at hpc
    subst hpc
    dsimp only at hdm hrsp' hret' hsv' hso' hrdi hm
    have hE' : RtE rt r.σ0 r.m0 r.cbl true [x] σ d'.dmem := by rw [hdm]; exact hE
    have hk0 : KeptRel (rtRel (RlsE r.σ0 r.cbl)) r.m0.dmem d'.dmem := hsv'.kept
    have hrsp0 : rspOf d' = rspOf r.m0 - BitVec.ofNat 64 0 := by rw [hrsp']; simp
    have hsc : ∀ a, scratch d' Sc a → scratchRet r.m0 S a := fun a h =>
      (scratch_sub' hpre (by omega) hrsp0 h).1
    obtain ⟨hinv, hla, hgs, hown, -, -, -, -, -, how, hnf, -⟩ := id hE'
    have hxl : x ∈ σ.live := (how.2 x (List.mem_singleton_self x)).2.1
    have hxm := hla.2.2 x hxl
    have hrt := rtPre_of hpre (Sc := Sc) (by omega) hinv hla hgs hown hk0 hrsp0
    refine (hF σ x.2 d' ⟨freePre_live hrt (by rw [show d'.regs.get64 .rdi = g 31 from hrdi]; exact hxl) fun i hi h =>
      live_off_stack hpre hnf hxl hi (scratch_sub (Sc := Sc) hpre (by omega) hrsp0 (show scratchRet _ _ (g 31 + _) by rw [← hrdi]; exact h)).1, by call_rule hm.df.trans hdf⟩).mono fun st'' ⟨hpc'', hrsp'', hfp, hdf''⟩ => ?_
    obtain ⟨σ', hE2, hpost⟩ := RtE.free hpre hE' hk0 hsc hrdi hfp
    have hG : ∀ a, InRange x.1 x.2 a → r.σ0.own a ∨ Unm r.m0 a ∨ InRegions r.cbl a := fun a h =>
      (owned_byte how (List.mem_singleton_self x) hxm.2.1 h).elim .inl fun h => .inr (.inl h)
    refine .inl ⟨hpc''.trans hret', by rw [hrsp'', hrsp'], post_of herr hE2 hdf''
      (saved_step hsv' hpost hown hG)
      (frame_call hpre (by omega) (frame_base hpre hS0 hA rfl rfl (by decide) (fun _ h => h) hso')
        hk0 hrsp' hpost hown hG)
      (fields_of hA rfl (fun _ hw => List.mem_append_right _ (List.mem_append_right _ hw))
        fun i hi => ?_)⟩
    rw [hpost.2.2.2.1 _ (safe_out_fp hown hG hsc hk0 (slot_safe hpre (by omega))), hdm]
    rfl

/-- **P9, `err`**: the slot's two words, the compiled program dropped, then `from_errD`. -/
theorem err_step (hD : CompiledDropSpec rt Sc) (hF : FreeSpec rt Sc) (hS : Sc + fsz ≤ S) :
    ErrStep rt S := by
  intro r hr g st hA
  obtain ⟨hp, hpre⟩ := hr
  obtain ⟨herr, hrin⟩ := hA.p
  have hS0 : fsz ≤ S := by omega
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wErr ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 hl => ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hrsp := rsp_call hA rfl hm rspErr
  have hk1 := hm.kept_ro hA.wf
  have hk0 := keptE (cbl := r.cbl) (hA.kept.trans hk1)
  have hsc : ∀ a, scratch st1.data Sc a → scratchRet r.m0 S a := fun a h =>
    (scratch_sub' hpre hS hrsp h).1
  obtain ⟨hdf1, σ, hE⟩ := RtIn.toE hpre (RtIn.leaf hpre hS0 hA rfl hrin hm (by decide) wrErr)
  have hE0 := hE
  obtain ⟨hinv, hla, hgs, hown, -, -, -, hcbl, -, -, -, -⟩ := hE0
  have hlive : ∀ b ∈ r.cbl, b ∈ σ.live := fun b hb => (hcbl b hb).mpr rfl
  have hPc : CompiledDropPre rt Sc σ r.cbs r.prog r.hints r.cbl st1.data :=
    dropPre_of hpre hS (rtPre_of hpre hS hinv hla hgs hown hk0 hrsp) hdf1 hrsp (by decide)
      (rdi_cp hA rfl hm rdiErr) (objs_kept hpre hS0 hA rfl rfl (by decide) hm wrErr)
      (dropJt_kept hpre hS0 hA rfl rfl (by decide) hm wrErr) hlive hown
  have hAw := err_widen hpre hS0 hA
  refine Eventually.bind (At2.call hAw hm hpc (hD σ r.cbs r.prog r.hints r.cbl) hPc rfl
    (σ := []) (res := []) (resM := []) (p := 11) (lim := limC) (clim := []) (cp := [])
    (Rc := fun a => σ.own a ∨ scratch st1.data Sc a ∨ InRegions r.cbl a ∨
      (st1.data.dmem.get? a).isNone)
    chkErr ?_) fun st2 h2 => from_errD hF hS ⟨hp, hpre⟩ h2
  intro st2 hq
  obtain ⟨hdf2, σ', hE', hpost⟩ := RtE.drop hpre hE hk0 hsc hq
  refine ⟨callEff_base hpre hS hAw rfl rfl rfl hm hrsp (fun a h => .inl h) hpost hown
      (fun a h => relE (hown a h)) (fun a h => h.imp_left .inl)
      (fun a h => .inl (.inr h)) (fun _ _ _ h => h),
    nofun, fresh2_none (by decide), nofun, nofun,
    fun a h => h.elim (fun h => .inl (covered_all (ex := []) (gC_gok [] [] [] _ _) covErr h))
      fun h => .inr (.inl h),
    herr, hdf2, σ', hE'⟩

/-- **From `errF`**: the tail call of the drop. -/
theorem from_errF (hD : CompiledDropSpec rt Sc) (hS : Sc + fsz ≤ S) {r : Run} (hr : r.Ok rt S)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 r.k r.m0 fsz (Out r.σ0 S r.m0) (Hp r.σ0 r.m0) errF (PErrF rt r) g st (rtRel r.σ0.own)) :
    Eventually (step1 Host.exe) (r.Done rt S) st := by
  obtain ⟨hp, hpre⟩ := hr
  obtain ⟨herr, hdf, σ, hE⟩ := hA.p
  have hS0 : fsz ≤ S := by omega
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wErrF ⟨trivial, trivial⟩ ?_
  refine ⟨fun st' hl => ?_, trivial⟩
  obtain ⟨hm, -, hpc⟩ := hl
  have hdm := dmem_eq hm hA.wf wrF
  obtain ⟨hrsp', hret', hsv', hso'⟩ := ProverAsm.Commit.X64.Finish.At2.tail_rt hA hm tailF
  have hrdi := rdi_cp hA rfl hm rdiF
  have hobj := objs_kept hpre hS0 hA rfl rfl (by decide) hm wrF
  have hjt := dropJt_kept hpre hS0 hA rfl rfl (by decide) hm wrF
  obtain ⟨d', pc'⟩ := st'
  simp only [Stop.Ok] at hpc
  subst hpc
  dsimp only at hdm hrsp' hret' hsv' hso' hrdi hm hobj hjt
  have hE' : RtE rt r.σ0 r.m0 r.cbl false [] σ d'.dmem := by rw [hdm]; exact hE
  have hsvE : SavedRel (rtRel (RlsE r.σ0 r.cbl)) r.m0 d' := .of hsv'.regs (keptE hsv'.kept)
  have hk0 := hsvE.kept
  have hrsp0 : rspOf d' = rspOf r.m0 - BitVec.ofNat 64 0 := by rw [hrsp']; simp
  have hsc : ∀ a, scratch d' Sc a → scratchRet r.m0 S a := fun a h =>
    (scratch_sub' hpre (by omega) hrsp0 h).1
  have hE0 := hE'
  obtain ⟨hinv, hla, hgs, hown, -, -, -, hcbl, -, -, -, -⟩ := hE0
  have hlive : ∀ b ∈ r.cbl, b ∈ σ.live := fun b hb => (hcbl b hb).mpr rfl
  have hPc : CompiledDropPre rt Sc σ r.cbs r.prog r.hints r.cbl d' :=
    dropPre_of hpre (o := 0) (by omega) (rtPre_of hpre (by omega) hinv hla hgs hown hk0 hrsp0)
      (hm.df.trans hdf) hrsp0 (by decide) hrdi hobj hjt hlive hown
  refine (hD σ r.cbs r.prog r.hints r.cbl d' hPc).mono fun st'' ⟨hpc'', hrsp'', hq⟩ => ?_
  obtain ⟨hdf'', σ', hE2, hpost⟩ := RtE.drop hpre hE' hk0 hsc hq
  have hG : ∀ a, InRegions r.cbl a → r.σ0.own a ∨ Unm r.m0 a ∨ InRegions r.cbl a :=
    fun _ h => .inr (.inr h)
  refine .inl ⟨hpc''.trans hret', by rw [hrsp'', hrsp'], post_of herr hE2 hdf''
    (saved_step hsvE hpost hown hG)
    (frame_call hpre (by omega) (frame_base hpre hS0 hA rfl rfl (by decide)
      (fun _ h => .inl h) hso') hk0 hrsp' hpost hown hG)
    (fields_of hA rfl (fun _ hw => List.mem_append_right _ hw) fun i hi => ?_)⟩
  rw [hpost.2.2.2.1 _ (safe_out_fp hown hG hsc hk0 (slot_safe hpre (by omega))), hdm]
  rfl

/-- **P9, `err87`**: the slot's two words, `free` of the stacked buffer, then `from_errF`. -/
theorem err87_step (hD : CompiledDropSpec rt Sc) (hF : FreeSpec rt Sc) (hS : Sc + fsz ≤ S) :
    Err87Step rt S := by
  intro r hr g st hA
  obtain ⟨hp, hpre⟩ := hr
  obtain ⟨hbad, henc, hrin⟩ := hA.p
  have hS0 : fsz ≤ S := by omega
  refine At2.walk hp hA (cuts := cuts) (jt := jt) wErr87 ⟨trivial, rfl, trivial⟩ ?_
  refine ⟨fun st1 hl => ?_, fun st1 ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- the capacity `16 n`, `0 < n < 2^57`, is not `0`
    exfalso
    have h36 := cap_true hl.2.1.1
    obtain ⟨hn0, hn1, -, -, -, h36', -⟩ := henc
    have hlt : 16 * r.prog.length < 2 ^ 64 :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hn1 (by decide)) (by decide)
    have h0 : (BitVec.ofNat 64 (16 * r.prog.length)).toNat = 0 := by rw [← h36', h36]; rfl
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at h0
    clear hlt hn1
    omega
  have hrsp := rsp_call hA rfl hm rsp87
  have hk1 := hm.kept_ro hA.wf
  have hk0 := keptE (cbl := r.cbl) (hA.kept.trans hk1)
  have hsc : ∀ a, scratch st1.data Sc a → scratchRet r.m0 S a := fun a h =>
    (scratch_sub' hpre hS hrsp h).1
  let x : HeapBlock := (g 31, 128 * r.prog.length)
  obtain ⟨hdf1, σ, hE⟩ := RtIn.toE hpre (RtIn.leaf hpre hS0 hA rfl hrin hm (by decide) wr87)
  have hE0 := hE
  obtain ⟨hinv, hla, hgs, hown, -, -, -, hcbl, -, how, hnf, -⟩ := hE0
  have hxl : x ∈ σ.live := (how.2 x (List.mem_singleton_self x)).2.1
  have hxm := hla.2.2 x hxl
  have hrdi : reg st1.data .rdi = g 31 := hm.regs .rdi _ rdi87
  have hcb : ∀ a, InRegions r.cbl a → ¬σ.own a := fun a ⟨b, hb, hin⟩ ho => by
    have hbl := (hcbl b hb).mpr rfl
    have hnw := (hla.2.2 b hbl).2.1
    unfold NoWrap at hnw
    rw [inRange_iff hnw] at hin
    obtain ⟨i, hi, rfl⟩ := addr_of_range (b := b.1) (a := a) (n := b.2) hin.1 hin.2
    exact hla.1 b hbl i hi ho
  have hG : ∀ a, InRange x.1 x.2 a → r.σ0.own a ∨ Unm r.m0 a := fun a h =>
    owned_byte how (List.mem_singleton_self x) hxm.2.1 h
  refine Eventually.bind (At2.call hA hm hpc (hF σ x.2)
    ⟨freePre_live (rtPre_of hpre hS hinv hla hgs hown hk0 hrsp)
      (by rw [show st1.data.regs.get64 .rdi = g 31 from hrdi]; exact hxl) fun i hi h =>
        live_off_stack hpre hnf hxl hi (scratch_sub hpre hS hrsp (show scratchRet _ _ (g 31 + _) by rw [← hrdi]; exact h)).1, by call_rule hdf1⟩ rfl
    (σ := []) (res := []) (resM := []) (p := 11) (lim := limC) (clim := []) (cp := [])
    (Rc := fun a => σ.own a ∨ scratch st1.data Sc a ∨ InRange x.1 x.2 a ∨
      (st1.data.dmem.get? a).isNone)
    chk87 ?_) fun st2 h2 => from_errF hD hS ⟨hp, hpre⟩ h2
  intro st2 ⟨hfp, hdf2⟩
  obtain ⟨σ', hE', hpost⟩ := RtE.free hpre hE hk0 hsc hrdi hfp
  refine ⟨callEff_base hpre hS hA rfl rfl rfl hm hrsp (fun _ h => h) hpost hown
      (fun a ho => (hown a ho).elim .inl fun h => h.elim .inr fun h => absurd ho (hcb a h))
      (fun a h => .inl h) hG
      (fun a ho hu _ h => (hG a h).elim ho hu),
    nofun, fresh2_none (by decide), nofun, nofun,
    fun a h => h.elim (fun h => .inl (covered_all (ex := []) (gC_gok [] [] [] _ _) cov87 h))
      fun h => .inr (.inl h),
    programNewE_error hbad, hdf2, σ', hE'⟩

end

end

#guard_axioms err_step
#guard_axioms err87_step

end ProverX64V3Clmul.Shim.ProgramNew.Err
