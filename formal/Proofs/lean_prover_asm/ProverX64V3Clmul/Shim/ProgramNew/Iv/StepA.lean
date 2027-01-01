module

public import ProverX64V3Clmul.Shim.ProgramNew.Iv.Inv
public import ProverX64V3Clmul.Shim.ProgramNew.StopFail
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Runtime.X64.CallRule
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.ProgramNew.Iv.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Isa.ProgramNew

/-!
# `Program::new`'s IV phase: the IV's input block

From `iv`, `__rust_alloc(9 + 128 n, 1)` (`iv_a1`); at `a1`, a null block ends at
`raw_vec::handle_error`, a block is `bk`'s born region (`a1_bk`).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Iv

open ProverAsm.Commit.X64 (toNat_sub_ofNat)

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Shim.ProgramNew ProverX64V3Clmul.Isa.ProgramNew

set_option Elab.async false

@[expose] public section

sym_walk wIv := run ProverX64V3Clmul.Isa.ProgramNew.code [] ivCuts iv.i iv.S

sym_walk wA1 := run ProverX64V3Clmul.Isa.ProgramNew.code [] ivCuts a1.i a1.S

/-- The first allocation's edge: RBX `9 + 128 n`. -/
def σA1 : List (Nat × Sym) := [(74, .bin .add .W64 (.var 55) (.lit 9))]

/-- `9 + 128 n` from ghost `55`. -/
theorem nine_add {x : BitVec 64} {n : Nat} (hx : x = BitVec.ofNat 64 (128 * n)) :
    BinOp.apply .add .W64 x (BitVec.ofNat 64 9) = BitVec.ofNat 64 (9 + 128 * n) := by
  rw [add64, hx, ← BitVec.ofNat_add, Nat.add_comm]

section
variable [Host] {rt : Runtime} {S Sc : Nat} {r : Run}

/-- `PIv`'s common facts. -/
theorem ivG_of_pIv {g : Nat → BitVec 64} {d : MachineData} (h : PIv rt r g d) : IvG r g d := by
  obtain ⟨hok, ⟨hn0, hn57, hal, h30, -, h36, hmul, -⟩, -, hw⟩ := h
  exact ⟨hok, hn0, hn57, h30, h36, hmul 0 (by decide) (by decide),
    hmul 15 (by decide) (by decide), hw, hal⟩

/-- **From `iv`, the first allocation**: at `a1`, the block null or held. -/
theorem iv_a1 (hp : Placed ProverX64V3Clmul.Isa.ProgramNew.code r.k) (hra : RustAllocSpec rt Sc)
    (hS : Sc + fsz ≤ S) (hr : r.Ok rt S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : r.At S iv (PIv rt r) g st) :
    Eventually (step1 Host.exe) (fun st' => ∃ g', r.At S a1 (PA1 rt r) g' st') st := by
  have hpre := hr.2
  have hfsz : fsz = 544 := rfl
  have hG := ivG_of_pIv hA.p
  obtain ⟨hrtin, -⟩ := hA.p.2.2
  have hn57 := hG.2.2.1
  obtain ⟨hdf0, σ1, hB⟩ := hrtin
  refine At2.walk hp hA (cuts := ivCuts) (jt := []) wIv ⟨rfl, trivial⟩ ?_
  refine ⟨fun st1 ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hk1 : Kept st.data.dmem st1.data.dmem := hm.kept_ro hA.wf
  have hk0 : KeptRel (rtRel r.σ0.own) r.m0.dmem st1.data.dmem := hA.kept.trans hk1
  have hrsp := rsp_call hA (by decide) hm (by decide +kernel)
  have hso1 := hm.sameOutside_within hA.wf (lim := [(0, 0, 8)]) (by decide +kernel)
  have hstk : ∀ a, InLim (iv.envAt r.k g st.data) [(0, 0, 8)] a → scratchRet r.m0 S a :=
    fun a ha => lim_stack hpre (by omega) hA (by decide) (by decide) ha
  have hB1 : RtB True rt r.σ0 r.m0 [sb r g] σ1 st1.data :=
    RtB.write hpre hB hso1 hk1 (ws := []) (fun a ha => .inl (hstk a ha)) (by simp)
  have hsb : sb r g ∈ σ1.live := (hB.2.2.2.2.1.2 _ (List.mem_singleton_self _)).2.1
  have hG1 : IvG r g st1.data :=
    hG.frame (live_kept_write hpre hB.2.2.2.2.2.1 hsb hso1 hstk)
  have hrdi : reg st1.data .rdi = BitVec.ofNat 64 (9 + 128 * r.prog.length) :=
    (hm.regs .rdi (.bin .add .W64 (.var 55) (.lit 9)) rfl).trans (nine_add hG.2.2.2.2.2.2.1)
  have hN : (reg st1.data .rdi).toNat = 9 + 128 * r.prog.length := by
    rw [hrdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hPc : RtPre rt Sc σ1 st1.data ∧ 0 < (reg st1.data .rdi).toNat ∧
      PowTwo (reg st1.data .rsi).toNat ∧ CallRule st1.data :=
    ⟨rtPre_call hpre hS hB1.1 hk0 hrsp, by omega,
      ⟨0, by rw [show reg st1.data .rsi = BitVec.ofNat 64 1 from hm.regs .rsi (.lit 1) rfl]; rfl⟩,
      .of_sub hpre.2.2.1 hrsp (by decide) (hm.df.trans hdf0)⟩
  refine Eventually.mono (At2.call (B := a1) (P' := PA1 rt r) (H' := Hp r.σ0 r.m0) hA hm hpc
    (hra σ1) hPc rfl (σ := σA1) (res := [(.rax, 73)]) (resM := []) (p := 11) (lim := [(0, 0, 8)])
    (clim := []) (cp := [])
    (Rc := fun a => σ1.own a ∨ scratch st1.data Sc a ∨ False ∨ (st1.data.dmem.get? a).isNone)
    (by decide +kernel) ?_) fun st2 h => ⟨_, h⟩
  rintro st2 ⟨⟨σ2, hal⟩, hdf2⟩
  have hpost := hal.1
  let g' := gC σA1 [(.rax, 73)] [] (iv.envAt r.k g st.data) st2.data
  have e31 : g' 31 = g 31 := rfl
  have e73 : g' 73 = reg st2.data .rax := rfl
  have e74 : g' 74 = BitVec.ofNat 64 (9 + 128 * r.prog.length) := nine_add hG.2.2.2.2.2.2.1
  have hG2 : IvG r g' st2.data :=
    (hG1.frame (live_kept_post hpre hS hB1.1 hB1.2.2.2.2.2.1 hrsp hpost hsb fun _ _ h => h)).ghosts
      (by simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
          exact ⟨rfl, rfl, rfl, rfl, rfl⟩)
  refine ⟨rt_callEff hpre hS hA (by decide) (by decide) hm hrsp hB1.1 hpost.toFree (fun _ h => h.elim),
    (fun c hc => by cases hc), fresh2_none (by decide), (fun q hq => by cases hq),
    (fun q hq => by cases hq),
    fun a h => h.elim (fun h => .inl (covered_all (ex := exOf [(.rax, 73)] []) (gC_gok _ _ _ _ _)
      (by decide +kernel) h)) (fun h => .inr (.inl h)), hG2, e74, ?_⟩
  rcases hal.2.1 with ⟨h0, hl, hrf⟩ | ⟨h0, hH, -, hl⟩
  · exact .inl ⟨e73.trans h0, ⟨hdf2, σ2, RtB.null hpre hS hB1 hk0 hrsp hpost hl hal.2.2⟩, hrf⟩
  · rw [hN] at hH hl
    exact .inr ⟨h0, hdf2, σ2,
      (RtB.alloc hpre hS hB1 hk0 hrsp hpost hH (by omega) hl hal.2.2).1⟩

/-- **At `a1`**: a null block ends at `raw_vec::handle_error`; a block is `bk`'s born region. -/
theorem a1_bk (hp : Placed ProverX64V3Clmul.Isa.ProgramNew.code r.k) (hS : fsz ≤ S)
    (hr : r.Ok rt S) {g : Nat → BitVec 64} {st : MachineState} (hA : r.At S a1 (PA1 rt r) g st) :
    Eventually (step1 Host.exe) (fun st' => PnStop st' ∨ ∃ g', r.At S bk (PBk rt r) g' st') st := by
  have hpre := hr.2
  have hfsz : fsz = 544 := rfl
  obtain ⟨hG, h74, hcase⟩ := hA.p
  refine At2.walk hp hA (cuts := ivCuts) (jt := []) wA1 ⟨trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · exact (herr_fail hp hA (region0 (by decide)) (by decide) hm rfl (lit_ne hm (n := 1) (by decide +kernel) (by decide)) hpc (hcase.elim (·.2.2) fun h => absurd (by simpa [SBool.eval, Sym.eval, eq64, and64] using hc.1 : g 73 = 0) h.1)).mono
      fun _ h => .inl (.of_fail h)
  · have hc1 : (BinOp.apply .and .W64 (g 73) (g 73) == 0#64) = false := by
      have := hc.1; simpa [SBool.eval, Sym.eval, eq64] using this
    have h0 : g 73 ≠ 0#64 := by simpa [and64] using hc1
    obtain ⟨-, hrtin⟩ := hcase.resolve_left fun h => h0 h.1
    obtain ⟨hdf, σ, hB⟩ := hrtin
    have hso := leaf_same hA hm (by decide +kernel)
    have hk : Kept st.data.dmem st'.data.dmem := hm.kept_ro hA.wf
    have hB' : RtB True rt r.σ0 r.m0 [sb r g, ib r g] σ st'.data :=
      RtB.write hpre hB hso hk (ws := []) (fun _ h => h.elim) (by simp)
    have hib : ib r g ∈ σ.live := (hB.2.2.2.2.1.2 _ (by simp)).2.1
    obtain ⟨hmap, hnw, -⟩ := hB'.1.2.1.1.2.2 _ hib
    have hfr := (hB.2.2.2.2.1.2 _ (show ib r g ∈ [sb r g, ib r g] by simp)).2.2
    dsimp only [ib] at hmap hnw hfr
    have hgo : gOf [] (a1.envAt r.k g st.data) = g := rfl
    refine .done _ (.inr ⟨_, hA.next (B := bk) hm hpc (σ := []) (p := 11) (lim := [])
      (by decide +kernel) ?_ (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl)
        (by decide +kernel) h)) .inr) ?_⟩)
    · rw [hgo]
      exact fresh_blk hpre hS hA (by decide) (by decide) rfl (by decide) rfl
        (fun i hi => hmap i (by omega)) (by unfold NoWrap at hnw ⊢; omega)
        (fun i hi => hfr i (by omega)) (by decide)
    · rw [hgo]
      exact ⟨hG.frame fun i _ => hso _ id, h74, h0, ⟨hm.df.trans hdf, σ, hB'⟩⟩

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Iv
