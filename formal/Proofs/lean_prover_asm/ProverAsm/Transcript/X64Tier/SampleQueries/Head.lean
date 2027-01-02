module

public import ProverAsm.Transcript.X64Tier.SampleQueries.Checks
public import ProverAsm.Transcript.X64Tier.SampleQueries.Facts
public import Elf.X64.Sym.Cfg.Div
import Elf.X64.Sym.ReplaceLow

/-!
# `sample_queries_ordered` before its loops

- `at_entry`: the caller's state is at the entry cut, with `divb`'s result as ghost 41.
- `edgeE`: `tzcnt`, `divb`, the size checks and `malloc(8 count)`. A division by zero, a capacity overflow and a zero
  size are dead by `CallPre`.
- `edgeM`: a null block is `handle_error`, a failed allocation; else the outer head, with no position out.
-/

namespace ProverAsm.Transcript.X64Tier.SampleQueries

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime
open ProverAsm.Statement.Commit (UsizeAt)
open ProverAsm.Statement.Transcript ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Whir.WhirSampleQueriesOrdered
open LeanVM.Protocol.Compile LeanVM.Parameters LeanVM.Semantics

set_option Elab.async false

@[expose] public section

/-- RAX after `divb`: `192 / D` in AL. -/
def divR (D : Nat) : BitVec 64 := divbRax 192#64 (low .W8 (BitVec.ofNat 64 D))

/-- The entry's ghosts, `divb`'s result as ghost 41. -/
def g0 (D : Nat) (m0 : MachineData) [Kraken.Labels] : Nat → BitVec 64 := setG (entryG m0 frameSize labs) 41 (divR D)

/-- At the entry. -/
def PE [Host] (D : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  NewVec.Labs g ∧ g 41 = divR D ∧ d = m0

/-- After `malloc`: the block as ghost 21. -/
def PM [Host] (rt : Runtime) (Sm N : Nat) (σ : RtState) (sp : Sponge) (D : Nat) (m0 : MachineData)
    (g : Nat → BitVec 64) (d : MachineData) : Prop :=
  NewVec.Labs g ∧ MalQ rt Sm N σ m0 (g 21) d ∧ g 41 = divR D ∧ g 42 = BitVec.ofNat 64 D ∧ FsAt d.dmem (reg m0 .rsi) sp

end

public section

section
variable [Host] {k : Nat} {rt : Runtime} {Sm N D : Nat} {σ : RtState} {sp : Sponge} {pf : List UInt8}
  {os : List (List UInt8)} {ph : PsHeap} {m0 : MachineData}

/-- **The entry**: the caller's state at the function's address is at the entry cut. -/
theorem at_entry (h : CallPre rt N σ sp pf os ph D m0) (hN : frameSize ≤ N) :
    At2 k m0 frameSize (OutQ N σ m0) NoH entryC (PE D m0) (g0 D m0) ⟨m0, Host.addrOf k⟩ (rtRel σ.own) := by
  obtain ⟨e, he⟩ : ∃ e, e = entryG m0 frameSize labs := ⟨_, rfl⟩
  have hlow : ∀ {j : Nat}, j < 18 → e j = fixedG m0 frameSize j := fun hj ↦ by rw [he]; exact entryG_low hj
  have hlab : NewVec.Labs e := by
    show e 18 = _
    rw [he]
    unfold entryG
    rw [dite_eq_left ⟨by decide, by decide⟩]
    rfl
  have hnums := h.base.nums
  obtain ⟨F, hF⟩ : ∃ F, F = rspOf m0 - BitVec.ofNat 64 frameSize := ⟨_, rfl⟩
  have hfb : e 17 = F := by rw [hlow (by decide), hF]; rfl
  have h17 : e 17 + BitVec.ofNat 64 frameSize = rspOf m0 := by
    rw [hfb, hF]; exact BitVec.sub_add_cancel _ _
  have hdi : e Reg64.rdi.idx = reg m0 .rdi := (hlow (by decide)).trans (fixedG_reg m0 frameSize .rdi)
  have hsi : e Reg64.rsi.idx = reg m0 .rsi := (hlow (by decide)).trans (fixedG_reg m0 frameSize .rsi)
  have hreg : (entryC.envAt k e m0).regions = [(F, 184), (reg m0 .rdi, 24), (reg m0 .rsi, 240),
      (gotAddr "malloc", 8)] := by
    rw [show (entryC.envAt k e m0).regions = _ from regions_base (c := entryC.toCut) rfl, hfb, hdi, hsi, hlab]
  have hFN : F.toNat = (rspOf m0).toNat - frameSize := by rw [hF]; exact h.base.frame_toNat hN
  have hs := h.base.stack_toNat
  have hr8 := hnums.r8
  have hNr := hnums.hN
  have hon := hnums.outNw
  have hpn := hnums.psNw
  have hF0 : F.toNat + 184 = (rspOf m0).toNat + 8 := by simp only [frameSize] at hFN hN; omega
  have hFnw : NoWrap F 184 := by unfold NoWrap; omega
  have hm : "malloc" ∈ runtimeSyms := by simp [runtimeSyms]
  have hgs := h.base.rtPre.2.2.2.2.1.1 "malloc" hm
  have hgo := h.base.rtPre.2.2.2.2.2
  have hfg : Apart F 184 (gotAddr "malloc") 8 :=
    SampleVec.apart_of_notIn (by decide) (by decide) hFnw fun i hi hin ↦
      hgo "malloc" hm i hi (by
        unfold scratchRet
        rw [inRange_iff hFnw] at hin
        rw [inRange_iff (by rw [hs]; omega), hs]
        simp only [frameSize] at hN
        omega)
  have hog : Apart (reg m0 .rdi) 24 (gotAddr "malloc") 8 :=
    SampleVec.apart_of_notIn (by decide) (by decide) hon (h.base.gotOut "malloc" hm)
  have hpg : Apart (reg m0 .rsi) 240 (gotAddr "malloc") 8 :=
    SampleVec.apart_of_notIn (by decide) (by decide) (by unfold NoWrap; omega)
      fun i hi hin ↦ h.base.gotPs "malloc" hm i hi (InRange.mono hin (by decide))
  have hb3 : (entryC.envAt k e m0).base 3 = gotAddr "malloc" := by simp [Env.base, hreg]
  have hent : At2 k m0 frameSize (OutQ N σ m0) NoH entryC (fun g d ↦ NewVec.Labs g ∧ d = m0) e
      ⟨m0, Host.addrOf k⟩ (rtRel σ.own) := by
    subst he
    refine At2.toRel (At2.entry2 (Env.wf_of_ro ?_ fun r r' b b' n n' hro hne h1 h2 ↦ ?_) (fun w hw i hi ↦ ?_)
      (base_out h hN (c := entryC.toCut) rfl hlab h17 hdi hsi) ⟨hlab, rfl⟩)
    · show AllOf _ (entryC.envAt k _ m0).regions
      rw [hreg]
      exact ⟨⟨by rw [hF]; exact (ProverX64V3Clmul.Runtime.StackOk.mono h.base.stackOk hN).2.2, hFnw⟩,
        ⟨h.base.outMap, hon⟩, ⟨FsAt.mapped h.base.ps.1, by unfold NoWrap; dsimp only; omega⟩,
        ⟨hgs.1.1, hgs.2.1⟩, trivial⟩
    · change (entryC.envAt k _ m0).regions[r]? = some (b, n) at h1
      change (entryC.envAt k _ m0).regions[r']? = some (b', n') at h2
      rw [hreg] at h1 h2
      have hro' : r ∉ [3] := hro
      have hFN' : F.toNat + 176 = (rspOf m0).toNat := by omega
      have a01 : Apart F 184 (reg m0 .rdi) 24 := by unfold Apart; have := hnums.out; omega
      have a02 : Apart F 184 (reg m0 .rsi) 240 := by unfold Apart; have := hnums.ps; omega
      have a12 : Apart (reg m0 .rdi) 24 (reg m0 .rsi) 240 := by unfold Apart; have := hnums.outPs; omega
      have hr : r < 3 := by
        have : r < 4 := by
          by_contra hc
          rw [List.getElem?_eq_none (by simp; omega)] at h1
          cases h1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hro'
        omega
      have hr' : r' < 4 := by
        by_contra hc
        rw [List.getElem?_eq_none (by simp; omega)] at h2
        cases h2
      interval_cases r <;> interval_cases r' <;>
        simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq,
          Prod.mk.injEq] at h1 h2 <;>
        obtain ⟨rfl, rfl⟩ := h1 <;> obtain ⟨rfl, rfl⟩ := h2 <;>
        first
        | exact absurd rfl hne
        | exact a01
        | exact a02
        | exact a12
        | exact hfg
        | exact hog
        | exact hpg
        | exact ProverAsm.Commit.X64.Apart.symm a01
        | exact ProverAsm.Commit.X64.Apart.symm a02
        | exact ProverAsm.Commit.X64.Apart.symm a12
    · simp only [gotWords, List.mapIdx_cons, List.mapIdx_nil, List.mem_singleton] at hw
      subst hw
      simp only at hi
      show m0.dmem.get? ((entryC.envAt k _ m0).base 3 + BitVec.ofNat 64 (0 + i)) =
        some (byteOf (Kraken.Labels.label! "malloc").toBitVec i)
      rw [hb3, Nat.zero_add, SampleVec.get?_of_wordAt hgs.1 hi, byteOf, Nat.pow_mul]
  have hup := hent.update (j := 41) (x := divR D) (by decide) (by decide) entry_free (fun _ ↦ Iff.rfl)
    ⟨(setG_ne (by decide)).trans hlab, rfl⟩
  unfold g0
  rw [← he]
  exact { hup with p := ⟨hup.p.1, setG_eq, rfl⟩ }

omit [Host] in
/-- `movb $-64, %al`, `movzbl %al, %eax`. -/
theorem al_apply (x : BitVec 64) :
    UnOp.apply (.zext .W8) .W32 (BinOp.apply .merge .W8 x (BitVec.ofNat 64 192)) = 192#64 := by
  have h : low .W8 (x.replaceLow (low .W8 (BitVec.ofNat 64 192))) = low .W8 (BitVec.ofNat 64 192) :=
    setWidth_replaceLow _ _
  simp only [UnOp.apply, BinOp.apply, h]
  decide

omit [Host] in
/-- A `count` below `2^60` passes the size checks. -/
theorem cap_ok {x : BitVec 64} (h : x.toNat < 2 ^ 60) :
    BinOp.apply .shr .W64 x (BitVec.ofNat 64 61) = 0#64 ∧
      CmpOp.apply .ult .W64 (BinOp.apply .mul .W64 x (BitVec.ofNat 64 8)) (BitVec.ofNat 64 9223372036854775801) =
        true ∧ (BinOp.apply .mul .W64 x (BitVec.ofNat 64 8)).toNat = 8 * x.toNat := by
  have hm : (BinOp.apply .mul .W64 x (BitVec.ofNat 64 8)).toNat = 8 * x.toNat := by
    simp only [BinOp.apply, low_W64, ext_W64]
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat]
    omega
  refine ⟨?_, ?_, hm⟩
  · rw [Lin.shr_apply _ (by decide)]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt (by omega)]
    rfl
  · simp only [CmpOp.apply, low_W64, BitVec.ult, decide_eq_true_eq]
    rw [hm]
    change 8 * x.toNat < 9223372036854775801
    omega

omit [Host] in
theorem and_self_W64 (x : BitVec 64) : BinOp.apply .and .W64 x x = x := by
  simp only [BinOp.apply, low_W64, ext_W64, BitVec.and_self]

/-- **From the entry to `malloc`'s return**, `8 count` bytes asked for. -/
theorem edgeE (h : CallPre rt N σ sp pf os ph D m0) (hSm : Sm + frameSize ≤ N) (hp : Placed code k)
    (hmal : MallocSpec rt Sm) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ g', At2 k m0 frameSize (OutQ N σ m0) NoH mC (PM rt Sm N σ sp D m0) g' st' (rtRel σ.own))
      ⟨m0, Host.addrOf k⟩ := by
  have hN : frameSize ≤ N := by omega
  have hd1 := h.d1
  have hd64 := h.d64
  have hA := at_entry (k := k) h hN
  obtain ⟨g, hg⟩ : ∃ g, g = g0 D m0 := ⟨_, rfl⟩
  rw [← hg] at hA
  obtain ⟨hlab, h41, -⟩ := hA.p
  obtain ⟨env, henv⟩ : ∃ env, env = entryC.envAt k g m0 := ⟨_, rfl⟩
  have hwf : env.WFRo := by rw [henv]; exact hA.wf
  have hvars : env.vars = g := by rw [henv]; rfl
  have hret : env.ret = (Host.addrOf (k + 33)).toBitVec := by rw [henv]; rfl
  have h2 : g 2 = reg m0 .rcx := hA.fixed.regs .rcx
  have h3 : g 3 = BitVec.ofNat 64 (2 ^ D) := (hA.fixed.regs .rdx).trans h.len
  have hz : UnOp.apply .ctz .W64 (g 3) = BitVec.ofNat 64 D := by rw [h3]; exact ctz_two_pow D hd64
  have hreg : (entryC.envAt k g m0).regions = _ := regions_base (c := entryC.toCut) rfl
  rw [← henv] at hreg
  obtain ⟨c61, clt, c8⟩ := cap_ok (x := g 2) (by rw [h2]; exact h.n60)
  have hn : (g 2).toNat = nOf m0 := by rw [h2]
  have hn1 := h.n1
  have hdi : g Reg64.rdi.idx = reg m0 .rdi := hA.fixed.regs .rdi
  have hsi : g Reg64.rsi.idx = reg m0 .rsi := hA.fixed.regs .rsi
  refine At2.walk hp hA wA ⟨trivial, trivial⟩ ⟨fun st1 ⟨hm1, _, hpc1⟩ ↦ ?_, trivial⟩
  obtain ⟨d1, pc1⟩ := st1
  change pc1 = Host.addrOf (k + 9) at hpc1
  subst hpc1
  change Match (entryC.envAt k g m0) _ _ at hm1
  rw [← henv] at hm1
  refine Eventually.bind (step_tzcnt (placed_infix hp code9) hm1 ok_wA) fun s2 ⟨hpc2, hm2⟩ ↦ ?_
  refine walk_then hp wB hwf ⟨trivial, trivial, trivial⟩ hpc2 hm2
    ⟨fun st3 ⟨_, hc3, _⟩ ↦ ?_, fun st3 ⟨hm3, _, hpc3⟩ ↦ ?_, trivial⟩
  · -- `block_len`'s trailing zeros are `D > 0`.
    exfalso
    have hc := hc3.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, low_W64, hvars, beq_iff_eq] at hc
    rw [show g 3 = g 3 from rfl, hz] at hc
    have := congrArg BitVec.toNat hc
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
    omega
  obtain ⟨d3, pc3⟩ := st3
  change pc3 = Host.addrOf (k + 14) at hpc3
  subst hpc3
  have hrax : d3.regs.get64 .rax = 192#64 := (hm3.regs .rax _ wB_rax).trans (al_apply _)
  have hr12 : d3.regs.get64 .r12 = BitVec.ofNat 64 D := by
    rw [hm3.regs .r12 _ ok_wB]
    simp only [Sym.eval, hvars]
    exact hz
  obtain ⟨hb0, hbq⟩ := divb_ok D hd64 hd1
  refine Eventually.bind (step_divb_var (r := .r12) (i := 41) (placed_infix hp code14) hm3
    (by rw [hr12]; exact fun he ↦ hb0 (by rw [he]; rfl)) (by rw [hr12, hrax]; exact hbq)
    (by rw [hvars, h41, hr12, hrax]; rfl)) fun s4 ⟨hpc4, hm4⟩ ↦ ?_
  refine walk_then hp wC hwf ⟨trivial, hret, trivial, trivial⟩ hpc4 hm4
    ⟨fun st' ⟨_, hc, _⟩ ↦ ?_, fun st' ⟨hm, _, hpc⟩ ↦ ?_, fun st' ⟨_, hc, _⟩ ↦ ?_, trivial⟩
  · -- `8 count = 0`: dead, as `0 < count < 2^60`.
    exfalso
    have hc1 := hc.1
    simp only [SBool.eval, Sym.eval, hvars] at hc1
    rw [and_self_W64] at hc1
    simp only [CmpOp.apply, low_W64, beq_iff_eq] at hc1
    have := congrArg BitVec.toNat hc1
    rw [c8, hn, BitVec.toNat_ofNat] at this
    unfold nOf at this
    omega
  · -- `malloc(8 count)` through its GOT slot.
    have hrdi : reg st'.data .rdi = BitVec.ofNat 64 (8 * nOf m0) := by
      show st'.data.regs.get64 .rdi = _
      rw [hm.regs .rdi _ ok_wC.2.2.2.1]
      apply BitVec.eq_of_toNat_eq
      simp only [nS, Sym.eval, hvars]
      rw [show g Reg64.rcx.idx = g 2 from rfl, c8, hn,
        BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := h.n60; unfold nOf; omega)]
    have h8 : (reg st'.data .rdi).toNat = 8 * nOf m0 := by
      rw [hrdi, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := h.n60; unfold nOf; omega)]
    have hb0 : env.regions[0]? = some (g 17, 184) := by rw [hreg]; rfl
    have hrsp : rspOf st'.data = rspOf m0 - BitVec.ofNat 64 frameSize := by
      rw [show rspOf st'.data = _ from (hm.regs .rsp (.ptr 0 0) ok_wC.2.2.2.2).trans (eval_ptr (sz := 184) hb0 0),
        frame_eq hA.fixed.base]
      exact BitVec.add_zero _
    have hF : ∀ a, InLim env lim0 a → NewVec.Frame frameSize m0 a := fun a ha ↦ by
      obtain ⟨q, hq, b, sz, hb, ha1, ha2⟩ := ha
      simp only [lim0, List.mem_singleton] at hq
      subst hq
      rw [hb0] at hb
      cases hb
      have := (g 17).isLt
      have hf := h.base.frame_toNat hN
      have := h.base.nums.r8
      unfold NewVec.Frame
      rw [frame_eq hA.fixed.base] at hf ⊢
      simp only [frameSize] at hf hN ⊢
      rw [inRange_iff (by omega)]
      simp only at ha1 ha2
      omega
    have hm0 : env.mem0 = m0.dmem := by rw [henv]; rfl
    have hk1 : KeptRel (rtRel σ.own) m0.dmem st'.data.dmem := by
      rw [← hm0]
      exact Kept.toRel (hm.kept_ro hwf)
    have hso1 : SameOutside m0.dmem st'.data.dmem (NewVec.Frame frameSize m0) := by
      rw [← hm0]
      exact (hm.sameOutside_within hwf ok_wC.2.1).mono hF
    have hdf' : st'.data.df = false := by rw [hm.df, henv]; exact h.base.df
    have hrt : RtPre rt ((N - frameSize) + frameSize) σ m0 := by
      rw [Nat.sub_add_cancel hN]; exact h.base.rtPre
    have hPc : RtPre rt Sm σ st'.data ∧ 0 < (reg st'.data .rdi).toNat ∧ CallRule st'.data :=
      ⟨SampleVec.RtPre.mono (ProverX64V3Clmul.Runtime.RtPre.of_push_rt (j := frameSize) hrt hrsp hk1 hso1)
        (by omega), by rw [h8]; unfold nOf; omega,
        ProverAsm.Runtime.CallRule.of_sub h.base.rsp16 hrsp (by decide) hdf'⟩
    have hsc : ∀ a, scratch st'.data Sm a → OutQ N σ m0 a := fun a h' ↦
      .inr (NewVec.scratch_below hrsp hSm h.base.nums.hN h')
    subst henv
    refine Eventually.mono (At2.call hA hm hpc (hmal σ) hPc rfl (σ := σE) (res := [(.rax, 21)])
      (resM := []) (p := 4) (lim := lim0) (clim := []) (cp := [])
      (Rc := fun a ↦ σ.own a ∨ scratch st'.data Sm a ∨ False ∨ (st'.data.dmem.get? a).isNone)
      ok_wC.1 fun st2 ⟨⟨σ', hal⟩, hdf2⟩ ↦ ?_) fun _ h ↦ ⟨_, h⟩
    rw [h8] at hal
    obtain ⟨⟨hsv, -, -, hso2, -⟩, -⟩ := id hal
    have hfs1 : FsAt st'.data.dmem (reg m0 .rsi) sp :=
      FsAt.keep h.base.ps.1 hso1 fun i hi ↦ h.base.ps_not_frame hN hi
    have hfs2 : FsAt st2.data.dmem (reg m0 .rsi) sp := by
      refine FsAt.keep hfs1 hso2 fun i hi hx ↦ ?_
      have hnums := h.base.nums
      rcases hx with hx | hx | hx | hx
      · exact h.base.own_ps (ProverAsm.Commit.X64.inRange_add _
          (by simp only [stateSize, psSize] at hi ⊢; omega)) hx
      · exact h.base.not_below (n := stateSize) (by have := hnums.ps; simp only [stateSize]; omega)
          (by have := hnums.psNw; simp only [stateSize]; omega) hi (NewVec.scratch_below hrsp hSm hnums.hN hx)
      · exact hx
      · have := FsAt.mapped hfs1 i hi
        rw [Option.isNone_iff_eq_none] at hx
        rw [hx] at this
        exact absurd this (by decide)
    have hgk : ∀ j ∈ [18, 41], gC σE [(.rax, 21)] [] (entryC.envAt k g m0) st2.data j = g j := fun j hj ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl <;> rfl
    have hg21 : gC σE [(.rax, 21)] [] (entryC.envAt k g m0) st2.data 21 = reg st2.data .rax := rfl
    have hg42 : gC σE [(.rax, 21)] [] (entryC.envAt k g m0) st2.data 42 = BitVec.ofNat 64 D := hz
    refine ⟨⟨hso2.mono fun a h ↦ .inr (.inl h), fun a h ↦ ?_, fun r b n hb i hi hx ↦ ?_,
        hal.1.keep.map_rt (f := fun R a ↦ (σ.own a ∨ scratch st'.data Sm a ∨ False ∨
          (st'.data.dmem.get? a).isNone) ∧ (R a ∨ Unm m0 a)) fun _ h ↦ ⟨.inl h, .inl h⟩, hsv.1⟩,
      (fun c hc ↦ by cases hc), fresh2_none (Nat.le_of_eq rfl), (fun q hq ↦ by cases hq),
      (fun q hq ↦ by cases hq),
      fun a h ↦ .inl (covered_all (ex := exOf [(.rax, 21)] []) (gC_gok _ _ _ _ _)
        ok_wC.2.2.1 (h.elim id False.elim)),
      (hgk 18 (by decide)).trans hlab,
      by rw [hg21]; exact ⟨by unfold nOf; omega, by have := h.n60; unfold nOf; omega, st'.data, st2.data, σ', hrdi,
        hrsp, hso1, hk1, hal, Kept.refl _, SameOutside.refl _ _, hdf2⟩,
      (hgk 41 (by decide)).trans h41, hg42, hfs2⟩
    · rcases h with h | h | h | h
      · exact .inl (.inl h)
      · exact .inl (hsc a h)
      · exact h.elim
      · by_cases ho : σ.own a
        · exact .inl (.inl ho)
        · refine .inr ?_
          unfold Unm
          cases hq : m0.dmem.get? a with
          | none => rfl
          | some _ =>
            have := hk1.getRt ho (by rw [hq]; rfl)
            rw [Option.isNone_iff_eq_none] at h
            rw [h] at this
            exact absurd this (by decide)
    · have hno := base_out h hN (c := entryC.toCut) rfl hlab hA.fixed.base hdi hsi r b n hb i hi
      rcases hx with hx | hx | hx | hx
      · exact hno (.inl hx)
      · exact hno (hsc _ hx)
      · exact hx
      · have := hm.kept_ro hwf _ (hwf.mapped r b n hb i hi)
        rw [Option.isNone_iff_eq_none] at hx
        rw [hx] at this
        exact absurd this (by decide)
  · -- A capacity overflow: dead, as `count < 2^60`.
    exfalso
    have hc1 := hc.1
    simp only [SBool.eval, Sym.eval, hvars] at hc1
    simp only [c61, clt] at hc1
    exact absurd hc1 (by decide)

/-- **After `malloc`**: a null block is `handle_error`, a failed allocation; else the outer head. -/
theorem edgeM (h : CallPre rt N σ sp pf os ph D m0) (hN : frameSize ≤ N) (hp : Placed code k)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 frameSize (OutQ N σ m0) NoH mC (PM rt Sm N σ sp D m0) g st (rtRel σ.own)) :
    Eventually (step1 Host.exe) (fun st' ↦ AllocStop st' ∨
      ∃ g', At2 k m0 frameSize (OutQ N σ m0) Hh hO (PO rt Sm N σ sp pf D m0) g' st' (rtRel σ.own)) st := by
  obtain ⟨hlab, hmal, h41, h42, hfs⟩ := hA.p
  have hvars : (mC.envAt k g st.data).vars = g := rfl
  have h2 : g 2 = reg m0 .rcx := hA.fixed.regs .rcx
  have h3 : g 3 = BitVec.ofNat 64 (2 ^ D) := (hA.fixed.regs .rdx).trans h.len
  have hn1 := h.n1
  have href : g 21 = 0 → Host.refuses := fun h0 ↦ by
    obtain ⟨-, -, _, _, _, -, -, -, -, ha, -⟩ := hmal
    exact (ha.2.1.resolve_right fun hx ↦ hx.1 h0).2.2
  refine At2.walk hp hA wM ⟨rfl, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ ↦ .done _ (.inl ⟨.inr ⟨hpc.1, by
      rw [show reg st'.data .rdi = 8 from hm.regs .rdi (.lit 8) wM_rdi]
      decide⟩, href ((by simpa [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply] using hc.1 : (mC.envAt k g st.data).vars 21 = 0#64))⟩),
      fun st' ⟨_, hc, _⟩ ↦ ?_, fun st' ⟨hm, hc, hpc⟩ ↦ ?_, trivial⟩
  · exfalso
    have hc1 := hc.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, hvars, low_W64, ext_W64, BitVec.and_self,
      beq_iff_eq] at hc1
    rw [show g 2 = reg m0 .rcx from h2] at hc1
    rw [hc1] at hn1
    exact absurd hn1 (by decide)
  · have hc2 := hc.2.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, hvars, low_W64, ext_W64, BitVec.and_self,
      beq_eq_false_iff_ne] at hc2
    have hne : g 21 ≠ 0 := hc2
    have hreg : (mC.envAt k g st.data).regions = _ := regions_base (c := mC.toCut) rfl
    have hdi : g Reg64.rdi.idx = reg m0 .rdi := hA.fixed.regs .rdi
    have hsi : g Reg64.rsi.idx = reg m0 .rsi := hA.fixed.regs .rsi
    have hl := qnums h hN hmal hne hA.fixed.base
    have hso := hm.sameOutside_within hA.wf (SampleVec.edgeOkF_writes ok_wM.1)
    have hk := hm.kept_ro hA.wf
    have hV : ∀ a, InLim (mC.envAt k g st.data) lim0 a → Low N m0 a := fun a ha ↦ by
      have := inLim_num (env := mC.envAt k g st.data) (f := g 17) (o := reg m0 .rdi) (p := reg m0 .rsi) (e := 0)
        (by rw [hreg]; rfl) (by rw [hreg, hdi]; rfl) (by rw [hreg, hsi]; rfl) (by rw [hreg]; intro x hx; cases hx)
        (by decide) ha
      refine low_of hl ?_
      rcases this with h | h | h | ⟨⟨q, hq, h4⟩, -⟩
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr h)
      · simp only [lim0, List.mem_singleton] at hq
        subst hq
        cases h4
    obtain ⟨g', hg'⟩ : ∃ g', g' = gOf σM (mC.envAt k g st.data) := ⟨_, rfl⟩
    have hkeep : ∀ j ∈ [17, 18, 21, 42], g' j = g j := fun j hj ↦ by
      rw [hg']
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
      rcases hj with rfl | rfl | rfl | rfl <;> rfl
    have h28 : g' 28 = 0#64 := by rw [hg']; rfl
    have h43 : g' 43 = BitVec.ofNat 64 (2 ^ D - 1) := by
      rw [hg']
      show BinOp.apply .sub .W64 (g 3) (BitVec.ofNat 64 1) = _
      rw [h3]
      exact mask_apply D h.d64
    have h44 : g' 44 = BitVec.ofNat 64 (192 / D) := by
      rw [hg']
      show UnOp.apply (.zext .W8) .W32 (UnOp.apply .trunc .W32 (g 41)) = _
      rw [h41]
      exact per_apply D h.d64 h.d1
    have hl' : QNums N m0 g' := by
      refine ⟨hl.pre, by rw [hkeep 21 (by decide)]; exact hl.b, by rw [hkeep 17 (by decide)]; exact hl.f, hl.s, hl.fN⟩
    refine .done _ (.inr ⟨g', ?_⟩)
    subst hg'
    refine hA.nextF (H' := Hh) (P' := PO rt Sm N σ sp pf D m0) (B := hO) hm hpc ok_wM.1
      (fresh2_none (Nat.le_of_eq rfl)) (fun q hq ↦ by cases hq) (bounds_align h rfl rfl hl')
      (fun a h ↦ .inl (covered_all (ex := []) (fun _ _ ↦ rfl) ok_wM.2 (h.elim id False.elim)))
      ⟨⟨(hkeep 18 (by decide)).trans hlab, ?_, by rw [hkeep 21 (by decide)]; exact hne,
        (hkeep 42 (by decide)).trans h42, h43, h44⟩, nOf m0, [], sp,
        ⟨by rw [h28]; rfl, hn1, by simp, (fun q hq ↦ by cases hq), (fun j hj ↦ absurd hj (by simp)),
          (drive_start D (nOf m0) sp pf).symm⟩,
        FsAt.keep hfs hso fun i hi hx ↦ ?_⟩
    · rw [hkeep 21 (by decide)]
      exact hmal.step hk hm.df hso fun a ha ↦ W_of_low hl hN (hV a ha)
    · have hf := hl.f
      have hN' := hl.pre.hN
      have hps := hl.pre.ps
      have hpn := hl.pre.psNw
      obtain ⟨q, hq, b, sz, hb, ha1, ha2⟩ := hx
      simp only [lim0, List.mem_singleton] at hq
      subst hq
      rw [hreg] at hb
      cases hb
      simp only [stateSize] at hi
      simp only at ha1 ha2
      rw [toNat_add_ofNat _ _ (by omega)] at ha1 ha2
      have hfN := hl.fN
      omega

end

end

end ProverAsm.Transcript.X64Tier.SampleQueries
