module

public import ProverX64V3Clmul.Execute.SegWalk.HintCert
public import ProverX64V3Clmul.Execute.SegWalk.AllocFrames.Obs
public import ProverX64V3Clmul.Execute.SegWalk.AllocArm.Path
public import ProverX64V3Clmul.Execute.SegWalk.GLog.AllocFrames.Spec
public import ProverX64V3Clmul.Execute.SegWalk.Callee.CacheInsert.Contract
import ProverX64V3Clmul.Execute.SegWalk.ModelUses
import Mathlib.Tactic.IntervalCases
import ProverAsm.Heavy

/-!
# `walk::<Segment>`'s `AllocFrames` handler (x86-64): the span, `g_log_below`, the size and the path

From the observe done (`obs`, 2416) a new piece at the observe's machine (`prod`, `prod_at`: the
lookup `.LCPI520_0` joins as a region): `NotInK` if the word is not in `K` (`ExecError::new`, the
exit 10190); the span `x · start_inverse` (`Field.Inv.mulT`, `ProverAsm.FieldE.kOf_mul64`),
`NotAGPower(0)` if it is `0` (`zero`, the exit 9807); else `GLog.allocFrames`' contract on the
span: the logarithm `e` in EBP at the join 2539 (`join`, a cut at the context after the copy,
`join_at`), `OutOfMemory` past 32 bits (`oom`, the exit 9580, `joinC_eval`), else
`size · e + tail` into R12D (`size_eval`) and the allocation path at 4242 (`Alloc.path_spec`);
the copy's miss at 9694, `NotAGPower` to 9580. Each end is lifted to the handler's context
(`HandlerNext.of_step`, `ErrOut.of_step`).

- `DF`, `df_fw`, `df_none`: the frame bytes the handler holds dirty before the copy;
- `frame_word`: a frame word a cut states;
- `fsP`, `XP`, `prod_at`: the span's piece; `fsJ`, `XJ`, `join_at`: the join's;
- `obs_end`: from the observe done to the handler's end; `frames_spec`: `AllocFrames`' contract.
-/

namespace ProverX64V3Clmul.Execute.SegWalk.AllocFrames

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier
open ProverX64V3Clmul.Execute.SegRun ProverX64V3Clmul.Hints
open ProverX64V3Clmul.Execute.SegmentsSegment (code)
open ProverX64V3Clmul.Execute.SegWalk.FrameAddress (Out NoH wordAt_lt toNat_ofNat_lt
  known_of_wordAt toNat_ofNat_of_wordAt out_frame out_seg out_lookup niche_ne)
open ProverX64V3Clmul.Execute.SegWalk.PutKit (PCtx Gh PF AtP gE regions_rs)
open ProverX64V3Clmul.Execute.SegWalk.GetKit (OD)
open ProverX64V3Clmul.Execute.SegWalk.AllocKit (Pre FramesAt fw kept)
open ProverX64V3Clmul.Execute.SegWalk.AllocDyn (DW QE)
open ProverAsm.Model.Segments (SegMem)
open ProverAsm.Model.Hints (GPow)
open ProverAsm.Model.Execute (maxCells)
open LeanVM.Parameters (K)

@[expose] public section

/-- **The frame bytes the handler holds dirty before the copy**: `24` to `52` (`tail`, the word,
`ptr`) and `AllocDyn.DW`'s. -/
def DF (c : HCtx) (p : BitVec 64) : Prop := InRange (c.R + 24#64) 28 p ∨ DW c p

/-- **The span's piece's fields** (`ObsKit`'s ghosts from `60`): the hint's five, the word's lanes
(`65` to `67`), the lookup's address (`68`). -/
def fsP (ptr size stop tail si w0 w1 w2 lk : Nat) : List (Nat × Nat × Nat) :=
  fs ptr size stop tail si ++ [(0, 0, w0), (0, 0, w1), (0, 0, w2), (0, 0, lk)]

/-- **The span's piece** at a context `z`, the word `w`. -/
abbrev XP [Kraken.Labels] (z : HCtx) (ptr size stop : Nat) (si : K) (tail : Nat)
    (w : LeanVM.Parameters.E) : PCtx :=
  ObsKit.X z (z.fp + stop) (fsP ptr size stop tail si.lane.toNat w.c0.lane.toNat w.c1.lane.toNat
    w.c2.lane.toNat (addrOf FrameAddress.spillLabel).toNat)

/-- **The join's piece's fields**: the hint's five, the logarithm `e` (`65`). -/
def fsJ (ptr size stop tail si e : Nat) : List (Nat × Nat × Nat) :=
  fs ptr size stop tail si ++ [(0, 0, e)]

/-- **The join's piece** at a context `z`. -/
abbrev XJ (z : HCtx) (ptr size stop : Nat) (si : K) (tail e : Nat) : PCtx :=
  ObsKit.X z (z.fp + stop) (fsJ ptr size stop tail si.lane.toNat e)

end

public section

/-- A lane's word as a 64-bit value. -/
theorem ofNat_lane (a : K) : BitVec.ofNat 64 a.lane.toNat = a.lane.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  exact Nat.mod_eq_of_lt a.lane.toBitVec.isLt

/-- **A frame word a cut states**: `n` bytes at `o(%rsp)`, region 0 from `R - 8`, of value `v`. -/
theorem frame_word [Kraken.Labels] {env : Env} {d : DataMem} {ws : List Write}
    (hk : ∀ w ∈ ws, ∀ i < w.n,
      d.get? (env.base w.r + BitVec.ofNat 64 (w.off + i)) = some (Sym.byteOf (w.v.eval env) i))
    {R : BitVec 64} (h0 : env.base 0 = R - 8#64) {o n : Nat} {s : Sym}
    (hw : (⟨0, o + 8, n, s⟩ : Write) ∈ ws) {v : Nat} (hv : (s.eval env).toNat = v)
    (hvn : v < 256 ^ n) : WordAt d (R + BitVec.ofNat 64 o) n v := by
  refine wordAt_of_digits hvn fun i hi ↦ ?_
  have h := hk _ hw i hi
  have e : R + BitVec.ofNat 64 o + BitVec.ofNat 64 i =
      env.base 0 + BitVec.ofNat 64 (o + 8 + i) := by
    rw [h0, show o + 8 + i = o + (8 + i) by omega, BitVec.ofNat_add, BitVec.ofNat_add]
    ring
  rw [e]
  refine h.trans ?_
  unfold Sym.byteOf
  rw [hv, Nat.pow_mul]

variable [Host] {ρ : RunCfg} {c : HCtx}

/-- **`DF` is what the handlers write.** -/
theorem df_fw (H : HFrame c) {p : BitVec 64} (h : DF c p) : fw c p :=
  h.elim (fun h ↦ .inl (.inr (.inl h))) (AllocDyn.dw_fw H)

/-- **A frame byte `j` past RSP outside `DF`'s ranges** is none of them. -/
theorem df_none (H : HFrame c) {j : Nat} (hj : j < 2800)
    (hn : ¬ ((24 ≤ j ∧ j < 52) ∨ (192 ≤ j ∧ j < 296) ∨ (528 ≤ j ∧ j < 632) ∨
      (848 ≤ j ∧ j < 952) ∨ (1536 ≤ j ∧ j < 1584))) : ¬ DF c (c.R + BitVec.ofNat 64 j) := by
  rintro (h | h)
  · rw [AllocDyn.frame_in H (a := 24) (n := 28) (by decide) (by decide),
      AllocDyn.toNat_off H hj] at h
    omega
  · exact AllocDyn.dw_none H hj (by omega) h

/-- **`DF`'s facts for `AllocDyn.after_copy`.** -/
theorem df_copy (H : HFrame c) : (∀ p, DF c p → fw c p) ∧
    ∀ j, (j < 8 ∨ (12 ≤ j ∧ j < 16) ∨ (64 ≤ j ∧ j < 72) ∨ (88 ≤ j ∧ j < 112) ∨
      (128 ≤ j ∧ j < 140) ∨ (496 ≤ j ∧ j < 504)) → ¬ DF c (c.R + BitVec.ofNat 64 j) :=
  ⟨fun _ h ↦ df_fw H h, fun _ hj ↦ df_none H (by omega) (by omega)⟩

/-- **`fwRs` is in `DF`.** -/
theorem fwRs_df (H : HFrame c) {p : BitVec 64} (h : PutEach.frameW c fwRs p) : DF c p := by
  rcases h with h | ⟨q, hq, h⟩
  · exact .inr (.inl h)
  have hin : ∀ a n, 24 ≤ a → a + n ≤ 52 → 0 < n → InRange (c.R + BitVec.ofNat 64 a) n p →
      DF c p := fun a n h1 h2 h3 h ↦ by
    refine .inl ?_
    rw [AllocDyn.frame_in H (a := a) (n := n) (by omega) h3] at h
    exact (AllocDyn.frame_in H (a := 24) (n := 28) (by decide) (by decide)).2 (by omega)
  simp only [fwRs, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact hin 24 4 le_rfl (by decide) (by decide) h
  · exact hin 32 16 (by decide) (by decide) (by decide) h
  · exact hin 48 4 (by decide) (by decide) (by decide) h
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl h))))

end

/-! ## The span's piece -/

public section

variable [Host] {ρ : RunCfg} {k : Nat} {z : HCtx} {ptr size stop tail : Nat} {si : K}
  {w : LeanVM.Parameters.E}

/-- **The span's cut at a context's machine** (`ObsKit`'s ghosts at `z`, `fsP`): the frame, the
segment and the lookup (read-only); RSP the frame, RBP the word's lane 2, RBX `size`, R14
`start_inverse`'s lane, R15 kept; the frame's words, `ptr`, `tail`, the word's lanes 0 and 1, the
constant `27`, the lookup's 16 bytes. -/
theorem prod_at (H : HFrame z) (L : HintLocals z.m0.dmem z.R z.sa z.fp z.prog z.pc)
    (L2 : HintLocals2 z.m0.dmem z.R z.prog z.pc)
    (hptr : WordAt z.m0.dmem (z.R + 48#64) 4 ptr) (htail : WordAt z.m0.dmem (z.R + 24#64) 4 tail)
    (hw0 : WordAt z.m0.dmem (z.R + 32#64) 8 w.c0.lane.toNat)
    (hw1 : WordAt z.m0.dmem (z.R + 40#64) 8 w.c1.lane.toNat)
    (hrbp : reg z.m0 .rbp = w.c2.lane.toBitVec) (hsz : size < 2 ^ 32)
    (hrbx : reg z.m0 .rbx = BitVec.ofNat 64 size) (hr14 : reg z.m0 .r14 = si.lane.toBitVec) :
    At2 k z.m0 8 (Out z) NoH prod (PF (XP z ptr size stop si tail w) [] z.s fun _ ↦ True)
      (gE (XP z ptr size stop si tail w)) ⟨z.m0, Host.addrOf (k + 2416)⟩ := by
  have hg : Gh (XP z ptr size stop si tail w) (gE (XP z ptr size stop si tail w)) :=
    PutKit.gE_gh H ObsKit.X_exOk
  have ho := ObsKit.ogh hg
  have hl : FrameAddress.spillLabel ∈ lookupLabels := by
    simp [lookupLabels, FrameAddress.spillLabel]
  have hlk := H.on.consts.1 FrameAddress.spillLabel hl
  have h68 : gE (XP z ptr size stop si tail w) 68 = addrOf FrameAddress.spillLabel := by
    rw [ho.field 8 (by simp [fsP, fs])]
    show BitVec.ofNat 64 (addrOf FrameAddress.spillLabel).toNat = _
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hreg := regions_rs (k := k) (B := prod) (rest := [(68, 16)]) rfl
    (g := gE (XP z ptr size stop si tail w)) (d := z.m0)
  rw [hg.base, hg.sa] at hreg
  simp only [List.map_cons, List.map_nil, h68] at hreg
  have b0 : (prod.envAt k (gE (XP z ptr size stop si tail w)) z.m0).base 0 = z.R - 8#64 :=
    Env.base_eq (by rw [hreg]; rfl)
  have b1 : (prod.envAt k (gE (XP z ptr size stop si tail w)) z.m0).base 1 = z.sa :=
    Env.base_eq (by rw [hreg]; rfl)
  have b2 : (prod.envAt k (gE (XP z ptr size stop si tail w)) z.m0).base 2 =
      addrOf FrameAddress.spillLabel := Env.base_eq (by rw [hreg]; rfl)
  have A01 := H.frame.seg (z.sa, segBytes) List.mem_cons_self
  have A02 := (H.frame.lookups FrameAddress.spillLabel hl _ List.mem_cons_self).symm
  have A12 := ((H.on.held.consts (z.sa, segBytes) List.mem_cons_self).1
    FrameAddress.spillLabel hl).symm
  exact
  { pc := rfl
    fixed := PutKit.gE_fixed (X := XP z ptr size stop si tail w)
    wf := by
      refine Env.wf_of_ro (by
        rw [hreg]
        exact ⟨⟨H.frame.mapped, H.frame.noWrap⟩,
          ⟨H.on.held.mapped (z.sa, segBytes) List.mem_cons_self,
            H.on.held.disj.1 (z.sa, segBytes) List.mem_cons_self⟩,
          ⟨fun i hi ↦ by
            show (z.m0.dmem.get? (addrOf FrameAddress.spillLabel + BitVec.ofNat 64 i)).isSome = true
            rw [hlk.1 i (by simp [Field.Inv.spillBytes]; omega)]; rfl,
            hlk.2.2.1⟩, trivial⟩) ?_
      intro r r' b b' m m' hr hne h1 h2
      rw [hreg] at h1 h2
      have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
      have hr'3 : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
      have hro : (prod.envAt k (gE (XP z ptr size stop si tail w)) z.m0).roRegions = [2] := rfl
      rw [hro] at hr
      interval_cases r <;> simp at hr <;>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at h1 <;>
        obtain ⟨rfl, rfl⟩ := h1 <;>
        interval_cases r' <;> simp only [List.getElem?_cons_succ, List.getElem?_cons_zero,
          Option.some.injEq, Prod.mk.injEq] at h2 <;> obtain ⟨rfl, rfl⟩ := h2
      all_goals first
        | exact absurd rfl hne
        | exact A01 | exact A01.symm | exact A02 | exact A12
    m := by
      refine Cut2.match_of (fun p hp ↦ ?_) (fun w' hw i hi ↦ ?_) (fun p hp ↦ ?_)
        (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp) (fun p hp ↦ ?_)
      · simp only [prod, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl
        · show rspOf z.m0 = (prod.envAt k _ z.m0).base 0 + BitVec.ofInt 64 8
          rw [b0, H.rsp]; exact (BitVec.sub_add_cancel _ _).symm
        · show reg z.m0 .rbp = gE (XP z ptr size stop si tail w) 67
          rw [hrbp, ho.field 7 (by simp [fsP, fs])]
          exact (ofNat_lane _).symm
        · show reg z.m0 .rbx = (Sym.un (.bytes 0 4) .W64 (.var 61)).eval _
          rw [hrbx, Arith.Put.u32v_eval (ho.field 1 (by simp [fsP, fs])) hsz]
        · show reg z.m0 .r14 = gE (XP z ptr size stop si tail w) 64
          rw [hr14, ho.field 4 (by simp [fsP, fs])]
          exact (ofNat_lane _).symm
        · exact ((PutKit.gE_fixed (X := XP z ptr size stop si tail w)).regs .r15).symm
      · simp only [prod, frameWords, ptrW, tailW, c27W, spillW, List.cons_append,
          List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
        change z.m0.dmem.get? ((prod.envAt k _ z.m0).base w'.r + BitVec.ofNat 64 (w'.off + i)) =
          some (Sym.byteOf (w'.v.eval (prod.envAt k _ z.m0)) i)
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
            rfl | rfl <;> dsimp only at hi ⊢
        · rw [b0]
          refine known_of_wordAt (FrameAddress.frameW (o := 0) (by
            rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact L.seg)) ?_ i hi
          show ((prod.envAt k _ z.m0).base 1 + BitVec.ofInt 64 0).toNat = _
          rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        · rw [b0]
          exact known_of_wordAt (FrameAddress.frameW L.fpW)
            (by show (gE _ 55).toNat = _; rw [ho.fp]
                exact toNat_ofNat_of_wordAt L.fpW le_rfl) i hi
        · rw [b0]
          exact known_of_wordAt (FrameAddress.frameW L.progW)
            (by show (gE _ 56).toNat = _; rw [ho.prog]
                exact toNat_ofNat_of_wordAt L.progW le_rfl) i hi
        · rw [b0]
          exact known_of_wordAt (FrameAddress.frameW L.pcW)
            (by show (gE _ 57).toNat = _; rw [ho.pc]
                exact toNat_ofNat_of_wordAt L.pcW (by decide)) i hi
        · rw [b0]
          exact known_of_wordAt (FrameAddress.frameW L2.progW)
            (by show (gE _ 56).toNat = _; rw [ho.prog]
                exact toNat_ofNat_of_wordAt L2.progW le_rfl) i hi
        · rw [b0]
          exact known_of_wordAt (FrameAddress.frameW L2.pcW)
            (by show (gE _ 57).toNat = _; rw [ho.pc]
                exact toNat_ofNat_of_wordAt L2.pcW (by decide)) i hi
        · rw [b0]
          have hpt : ptr < 2 ^ 32 := by simpa using wordAt_lt hptr
          exact known_of_wordAt (FrameAddress.frameW (o := 48) hptr)
            (by rw [Arith.Put.u32v_eval (ho.field 0 (by simp [fsP, fs])) hpt]
                exact toNat_ofNat_lt (by omega)) i hi
        · rw [b0]
          have htl : tail < 2 ^ 32 := by simpa using wordAt_lt htail
          exact known_of_wordAt (FrameAddress.frameW (o := 24) htail)
            (by rw [Arith.Put.u32v_eval (ho.field 3 (by simp [fsP, fs])) htl]
                exact toNat_ofNat_lt (by omega)) i hi
        · rw [b0]
          exact known_of_wordAt (FrameAddress.frameW (o := 32) hw0)
            (by show (gE _ 65).toNat = _; rw [ho.field 5 (by simp [fsP, fs])]
                exact toNat_ofNat_of_wordAt hw0 le_rfl) i hi
        · rw [b0]
          exact known_of_wordAt (FrameAddress.frameW (o := 40) hw1)
            (by show (gE _ 66).toNat = _; rw [ho.field 6 (by simp [fsP, fs])]
                exact toNat_ofNat_of_wordAt hw1 le_rfl) i hi
        · rw [b0]; exact known_of_wordAt (FrameAddress.frameW L.c27.1) rfl i hi
        · rw [b0]; exact known_of_wordAt (FrameAddress.frameW L.c27.2) rfl i hi
        · rw [b2]
          show z.m0.dmem.get? (addrOf FrameAddress.spillLabel + BitVec.ofNat 64 (0 + i)) =
            some (Sym.byteOf (BitVec.ofNat 64 Field.Inv.spillLo) i)
          rw [hlk.1 (0 + i) (by simp [Field.Inv.spillBytes]; omega)]
          interval_cases i <;> rfl
        · rw [b2]
          show z.m0.dmem.get? (addrOf FrameAddress.spillLabel + BitVec.ofNat 64 (8 + i)) =
            some (Sym.byteOf (BitVec.ofNat 64 Field.Inv.spillHi) i)
          rw [hlk.1 (8 + i) (by simp [Field.Inv.spillBytes]; omega)]
          interval_cases i <;> rfl
      · simp only [prod, List.mem_singleton] at hp
        subst hp
        exact b2
      · simp only [prod, alignW, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact PutKit.bounds_ok (X := XP z ptr size stop si tail w) H.align b0 (os := [40])
            (by decide) _ List.mem_cons_self
        · show (BinOp.apply .and .W64 ((prod.envAt k _ z.m0).base 2 + BitVec.ofInt 64 0)
            (BitVec.ofNat 64 15)).toNat < 1
          rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, b2]
          simp only [BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
          rw [show (BitVec.ofNat 64 15).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
          have := hlk.2.1
          omega
    kept := fun _ h ↦ h
    frame := fun _ _ ↦ rfl
    outer := fun r b n hr _ ↦ by
      have hr' : (prod.envAt k (gE (XP z ptr size stop si tail w)) z.m0).regions[r]? =
          some (b, n) := hr
      rw [hreg] at hr'
      have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp hr').1
      interval_cases r <;>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hr' <;> obtain ⟨rfl, rfl⟩ := hr'
      · exact out_frame H
      · exact out_seg H
      · exact out_lookup H
    born := fun r hr ↦ by cases hr
    p := ⟨hg, H.on.df, PutKit.stepped_refl H⟩ }

/-- **The join's cut at a context's machine** (`ObsKit`'s ghosts at `z`, `fsJ`): the frame and
the segment; RSP the frame, EBP the logarithm, RBX `size`, R15 kept; the frame's words, `ptr`,
`tail`. -/
theorem join_at (H : HFrame z) (L : HintLocals z.m0.dmem z.R z.sa z.fp z.prog z.pc)
    (L2 : HintLocals2 z.m0.dmem z.R z.prog z.pc) {e : Nat}
    (hptr : WordAt z.m0.dmem (z.R + 48#64) 4 ptr) (htail : WordAt z.m0.dmem (z.R + 24#64) 4 tail)
    (hrbp : reg z.m0 .rbp = BitVec.ofNat 64 e) (hrbx : reg z.m0 .rbx = BitVec.ofNat 64 size) :
    At2 k z.m0 8 (Out z) NoH join (fun g _ ↦ Gh (XJ z ptr size stop si tail e) g)
      (gE (XJ z ptr size stop si tail e)) ⟨z.m0, Host.addrOf (k + 2539)⟩ := by
  have hg : Gh (XJ z ptr size stop si tail e) (gE (XJ z ptr size stop si tail e)) :=
    PutKit.gE_gh H ObsKit.X_exOk
  have ho := ObsKit.ogh hg
  have hreg := regions_rs (k := k) (B := join) (rest := []) rfl
    (g := gE (XJ z ptr size stop si tail e)) (d := z.m0)
  rw [hg.base, hg.sa] at hreg
  simp only [List.map_nil] at hreg
  have b0 : (join.envAt k (gE (XJ z ptr size stop si tail e)) z.m0).base 0 = z.R - 8#64 :=
    Env.base_eq (by rw [hreg]; rfl)
  have b1 : (join.envAt k (gE (XJ z ptr size stop si tail e)) z.m0).base 1 = z.sa :=
    Env.base_eq (by rw [hreg]; rfl)
  have A01 := H.frame.seg (z.sa, segBytes) List.mem_cons_self
  exact
  { pc := rfl
    fixed := PutKit.gE_fixed (X := XJ z ptr size stop si tail e)
    wf := by
      refine Env.wf_of_ro (by
        rw [hreg]
        exact ⟨⟨H.frame.mapped, H.frame.noWrap⟩,
          ⟨H.on.held.mapped (z.sa, segBytes) List.mem_cons_self,
            H.on.held.disj.1 (z.sa, segBytes) List.mem_cons_self⟩, trivial⟩) ?_
      intro r r' b b' m m' _ hne h1 h2
      rw [hreg] at h1 h2
      have hr2 : r < 2 := (List.getElem?_eq_some_iff.mp h1).1
      have hr2' : r' < 2 := (List.getElem?_eq_some_iff.mp h2).1
      interval_cases r <;> interval_cases r' <;>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at h1 h2 <;> obtain ⟨rfl, rfl⟩ := h1 <;> obtain ⟨rfl, rfl⟩ := h2
      all_goals first | exact absurd rfl hne | exact A01 | exact A01.symm
    m := by
      refine Cut2.match_of (fun p hp ↦ ?_) (fun w hw i hi ↦ ?_) (fun p hp ↦ by cases hp)
        (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp) (fun p hp ↦ by cases hp)
      · simp only [join, mkCutE, List.cons_append, List.nil_append, List.mem_cons,
          List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl
        · show rspOf z.m0 = (join.envAt k _ z.m0).base 0 + BitVec.ofInt 64 8
          rw [b0, H.rsp]; exact (BitVec.sub_add_cancel _ _).symm
        · show reg z.m0 .rbp = gE (XJ z ptr size stop si tail e) 65
          rw [hrbp, ho.field 5 (by simp [fsJ, fs])]
          rfl
        · show reg z.m0 .rbx = gE (XJ z ptr size stop si tail e) 61
          rw [hrbx, ho.field 1 (by simp [fsJ, fs])]
          rfl
        · exact ((PutKit.gE_fixed (X := XJ z ptr size stop si tail e)).regs .r15).symm
      · simp only [join, mkCutE, wordsF, frameWords, ptrW, tailW, List.cons_append,
          List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hw
        change z.m0.dmem.get? ((join.envAt k _ z.m0).base w.r + BitVec.ofNat 64 (w.off + i)) =
          some (Sym.byteOf (w.v.eval (join.envAt k _ z.m0)) i)
        rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only at hi ⊢ <;>
          rw [b0]
        · refine known_of_wordAt (FrameAddress.frameW (o := 0) (by
            rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]; exact L.seg)) ?_ i hi
          show ((join.envAt k _ z.m0).base 1 + BitVec.ofInt 64 0).toNat = _
          rw [b1, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]
        · exact known_of_wordAt (FrameAddress.frameW L.fpW)
            (by show (gE _ 55).toNat = _; rw [ho.fp]
                exact toNat_ofNat_of_wordAt L.fpW le_rfl) i hi
        · exact known_of_wordAt (FrameAddress.frameW L.progW)
            (by show (gE _ 56).toNat = _; rw [ho.prog]
                exact toNat_ofNat_of_wordAt L.progW le_rfl) i hi
        · exact known_of_wordAt (FrameAddress.frameW L.pcW)
            (by show (gE _ 57).toNat = _; rw [ho.pc]
                exact toNat_ofNat_of_wordAt L.pcW (by decide)) i hi
        · exact known_of_wordAt (FrameAddress.frameW L2.progW)
            (by show (gE _ 56).toNat = _; rw [ho.prog]
                exact toNat_ofNat_of_wordAt L2.progW le_rfl) i hi
        · exact known_of_wordAt (FrameAddress.frameW L2.pcW)
            (by show (gE _ 57).toNat = _; rw [ho.pc]
                exact toNat_ofNat_of_wordAt L2.pcW (by decide)) i hi
        · have hpt : ptr < 2 ^ 32 := by simpa using wordAt_lt hptr
          exact known_of_wordAt (FrameAddress.frameW (o := 48) hptr)
            (by rw [Arith.Put.u32v_eval (ho.field 0 (by simp [fsJ, fs])) hpt]
                exact toNat_ofNat_lt (by omega)) i hi
        · have htl : tail < 2 ^ 32 := by simpa using wordAt_lt htail
          exact known_of_wordAt (FrameAddress.frameW (o := 24) htail)
            (by rw [Arith.Put.u32v_eval (ho.field 3 (by simp [fsJ, fs])) htl]
                exact toNat_ofNat_lt (by omega)) i hi
    kept := fun _ h ↦ h
    frame := fun _ _ ↦ rfl
    outer := fun r b n hr _ ↦ by
      have hr' : (join.envAt k (gE (XJ z ptr size stop si tail e)) z.m0).regions[r]? =
          some (b, n) := hr
      rw [hreg] at hr'
      have hr2 : r < 2 := (List.getElem?_eq_some_iff.mp hr').1
      interval_cases r <;>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          Prod.mk.injEq] at hr' <;> obtain ⟨rfl, rfl⟩ := hr'
      · exact out_frame H
      · exact out_seg H
    born := fun r hr ↦ by cases hr
    p := hg }

end

/-! ## The span's values -/

public section

variable [Kraken.Labels] {env : Env}

/-- **The span as the code forms it** (`Field.Inv.mulT`) is `K`'s product. -/
theorem span_eval {x y : K} (h65 : env.vars 65 = x.lane.toBitVec)
    (h64 : env.vars 64 = y.lane.toBitVec) :
    (Field.Inv.mulT (.var 65) (.var 64)).eval env = (x * y).lane.toBitVec := by
  rw [Field.Inv.eval_mulT]
  show ProverAsm.FieldE.mul64 (env.vars 65) (env.vars 64) = _
  rw [h65, h64]
  have h := ProverAsm.FieldE.kOf_mul64 x.lane.toBitVec y.lane.toBitVec
  rw [ProverAsm.FieldE.kOf_lane, ProverAsm.FieldE.kOf_lane] at h
  rw [← h]
  rfl

/-- **The span's test against `0`** (`testq %r12, %r12`), the span `a`. -/
theorem zero_eval {M : Sym} {a : K} (h : M.eval env = a.lane.toBitVec) :
    (SBool.cmp .eq .W64 (.bin .and .W64 M M) (.lit 0)).eval env = decide (a = 0) := by
  show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (M.eval env) (M.eval env))
    (BitVec.ofNat 64 0) = _
  rw [h]
  simp only [CmpOp.apply, BinOp.apply, low_W64, ext_W64, BitVec.and_self]
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl]
  refine Bool.eq_iff_iff.2 ?_
  rw [beq_iff_eq, decide_eq_true_iff, AllocDyn.k_zero_iff]

end

/-! ## From the observe to the handler's end -/

public section

variable [Host] {ρ : RunCfg} {k : Nat} {c : HCtx} {ptr size stop nf tail : Nat} {si : K}

omit [Host] in
private theorem maxCells_eq : maxCells = 268435456 := rfl

omit [Host] in
/-- A context at a later machine holds that machine. -/
private theorem at_s {σ' : RtState} {h' : SegHdrs} {s' : SegMem GPow} {tb' : Option GPowHdr}
    {m : MachineData} : (c.at σ' h' s' tb' m).s = s' := rfl

/-- **From the entry to the observe done** (2416): past `MAX_CELLS`, `OutOfMemory`'s exit or a stop
entry (`SpecQ`); else the observe done at `obs`, or a stop entry. -/
theorem to_obs (hp : On ρ k c) (hE : ExecErrorNewE ρ c.rt c.S) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8 c.rt c.S)
    (H : Pre c nf) (hh : FramesAt c.m0.dmem c.q ptr size stop si tail) :
    Eventually ρ.tr (fun st ↦
      AllocKit.SpecQ ρ k AllocKit.framesExits c
        (AllocKit.framesE c.s c.fp nf ptr size stop si tail) st ∨
      (c.fp + stop < maxCells ∧
        AtP k (X c ptr size stop si tail) obs (OD (X c ptr size stop si tail) fr) st))
      ⟨c.m0, Host.addrOf (k + 760)⟩ :=
  (entry_run hp hE H hh).bindR fun _ h1 ↦ h1.elim (fun h ↦ .done _ (.inl h)) fun ⟨ht, _, hA1⟩ ↦
    (obs_done hp hO hG (lpre H ht) hA1).monoR fun _ h ↦
      h.elim (fun h ↦ .inr ⟨ht, h⟩) fun h ↦ .inl (.inr (.inr h))

/-- **From the observe done** (`obs`, 2416): the word not in `K`, `NotInK` to 10190; its span
`x · start_inverse` `0`, `NotAGPower(0)` to 9807; else `g_log_below`'s copy on the span, then
`OutOfMemory` past 32 bits to 9580 or `size · e + tail` and the allocation path
(`Alloc.path_spec`); no logarithm, `NotAGPower` to 9580; or a stop entry. -/
theorem obs_end (hp : On ρ k c) (hroom : Room ρ c.s 2 1) (hE : ExecErrorNewE ρ c.rt c.S)
    (hI : CacheInsertE ρ c.rt c.S) (hcs : CacheSound c.s) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S) (hSp : SpreadE ρ c.rt c.S) (hF : FindE ρ c.rt c.S) (H : Pre c nf) (hh : FramesAt c.m0.dmem c.q ptr size stop si tail)
    (hlt : c.fp + stop < maxCells) {st : MachineState}
    (hA : AtP k (X c ptr size stop si tail) obs (OD (X c ptr size stop si tail) fr) st) :
    Eventually ρ.tr
      (AllocKit.SpecQ ρ k AllocKit.framesExits c
        (AllocKit.framesE c.s c.fp nf ptr size stop si tail)) st := by
  obtain ⟨g, hA⟩ := hA
  rcases st with ⟨d, pc⟩
  obtain rfl : pc = _ := hA.pc
  obtain ⟨⟨hg, hdf, hst⟩, hw⟩ := hA.p
  have ho := ObsKit.ogh hg
  have HF := H.toHFrame
  obtain ⟨σ1, h1, tb1, hs1', -⟩ := hst
  have hs1 := hs1'.mono fun p hp ↦ ObsKit.wp_W HF (PutKit.frIn_of HF fr_ok) hp
  -- The handler's end at the observe: the frame kept outside `DF`.
  have hreg : (obs.envAt k g d).regions = [(c.R - 8#64, 2808), (c.sa, 272)] := by
    rw [regions_rs (k := k) (B := obs) (rest := []) rfl, hg.base, hg.sa]; rfl
  have h0 : (obs.envAt k g d).regions[0]? = some (c.R - 8#64, FrameAddress.frameBytes + 8) := by
    rw [hreg]; rfl
  have b0 : (obs.envAt k g d).base 0 = c.R - 8#64 := Env.base_eq h0
  have E1 : HandlerEnd c (DF c) [.r15] d :=
    exit_endG (fw := DF c) (kept := [.r15]) HF hA h0 rfl
      (fun r hr ↦ by simp only [List.mem_singleton] at hr; subst hr; rfl) hdf
      fun p hp hpf ↦ fwRs_df HF (ObsKit.dirty_fw HF exit_dirty.2.2.2
        (by rw [hreg]; rfl) (by rw [hreg]; rfl) hp hpf)
  have hr1 : rspOf d = c.R := E1.rsp
  have hsr1 : SegMem.SameRanges c.s (GetKit.so (X c ptr size stop si tail)) := SegMem.observe_ranges _ _
  have hcs1 : CacheSound (GetKit.so (X c ptr size stop si tail)) := hcs.core (SegMem.observe_core _ _)
  have hown1 := hsr1.1
  have hroom1 : Room ρ (GetKit.so (X c ptr size stop si tail)) 1 1 :=
    hroom.uses (n := 1) (k := 1) (r := 1) (j := 0) (ProverAsm.Model.Segments.Uses.observe c.s (c.fp + stop))
  have hrows1 : (GetKit.so (X c ptr size stop si tail)).seg.rows = c.s.seg.rows :=
    (Arith.Back.keeps_observe c.s (c.fp + stop)).2
  have HZ : HFrame (c.at σ1 h1 (GetKit.so (X c ptr size stop si tail)) tb1 d) :=
    HFrame.at HF hs1 hr1 hdf hown1
  have HI1 := HZ.on.held.inv
  have hpZ1 := hp.at H.sites hs1 hsr1 hroom1
  have hDl := (df_copy HF).2
  have hloc := AllocDyn.locals_keep HF (B := DF c) E1.keep (fun j hj ↦ hDl j (by omega)) H.locals
  have L2 := AllocDyn.locals2_keep HF (B := DF c) E1.keep (fun j hj ↦ hDl j (by omega)) H.locals2
  have PC1 : PieceCore (c.at σ1 h1 (GetKit.so (X c ptr size stop si tail)) tb1 d) :=
    PieceCore.at H.toPieceCore hs1 hr1 hdf hown1 hloc
  have hkeep1 : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ fw c p →
      d.dmem.get? p = c.m0.dmem.get? p := fun p hp hn ↦ E1.keep p hp fun h ↦ hn (df_fw HF h)
  -- The word, the hint's fields at the observe.
  have hv : AllocKit.obsW c.s (c.fp + stop) = (GetKit.sl (X c ptr size stop si tail)).1.word :=
    congrArg ProverAsm.Model.Execute.Cell.word (GetKit.observe_fst (X := X c ptr size stop si tail))
  set v := AllocKit.obsW c.s (c.fp + stop) with hvdef
  have hsz : size < 2 ^ 32 := by simpa using wordAt_lt hh.2.1
  have hpt : ptr < 2 ^ 32 := by simpa using wordAt_lt hh.1
  have htl : tail < 2 ^ 32 := by simpa using wordAt_lt hh.2.2.2.1
  have hlane : ∀ a : K, a.lane.toNat < 256 ^ 8 := fun a ↦ by simpa using a.lane.toBitVec.isLt
  have hw0 : WordAt d.dmem (c.R + 32#64) 8 v.c0.lane.toNat :=
    frame_word hA.m.known b0 (o := 32) (s := .var 24) (by decide)
      (by show (g 24).toNat = _; rw [hw.1, ← hv]; rfl) (hlane _)
  have hw1 : WordAt d.dmem (c.R + 40#64) 8 v.c1.lane.toNat :=
    frame_word hA.m.known b0 (o := 40) (s := .var 25) (by decide)
      (by show (g 25).toNat = _; rw [hw.2.1, ← hv]; rfl) (hlane _)
  have hptrW : WordAt d.dmem (c.R + 48#64) 4 ptr :=
    frame_word hA.m.known b0 (o := 48) (s := .un (.bytes 0 4) .W64 (.var 60)) (by decide)
      (by rw [Arith.Put.u32v_eval (ho.field 0 (by simp [fsK, fs])) hpt]
          exact toNat_ofNat_lt (by omega)) (by simpa using hpt)
  have htailW : WordAt d.dmem (c.R + 24#64) 4 tail :=
    frame_word hA.m.known b0 (o := 24) (s := .un (.bytes 0 4) .W64 (.var 63)) (by decide)
      (by rw [Arith.Put.u32v_eval (ho.field 3 (by simp [fsK, fs])) htl]
          exact toNat_ofNat_lt (by omega)) (by simpa using htl)
  have hrbp : reg d .rbp = v.c2.lane.toBitVec :=
    (hA.m.regs .rbp _ rfl).trans (by show g 26 = _; rw [hw.2.2, ← hv])
  have hrbx : reg d .rbx = BitVec.ofNat 64 size :=
    (hA.m.regs .rbx _ rfl).trans (Arith.Put.u32v_eval (ho.field 1 (by simp [fsK, fs])) hsz)
  have hr14 : reg d .r14 = si.lane.toBitVec :=
    (hA.m.regs .r14 _ rfl).trans (by
      show g 64 = _
      rw [ho.field 4 (by simp [fsK, fs])]; exact ofNat_lane si)
  -- The span's piece at the observe's machine.
  set z1 := c.at σ1 h1 (GetKit.so (X c ptr size stop si tail)) tb1 d with hz1
  have hP := prod_at (k := k) (stop := stop) (si := si) (w := v) HZ hloc L2 hptrW htailW hw0 hw1
    hrbp hsz hrbx hr14
  set gP := gE (XP z1 ptr size stop si tail v) with hgPdef
  have hgP : Gh (XP z1 ptr size stop si tail v) gP := hP.p.1
  have hoP := ObsKit.ogh hgP
  have hP67 : gP 67 = v.c2.lane.toBitVec := by
    rw [hoP.field 7 (by simp [fsP, fs])]; exact ofNat_lane _
  have hP66 : gP 66 = v.c1.lane.toBitVec := by
    rw [hoP.field 6 (by simp [fsP, fs])]; exact ofNat_lane _
  have hP65 : gP 65 = v.c0.lane.toBitVec := by
    rw [hoP.field 5 (by simp [fsP, fs])]; exact ofNat_lane _
  have hP64 : gP 64 = si.lane.toBitVec := by
    rw [hoP.field 4 (by simp [fsP, fs])]; exact ofNat_lane _
  have hP68 : gP 68 = addrOf FrameAddress.spillLabel := by
    rw [hoP.field 8 (by simp [fsP, fs])]
    show BitVec.ofNat 64 (addrOf FrameAddress.spillLabel).toNat = _
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have eK := AllocDyn.inK_eval (env := prod.envAt k gP d) (a := .var 67) (b := .var 66) (v := v)
    hP67 hP66
  have eS := span_eval (env := prod.envAt k gP d) hP65 hP64
  have HLP : PutKit.LPre (XP z1 ptr size stop si tail v) [] [] :=
    { toHFrame := HZ
      ex := ObsKit.X_exOk
      tlt := by show c.fp + stop < 2 ^ 28; simp only [maxCells] at hlt; omega
      frIn := PutKit.frIn_of HZ (by decide)
      osOk := by simp }
  have hgO : Gh (XP z1 ptr size stop si tail v) (gOf [] (prod.envAt k gP d)) :=
    hgP.over ObsKit.X_exOk (PutKit.lookup_none (ks := []) rfl (by decide))
  refine hpZ1.walk hP (On.roC hgP hP68 hpZ1 rfl (by decide) (hpZ1.lookup (by simp [lookupLabels, FrameAddress.spillLabel])) _) wProd ⟨rfl, trivial, trivial, trivial⟩
    ⟨fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, fun st1 hl ↦ ?_, trivial⟩
  · -- `NotInK`: the word not in `K`.
    obtain ⟨hm1, hcd, hpc1⟩ := hl
    have hc : (!(SBool.cmp .eq .W64 (.bin .or .W64 (.var 67) (.var 66)) (.lit 0)).eval
        (prod.envAt k gP d)) = true := hcd.1
    rw [eK, Bool.not_eq_true', decide_eq_false_iff_not] at hc
    obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrcx, hrsi, htag⟩ := ok_prodErr
    refine (ObsKit.err_leaf hpZ1.ok hpZ1.full hpZ1.hin (X := XP z1 ptr size stop si tail v) (fr := []) (B := afterErr2)
      (restA := [(68, 16)]) (tag := 2) hE PC1 (PutKit.frIn_of HZ (by decide)) rfl rfl rfl hP
      (fun r b n hb i hi ↦ hP.wf.mapped r b n hb i hi) hP.p rfl hm1 hpc1 rfl hok hlim (by decide)
      hcov hrsp hrdi hrcx hrsi hoP.prog htag (by decide) (by decide) rfl rfl rfl).bindR
      fun st2 h2 ↦ ?_
    rcases h2 with h2 | h2
    · refine hpZ1.walk h2 (obs_cut hpZ1 h2.p) wAfterErr2 ⟨trivial, trivial⟩ ⟨fun st3 hl ↦ ?_, trivial⟩
      obtain ⟨hm3, -, hpc3⟩ := hl
      obtain ⟨-, hEo⟩ := ObsKit.err_exit (fwRs := fwRs) (A := afterErr2) (E := exit10190)
        HZ h2 hm3 hpc3 ok_err2Exit.1 ok_err2Exit.2 rfl rfl rfl rfl rfl exit_dirty.2.1
      exact .done _ (.inr (.inl ⟨10190, by simp [AllocKit.framesExits], hpc3, _, 2,
        GetKit.so (X c ptr size stop si tail), framesE_notInK hlt hc, hrows1,
        ErrOut.of_step HF hs1 hr1 hown1 E1.saved hkeep1 (fun p h ↦ h)
          (AllocArm.errOut_lift (fun _ h ↦ fwRs_fw HZ h) hEo fun _ h ↦ h)
          fun eb h ↦ ErrAt.pos h.1⟩))
    · exact .done _ (.inr (.inr h2))
  all_goals
    obtain ⟨hm1, hcd, hpc1⟩ := hl
    have hc : (!(SBool.cmp .eq .W64 (.bin .or .W64 (.var 67) (.var 66)) (.lit 0)).eval
        (prod.envAt k gP d)) = false := hcd.2.1
    rw [eK, Bool.not_eq_false', decide_eq_true_eq] at hc
    have hinK : ProverAsm.Model.Execute.inK v = .ok v.c0 :=
      ite_eq_left_of_eq_true _ _ (eq_true hc)
    have hfr := AllocKit.framesE_ok (nf := nf) (ptr := ptr) (size := size) (tail := tail)
      (si := si) hlt hinK
    have eZ := zero_eval (env := prod.envAt k gP d) eS
  · -- The span `0`: `NotAGPower(0)`.
    have hz : (SBool.cmp .eq .W64 (.bin .and .W64 (Field.Inv.mulT (.var 65) (.var 64))
        (Field.Inv.mulT (.var 65) (.var 64))) (.lit 0)).eval (prod.envAt k gP d) = true := hcd.1
    rw [eZ, decide_eq_true_eq] at hz
    have hB := PutKit.frame_leaf HLP (A := prod) (B := zero) (restA := [(68, 16)]) rfl rfl hP
      (P' := PF (XP z1 ptr size stop si tail v) [] z1.s fun _ ↦ True) id rfl (σ := []) (lim := [])
      (p := 2) ok_prodZero.1 ok_prodZero.2 (fun q hq ↦ by cases hq) hgO hm1 hpc1
      (fresh2_none (by decide)) (fun q hq ↦ by simp [zero, mkCutE] at hq)
      (fun q hq ↦ by simp [zero, mkCutE] at hq) id
    refine hpZ1.walk hB (obs_cut hpZ1 hB.p) wZero ⟨rfl, trivial⟩ ⟨fun st2 hl ↦ ?_, trivial⟩
    obtain ⟨hm2, -, hpc2⟩ := hl
    obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrcx, hrsi, htag⟩ := ok_zeroErr
    refine (ObsKit.err_leaf hpZ1.ok hpZ1.full hpZ1.hin (X := XP z1 ptr size stop si tail v) (fr := []) (B := exit9807)
      (restA := []) (tag := 3) hE PC1 (PutKit.frIn_of HZ (by decide)) rfl rfl rfl hB
      (AllocDyn.rs_mapped HZ (B := zero) rfl hB.p.1.base hB.p.1.sa) hB.p rfl hm2 hpc2 rfl hok
      hlim (by decide) hcov hrsp hrdi hrcx hrsi (ObsKit.ogh hB.p.1).prog htag (by decide)
      (by decide) rfl rfl rfl).monoR fun st3 h3 ↦ ?_
    rcases h3 with h3 | h3
    · have hEO := AllocArm.err_at HZ (B := exit9807) rfl rfl rfl rfl h3
      refine .inr (.inl ⟨9807, by simp [AllocKit.framesExits], h3.pc, .notAGPower (v.c0 * si), 3,
        _, ?_, hrows1, ErrOut.of_step HF hs1 hr1 hown1 E1.saved hkeep1 (fun p h ↦ h) hEO
          fun eb h ↦ ErrAt.pos h.1⟩)
      rw [hfr, ite_eq_left_of_eq_true _ _ (eq_true hz)]
    · exact .inr (.inr h3)
  · -- `g_log_below`'s copy on the span.
    have hz : (SBool.cmp .eq .W64 (.bin .and .W64 (Field.Inv.mulT (.var 65) (.var 64))
        (Field.Inv.mulT (.var 65) (.var 64))) (.lit 0)).eval (prod.envAt k gP d) = false := hcd.1
    rw [eZ, decide_eq_false_iff_not] at hz
    have hfr1 := hfr.trans (ite_eq_right_of_eq_false _ _ (eq_false hz))
    obtain ⟨hw1', hrsp1, hrbx1, h151, hr121⟩ := ok_prodGlog
    -- The copy's entry: the observe's memory, R12 the span.
    have hsame : ∀ q, st1.data.dmem.get? q = d.dmem.get? q := fun q ↦
      hm1.sameOutside_within hP.wf hw1' q fun ⟨_, hq, _⟩ ↦ by cases hq
    rcases st1 with ⟨d1, pc1⟩
    obtain rfl : pc1 = _ := hpc1
    have hr1' : rspOf d1 = c.R := by
      show d1.regs.get64 .rsp = _
      rw [hm1.regs .rsp _ hrsp1]
      show (prod.envAt k gP d).base 0 + BitVec.ofInt 64 8 = c.R
      rw [(PutKit.base_rs (k := k) (B := prod) (rest := [(68, 16)]) rfl).1, hgP.base]
      exact BitVec.sub_add_cancel _ _
    have hdf1 : d1.df = false := hm1.df.trans hdf
    have hs1d := hs1.of_same hsame
    have E1' : HandlerEnd c (DF c) [.r15] d1 :=
      { rsp := hr1'
        saved := fun r hr ↦ by
          simp only [List.mem_singleton] at hr
          subst hr
          exact (hm1.regs .r15 _ h151).trans ((hP.fixed.regs .r15).trans
            (E1.saved .r15 List.mem_cons_self))
        df := hdf1
        keep := fun p hp hn ↦ (hsame p).trans (E1.keep p hp hn) }
    have HZ2 : HFrame (c.at σ1 h1 (GetKit.so (X c ptr size stop si tail)) tb1 d1) :=
      HFrame.at HF hs1d hr1' hdf1 hown1
    have hloc1 := AllocDyn.locals_keep HF (B := DF c) E1'.keep (fun j hj ↦ hDl j (by omega))
      H.locals
    have hx : reg d1 .r12 = (v.c0 * si).lane.toBitVec := (hm1.regs .r12 _ hr121).trans eS
    have hrbxS : reg d1 .rbx = BitVec.ofNat 64 size :=
      (hm1.regs .rbx _ hrbx1).trans (Arith.Put.u32v_eval (hoP.field 1 (by simp [fsP, fs])) hsz)
    have hptr1 : WordAt d1.dmem (c.R + 48#64) 4 ptr := hptrW.of_agree fun i _ ↦ hsame _
    have htail1 : WordAt d1.dmem (c.R + 24#64) 4 tail := htailW.of_agree fun i _ ↦ hsame _
    refine (GLog.AllocFrames.spec hp.code hp.ok hp.full (hp.at H.sites hs1d hsr1 hroom1).hin hF hI hcs1 HZ2 ⟨hloc1.seg, hloc1.cache, HZ2.on.held.full.g⟩
      (x := v.c0 * si) hx).bindR fun st2 h2 ↦ ?_
    rcases st2 with ⟨d2, pc2⟩
    rcases h2 with ⟨hpc2, e, s', hgl, hres, hend⟩ | ⟨hpc2, hnone, hend⟩ | h2
    · -- The logarithm `e`: the size, then the allocation path from 4242.
      rw [at_s, ← maxCells_eq] at hgl
      have he : e < maxCells := gLogBelow_some_lt _ _ maxCells hgl
      have hsr2 : SegMem.SameRanges c.s s' := by
        have := SegMem.gLogBelow_ranges (GetKit.so (X c ptr size stop si tail)) (v.c0 * si) maxCells
        rw [hgl] at this
        exact hsr1.trans this
      have hown2 := hsr2.1
      have hroom2 : Room ρ s' 1 1 := by
        have := hroom1.uses (n := 1) (k := 0) (r := 1) (j := 0) (gLogBelow_uses (GetKit.so (X c ptr size stop si tail)) (v.c0 * si) maxCells)
        rw [hgl] at this
        exact this
      have hcs2 : CacheSound s' := by
        have := hcs1.gLogBelow HI1 (v.c0 * si) (b := maxCells) (by unfold ProverAsm.Model.Hints.maxIndex maxCells; decide)
        rw [hgl] at this
        exact this
      have hrows2 : s'.seg.rows = c.s.seg.rows := by
        have := gLogBelow_rows (GetKit.so (X c ptr size stop si tail)) (v.c0 * si) maxCells
        rw [hgl] at this
        exact this.trans hrows1
      have hfr2 := hfr1.trans (AllocKit.logThen_some hgl)
      obtain ⟨σ2, h2, tb2, hs12, PC, L2', hr2, hsaved, hkeep, hk⟩ :=
        AllocDyn.after_copy H hs1d hown1 (df_copy HF).1 (df_copy HF).2 E1'
          (cp := GLog.allocFrames) (fun _ _ h ↦ h) (by simp [GLog.allocFrames]) hend hown2
      have hpZ := hp.at H.sites hs12 hsr2 hroom2
      obtain rfl : pc2 = _ := hpc2
      have hrbp2 : reg d2 .rbp = BitVec.ofNat 64 e := hres
      have hrbx2 : reg d2 .rbx = BitVec.ofNat 64 size :=
        (hend.saved .rbx (by simp [GLog.allocFrames])).trans hrbxS
      have hslot : ∀ j, j < 2800 → ¬ InRange (c.R - 8#64) 8 (c.R + BitVec.ofNat 64 j) :=
        fun j hj ↦ AllocDyn.slot_off HF hj
      have hptr2 : WordAt d2.dmem (c.R + 48#64) 4 ptr :=
        AllocDyn.word_keep HF (B := fun p ↦ InRange (c.R - 8#64) 8 p)
          (fun p hp hn ↦ hend.keep p hp hn fun h ↦ h) (o := 48) (n := 4) (by decide)
          (fun j _ _ ↦ hslot j (by omega)) hptr1
      have htail2 : WordAt d2.dmem (c.R + 24#64) 4 tail :=
        AllocDyn.word_keep HF (B := fun p ↦ InRange (c.R - 8#64) 8 p)
          (fun p hp hn ↦ hend.keep p hp hn fun h ↦ h) (o := 24) (n := 4) (by decide)
          (fun j _ _ ↦ hslot j (by omega)) htail1
      set z := c.at σ2 h2 s' tb2 d2 with hzdef
      have JA := join_at (k := k) (z := z) (stop := stop) (si := si) PC.toHFrame PC.locals L2'
        hptr2 htail2 hrbp2 hrbx2
      have hgJ := JA.p
      have hoJ := ObsKit.ogh hgJ
      set gJ := gE (XJ z ptr size stop si tail e) with hgJdef
      have he32 : e < 2 ^ 32 := by unfold maxCells at he; omega
      have hcond := joinC_eval (env := join.envAt k gJ z.m0) (size := size) (e := e) (tail := tail)
        (hoJ.field 1 (by simp [fsJ, fs])) (hoJ.field 5 (by simp [fsJ, fs]))
        (hoJ.field 3 (by simp [fsJ, fs])) hsz he32 htl
      have hsameJ : ∀ {S : SState} {st' : MachineState}, Match (join.envAt k gJ z.m0) S st'.data →
          writesWithin S [] = true → ∀ q, st'.data.dmem.get? q = d2.dmem.get? q :=
        fun hm hw q ↦ hm.sameOutside_within JA.wf hw q fun ⟨_, hq, _⟩ ↦ by cases hq
      have hgO : Gh (XJ z ptr size stop si tail e) (gOf [] (join.envAt k gJ z.m0)) :=
        hgJ.over ObsKit.X_exOk (PutKit.lookup_none (ks := []) rfl (by decide))
      refine hpZ.walk JA (On.rs hgJ hpZ rfl _) wJoin ⟨trivial, trivial, trivial⟩
        ⟨fun st' hl ↦ ?_, fun st' hl ↦ ?_, trivial⟩
      · -- Past 32 bits: `OutOfMemory`, `ExecError::new`, the exit 9580.
        obtain ⟨hm, hcd, hpc⟩ := hl
        have hc : joinC.eval (join.envAt k gJ z.m0) = true := hcd.1
        rw [hcond, Bool.not_eq_true', decide_eq_false_iff_not] at hc
        have hB : At2 k z.m0 8 (Out z) NoH oom (fun g _ ↦ Gh (XJ z ptr size stop si tail e) g)
            (gOf [] (join.envAt k gJ z.m0)) st' :=
          JA.next (B := oom) (σ := []) (p := 2) (lim := []) hm hpc ok_joinOom.1
            (fresh2_none (by decide)) (fun q hq ↦ by cases hq) (fun q hq ↦ by cases hq)
            (fun a ha ↦ .inl (covered_all (σ := []) (ex := []) (fun _ _ ↦ rfl) ok_joinOom.2
              (ha.elim (fun h ↦ by rw [List.append_nil] at h; exact h) False.elim))) hgO
        have hsame2 := hsameJ hm (FrameAddress.edgeOk2_lim ok_joinOom.1)
        refine hpZ.walk hB (On.rs hB.p hpZ rfl _) wOom ⟨rfl, trivial⟩ ⟨fun st3 hl ↦ ?_, trivial⟩
        obtain ⟨hm3, -, hpc3⟩ := hl
        obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrcx, hrsi, htag⟩ := ok_oomErr
        refine (AllocArm.err_from (z := z) hpZ hE PC (A := oom) (B := exit9580) (n := 4) rfl rfl hB
          ⟨hgO.base, hgO.sa⟩ hsame2 (PutKit.cut_rsp (B := oom) (rest := []) rfl rfl hB hgO)
          (hm.df.trans PC.on.df) (ObsKit.ogh hgO).prog hm3 hpc3 rfl hok hlim hcov hrsp hrdi hrcx
          hrsi htag rfl rfl rfl).monoR fun st4 h4 ↦ ?_
        rcases h4 with hA4 | h4
        · have hEO := AllocArm.err_at PC.toHFrame (B := exit9580) rfl rfl rfl rfl hA4
          refine .inr (.inl ⟨9580, by simp [AllocKit.framesExits], hA4.pc, .outOfMemory, 6, _,
            ?_, hrows2, ErrOut.of_step HF hs12 hr2 hown2 hsaved hkeep (fun p h ↦ h) hEO
              fun eb h ↦ ErrAt.pos h.1⟩)
          rw [hfr2, ite_eq_right_of_eq_false _ _ (eq_false hc)]
        · exact .inr (.inr h4)
      · -- `size · e + tail`, then the allocation path.
        obtain ⟨hm, hcd, hpc⟩ := hl
        have hc : joinC.eval (join.envAt k gJ z.m0) = false := hcd.1
        rw [hcond, Bool.not_eq_false', decide_eq_true_eq] at hc
        obtain ⟨hw3, hrsp3, h153, hr123⟩ := ok_joinPath
        have he3 : ∀ q, st'.data.dmem.get? q = d2.dmem.get? q := hsameJ hm hw3
        rcases st' with ⟨d3, pc3⟩
        obtain rfl : pc3 = _ := hpc
        have hs13 := hs12.of_same he3
        have hr3 : rspOf d3 = c.R := by
          show d3.regs.get64 .rsp = _
          rw [hm.regs .rsp _ hrsp3]
          show (join.envAt k gJ z.m0).base 0 + BitVec.ofInt 64 8 = c.R
          rw [(PutKit.base_rs (k := k) (B := join) (rest := []) rfl).1, hgJ.base]
          exact BitVec.sub_add_cancel _ _
        have hdf3 : d3.df = false := hm.df.trans PC.on.df
        have hloc3 := AllocDyn.locals_keep HF (d := d2.dmem) (d' := d3.dmem) (B := fun _ ↦ False)
          (fun p _ _ ↦ he3 p) (fun _ _ h ↦ h) PC.locals
        have L23 := AllocDyn.locals2_keep HF (d := d2.dmem) (d' := d3.dmem) (B := fun _ ↦ False)
          (fun p _ _ ↦ he3 p) (fun _ _ h ↦ h) L2'
        have PC3 : PieceCore (c.at σ2 h2 s' tb2 d3) :=
          PieceCore.at H.toPieceCore hs13 hr3 hdf3 hown2 hloc3
        have PP : Alloc.PathPre (c.at σ2 h2 s' tb2 d3) ptr (size * e + tail) nf :=
          { PC3 with
            r12 := by
              have e12 : reg d3 .r12 = sizeS.eval (join.envAt k gJ z.m0) := hm.regs .r12 _ hr123
              show ((reg d3 .r12).setWidth 32).toNat = _
              rw [e12]
              exact size_eval (hoJ.field 1 (by simp [fsJ, fs])) (hoJ.field 5 (by simp [fsJ, fs]))
                (hoJ.field 3 (by simp [fsJ, fs])) hsz he32 htl hc.1 hc.2
            locals2 := L23
            alloc := ⟨hptr2.of_agree fun i _ ↦ he3 _,
              (AllocDyn.word_keep HF hk (o := 524) (n := 4) (by decide)
                (fun j h1 h2 ↦ fun h ↦ h.elim (df_none HF (by omega) (by omega))
                  (AllocDyn.slot_off HF (by omega))) H.nfW).of_agree fun i _ ↦ he3 _⟩ }
        have hsaved3 : ∀ r ∈ kept, reg d3 r = reg c.m0 r := fun r hr ↦ by
          simp only [kept, List.mem_singleton] at hr
          subst hr
          exact (hm.regs .r15 _ h153).trans ((JA.fixed.regs .r15).trans
            (hsaved .r15 (by simp [kept])))
        have hkeep3 : ∀ p, InRange (frameReg c.R).1 (frameReg c.R).2 p → ¬ fw c p →
            d3.dmem.get? p = c.m0.dmem.get? p := fun p hp hn ↦ (he3 p).trans (hkeep p hp hn)
        have hfr3 : AllocKit.framesE c.s c.fp nf ptr size stop si tail =
            AllocKit.allocE s' c.fp nf ptr (size * e + tail) := by
          rw [hfr2, ite_eq_left_of_eq_true _ _ (eq_true hc)]
        refine (Alloc.path_spec (c := c.at σ2 h2 s' tb2 d3) (hp.at H.sites hs13 hsr2 hroom2) hE hI hcs2 hO hG hSp PP).monoR
          fun st4 h4 ↦ ?_
        rcases h4 with ⟨hpc4, hfp, hnf, hN, hNF⟩ | ⟨hpc4, hfp, hEO⟩ | ⟨hpc4, hfp, hnf, hEO⟩ | h4
        · refine .inl ⟨hpc4, nf + (size * e + tail), _, ?_, HandlerNext.of_step HF hs13 hr3 hown2
            hsaved3 hkeep3 (fun p h ↦ .inl h) hN, hNF⟩
          refine hfr3.trans ?_
          unfold AllocKit.allocE
          rw [ite_eq_left_of_eq_true _ _ (eq_true (show c.fp + ptr < maxCells from hfp)),
            ite_eq_left_of_eq_true _ _ (eq_true hnf)]
          rfl
        · refine .inr (.inl ⟨9593, by simp [AllocKit.framesExits], hpc4, .outOfMemory, 6, s', ?_,
            hrows2, ErrOut.of_step HF hs13 hr3 hown2 hsaved3 hkeep3 (fun p h ↦ .inl h) hEO
              fun eb h ↦ ErrAt.pos h.1.1⟩)
          refine hfr3.trans ?_
          unfold AllocKit.allocE
          rw [ite_eq_right_of_eq_false _ _
            (eq_false (show ¬ c.fp + ptr < maxCells from Nat.not_lt.2 hfp))]
        · refine .inr (.inl ⟨9580, by simp [AllocKit.framesExits], hpc4, .outOfMemory, 6, s', ?_,
            hrows2, ErrOut.of_step HF hs13 hr3 hown2 hsaved3 hkeep3 (fun p h ↦ .inl h) hEO
              fun eb h ↦ ErrAt.pos h.1⟩)
          refine hfr3.trans ?_
          unfold AllocKit.allocE
          rw [ite_eq_left_of_eq_true _ _ (eq_true (show c.fp + ptr < maxCells from hfp)),
            ite_eq_right_of_eq_false _ _ (eq_false (Nat.not_le.2 hnf))]
        · exact .inr (.inr h4)
    · -- No logarithm: `NotAGPower(x · start_inverse)`.
      rw [at_s, ← maxCells_eq] at hnone hend
      -- Generalize a concrete `gLogBelow` result before using its machine: the kernel evaluates
      -- `.2`.
      have hnone' : ((GetKit.so (X c ptr size stop si tail)).gLogBelow (v.c0 * si)
          maxCells).1 = none := hnone
      generalize hq : (GetKit.so (X c ptr size stop si tail)).gLogBelow (v.c0 * si) maxCells = q
        at hend
      obtain ⟨o, s2⟩ := q
      change GLog.GLogEnd _ _ s2 d2 at hend
      have hsr2 : SegMem.SameRanges c.s s2 := by
        have := SegMem.gLogBelow_ranges (GetKit.so (X c ptr size stop si tail)) (v.c0 * si) maxCells
        rw [hq] at this
        exact hsr1.trans this
      have hown2 := hsr2.1
      have hroom2 : Room ρ s2 1 1 := by
        have := hroom1.uses (n := 1) (k := 0) (r := 1) (j := 0) (gLogBelow_uses (GetKit.so (X c ptr size stop si tail)) (v.c0 * si) maxCells)
        rw [hq] at this
        exact this
      have hrows2 : s2.seg.rows = c.s.seg.rows := by
        have := gLogBelow_rows (GetKit.so (X c ptr size stop si tail)) (v.c0 * si) maxCells
        rw [hq] at this
        exact this.trans hrows1
      obtain ⟨σ2, h2, tb2, hs12, PC, L2', hr2, hsaved, hkeep, -⟩ :=
        AllocDyn.after_copy H hs1d hown1 (df_copy HF).1 (df_copy HF).2 E1'
          (cp := GLog.allocFrames) (fun _ _ h ↦ h) (by simp [GLog.allocFrames]) hend hown2
      have hpZ := hp.at H.sites hs12 hsr2 hroom2
      obtain rfl : pc2 = _ := hpc2
      have hM := AllocDyn.rs_at (k := k) (ptr := 0) (size := 0) PC.toHFrame PC.locals L2'
        (B := miss) rfl rfl rfl rfl rfl rfl rfl rfl
      have hg0 := PutKit.gE_gh (X := AllocDyn.X (c.at σ2 h2 s2 tb2 d2) 0 0) PC.toHFrame
        ObsKit.X_exOk
      refine hpZ.walk hM (On.fs hpZ rfl hM.p.1 hM.p.2 _) wMiss ⟨rfl, trivial⟩ ⟨fun st3 hl ↦ ?_, trivial⟩
      obtain ⟨hm3, -, hpc3⟩ := hl
      obtain ⟨hok, hlim, hcov, hrsp, hrdi, hrcx, hrsi, htag⟩ := ok_missErr
      refine (AllocArm.err_from (z := c.at σ2 h2 s2 tb2 d2) hpZ hE PC (A := miss) (B := afterErr3)
        (n := 32) rfl rfl hM hM.p (fun _ ↦ rfl) PC.rsp PC.on.df (ObsKit.ogh hg0).prog hm3 hpc3 rfl
        hok hlim hcov hrsp hrdi hrcx hrsi htag rfl rfl rfl).bindR fun st4 h4 ↦ ?_
      rcases h4 with hA4 | h4
      · refine hpZ.walk hA4 (obs_cut hpZ hA4.p) wAfterErr3 ⟨trivial, trivial⟩ ⟨fun st5 hl ↦ ?_, trivial⟩
        obtain ⟨hm5, -, hpc5⟩ := hl
        have hEO := AllocArm.err_exit PC.toHFrame (A := afterErr3) (E := exit9580) hA4 hm5 hpc5
          ok_err3Exit.1 ok_err3Exit.2 rfl rfl rfl rfl rfl rfl
        exact .done _ (.inr (.inl ⟨9580, by simp [AllocKit.framesExits], hpc5,
          .notAGPower (v.c0 * si), 3, _, hfr1.trans (AllocKit.logThen_none hnone'), hrows2,
          ErrOut.of_step HF hs12 hr2 hown2 hsaved hkeep (fun p h ↦ h) hEO
            fun eb h ↦ ErrAt.pos h.1⟩))
      · exact .done _ (.inr (.inr h4))
    · exact .done _ (.inr (.inr h2))

/-- **`AllocFrames`' contract** (`AllocKit.FramesSpec`). -/
theorem frames_spec (hp : On ρ k c) (hroom : Room ρ c.s 2 1) (hE : ExecErrorNewE ρ c.rt c.S)
    (hI : CacheInsertE ρ c.rt c.S) (hcs : CacheSound c.s) (hO : OverE ρ c.rt c.S)
    (hG : GrowOneE ρ ProverAsm.Statement.RawVec.eventGrowOneSym 32 8
      c.rt c.S) (hSp : SpreadE ρ c.rt c.S) (hF : FindE ρ c.rt c.S) (H : Pre c nf) (hh : FramesAt c.m0.dmem c.q ptr size stop si tail) :
    AllocKit.FramesSpec ρ k c ptr size stop nf si tail :=
  (to_obs hp hE hO hG H hh).bindR fun _ h ↦ h.elim (fun h ↦ .done _ h)
    fun ⟨hlt, hA⟩ ↦ obs_end hp hroom hE hI hcs hO hG hSp hF H hh hlt hA

#guard_axioms frames_spec


end

end ProverX64V3Clmul.Execute.SegWalk.AllocFrames
