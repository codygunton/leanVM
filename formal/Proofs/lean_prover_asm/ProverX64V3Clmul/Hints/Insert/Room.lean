module

public import ProverX64V3Clmul.Hints.Insert.Entry
public import ProverAsm.Runtime.X64.CallRule
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# `Index::insert` with room for the key (x86-64)

`entry_step`: the entry walk, by the growth check (`2 (len + 1) ≤ n`): with room, the probe's start
with the table as at the entry; past half full, `malloc`'s call (the caller's continuation), or
`capacity_overflow` from `2 ^ 58` slots on. `post_of_done`: the probe's return is `InsertPost`.
-/

namespace ProverX64V3Clmul.Hints.Insert

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Model.Hints
open ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.KeccakGkr LeanVM.Parameters
open ProverX64V3Clmul.Execute.IndexInsert

set_option Elab.async false

@[expose] public section

/-- `2 (len + 1)` as the code computes it. -/
def roomA : Sym := .bin .add .W64 (.bin .mul .W64 (.load 1 48 8) (.lit 2)) (.lit 2)

/-- The growth check: `2 (len + 1) ≤ n`. -/
def roomC : SBool :=
  .or (.cmp .ult .W64 roomA (.load 1 16 8)) (.cmp .eq .W64 roomA (.load 1 16 8))

end

public section

variable [Host] {C : RunCfg} {rt : Runtime} {S : Nat} {σ : RtState} {hc : IndexHdr} {t : Index}
  {m0 : MachineData} {k : Nat}

/-- The growth check's value, from the length and the slot count. -/
theorem roomC_eval {E : Env} {len n : Nat} (hl : E.load 1 48 8 = BitVec.ofNat 64 len)
    (hn : E.load 1 16 8 = BitVec.ofNat 64 n) (hlen : 2 * len ≤ n) (hn64 : n < 2 ^ 63) :
    roomC.eval E = decide (2 * (len + 1) ≤ n) := by
  have ha : roomA.eval E = BitVec.ofNat 64 (2 * (len + 1)) := by
    show BinOp.apply .add .W64 (BinOp.apply .mul .W64 (E.load 1 48 8) (BitVec.ofNat 64 2))
      (BitVec.ofNat 64 2) = _
    simp only [BinOp.apply, low_W64, ext_W64, hl]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat, Width.bits]
    omega
  show ((roomA.eval E).ult (E.load 1 16 8) || (roomA.eval E == E.load 1 16 8)) = _
  rw [ha, hn]
  by_cases h : 2 * (len + 1) ≤ n
  · rw [decide_eq_true h]
    rcases Nat.lt_or_eq_of_le h with h | h
    · simp only [BitVec.ult, BitVec.toNat_ofNat, Bool.or_eq_true, decide_eq_true_eq]
      left; omega
    · rw [h]; simp
  · rw [decide_eq_false h]
    simp only [BitVec.ult, BitVec.toNat_ofNat, Bool.or_eq_false_iff, decide_eq_false_iff_not,
      beq_eq_false_iff_ne, ne_eq]
    refine ⟨by omega, fun he ↦ h ?_⟩
    have := congrArg BitVec.toNat he
    simp only [BitVec.toNat_ofNat] at this
    omega

omit [Host] in
/-- The slot count of a well-formed table, at least `2`. -/
theorem two_le_size {t : Index} (hwf : t.WF) : 2 ≤ t.slots.size := by
  obtain ⟨e, he, hn⟩ := hwf.pow
  rw [hn]
  calc 2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) he

/-- The entry's walk leaf at `tC`'s TF: the table as at the entry. -/
theorem room_edge (hpre : BasePre rt S σ hc t m0)
    (hroom : 2 * (t.len + 1) ≤ t.slots.size) {st' : MachineState}
    (hm : Match (entryC.envAt k (g0 m0) m0) wE.S0 st'.data) (hpc : st'.pc = Host.addrOf (k + 115)) :
    AtI k S σ m0 (hc.blocks t.slots.size) tC
      (TF rt S σ m0 (hc.blocks t.slots.size) (· = σ) hc t)
      (gOf (σT (.var Reg64.rdx.idx)) (entryC.envAt k (g0 m0) m0)) st' := by
  have hA := entry_at (k := k) hpre
  obtain ⟨hrt, hdf, hidx, hwf, ⟨hbl, hmap0, hdisj, hno, hga⟩, hx0, hnew⟩ := hpre
  have G := geo_of hdisj hrt.1.1
  have := G.rs; have := G.r8; have := G.a; have := G.sl; have := G.t
  have hIF : insertFrame = 80 := rfl
  set E := entryC.envAt k (g0 m0) m0 with hE
  set g' := gOf (σT (.var Reg64.rdx.idx)) E with hg'
  have hb1 : E.base 1 = aOf m0 := g0_a
  obtain ⟨l8, l16, l32, -, -⟩ := idx_loads hb1 hidx
  have hhn : hhOf t m0 < t.slots.size := home_fst_lt hwf.pow _
  have hnl : t.slots.size ≤ 2 ^ 60 := by omega
  have hx : E.vars Reg64.rsi.idx = (xOf m0).lane.toBitVec := hA.fixed.regs .rsi
  have hhome : (homeOf (.load 1 16 8)).eval E = BitVec.ofNat 64 (hhOf t m0) :=
    homeOf_eval l16 hx hwf.pow (by omega)
  have h16 : 16 * hhOf t m0 < 2 ^ 64 := by omega
  -- The ghosts the edge gives.
  have h21 : g' 21 = BitVec.ofNat 64 t.slots.size := l16
  have h22 : g' 22 = reg m0 .rdx := hA.fixed.regs .rdx
  have h23 : g' 23 = hc.tags + BitVec.ofNat 64 (hhOf t m0) := by
    show BinOp.apply .add .W64 (E.load 1 32 8) ((homeOf (.load 1 16 8)).eval E) = _
    rw [l32, hhome]; simp only [BinOp.apply, low_W64, ext_W64]
  have h24 : g' 24 = hc.slots + BitVec.ofNat 64 (16 * hhOf t m0) := by
    show BinOp.apply .add .W64 (E.load 1 8 8)
      ((Sym.bin .shl .W64 (homeOf (.load 1 16 8)) (.lit 4)).eval E) = _
    rw [l8, eval_shl4 hhome h16]; simp only [BinOp.apply, low_W64, ext_W64]
  have h17 : g' 17 = rspOf m0 - 80#64 := g0_17
  have hrdi : g' Reg64.rdi.idx = aOf m0 := g0_a
  have hrsi : g' Reg64.rsi.idx = (xOf m0).lane.toBitVec := hx
  -- Memory changed only in the frame.
  have hk : Kept m0.dmem st'.data.dmem := hm.kept_ro hA.wf
  have hso : SameOutside m0.dmem st'.data.dmem (InLim E lim0) :=
    hm.sameOutside_within hA.wf wE_S0_writes
  have hr0 : E.regions[0]? = some (rspOf m0 - 80#64, 88) := by rw [← g0_17]; rfl
  have hfr : ∀ q, InLim E lim0 q → InRange (rspOf m0 - 80#64) 88 q ∧
      (rspOf m0).toNat - 80 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat := by
    rintro q ⟨pr, hpr, b, sz, hb, hlo, hhi⟩
    rw [show lim0 = [(0, 0, 80)] from rfl, List.mem_singleton] at hpr
    subst hpr
    rw [hr0, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have h80 : (rspOf m0 - 80#64).toNat = (rspOf m0).toNat - 80 := toNat_sub_of_le (by omega)
    dsimp only at hlo hhi
    rw [h80] at hlo hhi
    refine ⟨?_, by omega, by omega⟩
    rw [Runtime.inRange_iff (by rw [h80]; omega), h80]; omega
  have hagree : ∀ q, InRange (aOf m0) indexBytes q ∨ InRegions (hc.blocks t.slots.size) q →
      st'.data.dmem.get? q = m0.dmem.get? q := fun q hq ↦ hso q fun hl ↦ by
    have := (hfr q hl).2
    rcases hq with hq | hq
    · rw [Runtime.inRange_iff G.a] at hq
      have := G.a_st; omega
    · have := inRegions_blocks G.sl G.t hq
      have := G.sl_st; have := G.t_st; omega
  have hidx' : IndexAt st'.data.dmem (aOf m0) hc t := IndexAt.of_agree hidx hagree
  have hctx : Ctx rt S σ m0 (hc.blocks t.slots.size) (· = σ) hc t g' st'.data := by
    refine ⟨hm.df.trans hdf.df, h21, by rw [h22], hwf, hroom, hrt.1.1, hx0, hnew, hdisj,
      fun p hp ↦ .inr (.inr hp), σ, rfl, ?_, ?_, hno, hmap0.of_kept hk, holeKept_of_match hA.wf rfl hm⟩
    · refine (Frame.of_writes hrt hk hso fun p hp ↦ (frame_stack G (hfr p hp).1).1).mono
        (fun p hp ↦ ?_) (fun p hp ↦ hp.elim)
      have := hfr p hp
      have hst : (rspOf m0 - BitVec.ofNat 64 (S + insertFrame)).toNat =
          (rspOf m0).toNat - (S + insertFrame) := toNat_sub_of_le (by omega)
      show InRange _ _ p
      rw [Runtime.inRange_iff (by rw [hst]; omega), hst]; omega
    · exact fun b hb ↦ ⟨(hbl b hb).1, (hbl b hb).2.1.of_kept hk, (hbl b hb).2.2⟩
  -- The new regions: the tag byte and the home slot, in the table's blocks.
  have hT : (hc.tags + BitVec.ofNat 64 (hhOf t m0)).toNat = hc.tags.toNat + hhOf t m0 :=
    toNat_off (by omega)
  have hS : (hc.slots + BitVec.ofNat 64 (16 * hhOf t m0)).toNat =
      hc.slots.toNat + 16 * hhOf t m0 := toNat_off (by omega)
  have h80 : (rspOf m0 - 80#64).toNat = (rspOf m0).toNat - 80 := toNat_sub_of_le (by omega)
  have hregs : ∀ r b n, (tC.regions g')[r]? = some (b, n) →
      (r = 0 ∧ b.toNat = (rspOf m0).toNat - 80 ∧ n = 88) ∨ (r = 1 ∧ b.toNat = (aOf m0).toNat ∧ n = 56) ∨
      (r = 2 ∧ b = hc.tags + BitVec.ofNat 64 (hhOf t m0) ∧ n = 1) ∨
      (r = 3 ∧ b = hc.slots + BitVec.ofNat 64 (16 * hhOf t m0) ∧ n = 16) := by
    intro r b n hb
    have hb' : (tC.rs[r]?).map (fun p ↦ (g' p.1, p.2)) = some (b, n) := by
      rw [← Cut.regions_get]; exact hb
    rw [show tC.rs = [(17, 88), (Reg64.rdi.idx, 56), (23, 1), (24, 16)] from rfl] at hb'
    match r, hb' with
    | 0, hb' => simp at hb'; exact .inl ⟨rfl, by rw [← hb'.1, h17, h80], hb'.2.symm⟩
    | 1, hb' => simp at hb'; exact .inr (.inl ⟨rfl, by rw [← hb'.1, hrdi], hb'.2.symm⟩)
    | 2, hb' => simp at hb'; exact .inr (.inr (.inl ⟨rfl, by rw [← hb'.1, h23], hb'.2.symm⟩))
    | 3, hb' => simp at hb'; exact .inr (.inr (.inr ⟨rfl, by rw [← hb'.1, h24], hb'.2.symm⟩))
    | r + 4, hb' => simp at hb'
  have hmS : (hc.slots, 16 * t.slots.size) ∈ hc.blocks t.slots.size := List.mem_cons_self ..
  have hmT : (hc.tags, t.slots.size) ∈ hc.blocks t.slots.size :=
    List.mem_cons_of_mem _ (List.mem_cons_self ..)
  have hfresh : Fresh2 m0 st'.data (OutI S σ m0 (hc.blocks t.slots.size)) tC g' 2 := by
    intro r hr b n hb
    have hap : ∀ r2 b2 n2, r2 ≠ r → (tC.regions g')[r2]? = some (b2, n2) →
        b.toNat + n ≤ b2.toNat ∨ b2.toNat + n2 ≤ b.toNat := by
      intro r2 b2 n2 hne h2
      have := G.a_st; have := G.sl_st; have := G.t_st; have := G.a_sl; have := G.a_t
      have := G.sl_t
      rcases hregs r b n hb with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · omega
      · omega
      all_goals
        rcases hregs r2 b2 n2 h2 with ⟨rfl, h, rfl⟩ | ⟨rfl, h, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
          ⟨rfl, rfl, rfl⟩ <;> first | exact absurd rfl hne | (rw [hT] at *; rw [hS] at *; omega)
    rcases hregs r b n hb with ⟨rfl, -, -⟩ | ⟨rfl, -, -⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · omega
    · omega
    · have hin : ∀ i < 1, InRange hc.tags t.slots.size
          (hc.tags + BitVec.ofNat 64 (hhOf t m0) + BitVec.ofNat 64 i) := fun i hi ↦ by
        rw [Runtime.inRange_iff G.t, toNat_off (by rw [hT]; omega), hT]; omega
      exact ⟨fun i hi ↦ mapped_at ((hbl _ hmT).2.1.of_kept hk) (hin i hi),
        by unfold NoWrap; rw [hT]; omega, fun r2 b2 n2 hne h2 _ ↦ hap r2 b2 n2 hne h2,
        fun hnb ↦ absurd (by decide) hnb, fun _ i hi ↦ .inl (.inr (.inr ⟨_, hmT, hin i hi⟩))⟩
    · have hin : ∀ i < 16, InRange hc.slots (16 * t.slots.size)
          (hc.slots + BitVec.ofNat 64 (16 * hhOf t m0) + BitVec.ofNat 64 i) := fun i hi ↦ by
        rw [Runtime.inRange_iff G.sl, toNat_off (by rw [hS]; omega), hS]; omega
      exact ⟨fun i hi ↦ mapped_at ((hbl _ hmS).2.1.of_kept hk) (hin i hi),
        by unfold NoWrap; rw [hS]; omega, fun r2 b2 n2 hne h2 _ ↦ hap r2 b2 n2 hne h2,
        fun hnb ↦ absurd (by decide) hnb, fun _ i hi ↦ .inl (.inr (.inr ⟨_, hmS, hin i hi⟩))⟩
  -- The aliases at `tC`.
  have hb1' : (tC.envAt k g' st'.data).base 1 = aOf m0 := hrdi
  obtain ⟨l8', -, l32', -, -⟩ := idx_loads hb1' hidx'
  have hhome' : homeS.eval (tC.envAt k g' st'.data) = BitVec.ofNat 64 (hhOf t m0) :=
    homeS_eval h21 hrsi hwf.pow (by omega)
  have hsh : (Sym.bin .shl .W64 homeS (.lit 4)).eval (tC.envAt k g' st'.data) =
      BitVec.ofNat 64 (16 * hhOf t m0) := eval_shl4 hhome' h16
  have hal : ∀ q ∈ tC.aliases, q.1.eval (tC.envAt k g' st'.data) =
      (tC.envAt k g' st'.data).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
    have hb2 : (tC.envAt k g' st'.data).base 2 = g' 23 := rfl
    have hb3 : (tC.envAt k g' st'.data).base 3 = g' 24 := rfl
    have h0 : BitVec.ofInt 64 (0 : Int) = 0#64 := rfl
    intro q hq
    simp only [tC, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · show BinOp.apply .add .W64 ((tC.envAt k g' st'.data).load 1 32 8) (homeS.eval _) = _
      rw [l32', hhome', hb2, h23, h0, BitVec.add_zero]; simp only [BinOp.apply, low_W64, ext_W64]
    · show BinOp.apply .add .W64 ((tC.envAt k g' st'.data).load 1 8 8)
        ((Sym.bin .shl .W64 homeS (.lit 4)).eval _) = _
      rw [l8', hsh, hb3, h24, h0, BitVec.add_zero]; simp only [BinOp.apply, low_W64, ext_W64]
    · show BinOp.apply .add .W64 ((Sym.bin .shl .W64 homeS (.lit 4)).eval _)
        ((tC.envAt k g' st'.data).load 1 8 8) = _
      rw [l8', hsh, hb3, h24, h0, BitVec.add_zero]; simp only [BinOp.apply, low_W64, ext_W64]
      exact BitVec.add_comm _ _
  have hcov : ∀ a, InLim E (entryC.dirty ++ lim0) a ∨ HI S σ m0 (hc.blocks t.slots.size) (g0 m0) a →
      InLim (tC.envAt k g' st'.data) tC.dirty a ∨ HI S σ m0 (hc.blocks t.slots.size) g' a := by
    intro a h
    rcases h with h | h
    · exact .inl (covered_all (ex := []) (fun _ _ ↦ rfl) ok_wE_T.2 h)
    · exact .inr h
  have hpc' : st'.pc = Host.addrOf (k + tC.i) := hpc
  exact hA.nextF (k0 := 18) (σ := σT (.var Reg64.rdx.idx)) (p := 2) (lim := lim0) (B := tC)
    (H' := HI S σ m0 (hc.blocks t.slots.size))
    (P' := TF rt S σ m0 (hc.blocks t.slots.size) (· = σ) hc t) hm hpc' ok_wE_T.1 hfresh hal
    (fun q hq ↦ by cases hq) hcov ⟨hctx, hidx'⟩

/-- The entry's regions are the run's. -/
theorem entry_in (hC : C.OkW) (hac : InsIn C S m0) (hpre : BasePre rt S σ hc t m0) {d : DataMem} :
    entryC.In (C.Rd d) (C.Wr d) (g0 m0) := by
  intro r b n hb i hi
  rcases entry_regions0 (k := 0) (d := m0) hb with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨h2, h4, rfl, l, hl, rfl⟩
  · exact (hac.frame hC hpre.1.1.1 hpre.1.1.2.1 hi d).imp_right fun h _ ↦ h
  · exact (hac.idx _ (inRange_off0 hi) d).imp_right fun h _ ↦ h
  · refine ⟨hC.got d l (syms_rt hl) (fun h ↦ by subst h; exact absurd hl (by decide)) _ (inRange_off0 hi), fun h ↦ absurd ?_ h⟩
    show r ∈ [2, 3, 4]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega

/-- **The entry's walk**: with room, the probe's start; past half full, `malloc`'s call, or
`capacity_overflow` from `2 ^ 58` slots on. -/
theorem entry_step (hC : C.OkW) (hac : InsIn C S m0) (hp : Placed code k) (hpre : BasePre C.rt S σ hc t m0) {R : MachineState → Prop}
    (hstop : t.slots.size < 2 * (t.len + 1) → 2 ^ 58 ≤ t.slots.size → ∀ st', AtStop st' → R st')
    (hroom : 2 * (t.len + 1) ≤ t.slots.size → ∀ g st',
      AtI k S σ m0 (hc.blocks t.slots.size) tC
        (TF C.rt S σ m0 (hc.blocks t.slots.size) (· = σ) hc t) g st' →
      Eventually C.tr R st')
    (hgrow : t.slots.size < 2 * (t.len + 1) → t.slots.size < 2 ^ 58 → ∀ st',
      Match (entryC.envAt k (g0 m0) m0) wE.S2 st'.data →
      Stop.Ok (entryC.envAt k (g0 m0) m0) k st' (.call "malloc" 28) →
      Eventually C.tr R st') :
    Eventually C.tr R ⟨m0, Host.addrOf k⟩ := by
  have hA := entry_at (k := k) hpre
  obtain ⟨hrt, -, hidx, hwf, ⟨-, -, hdisj, -, -⟩, -, -⟩ := id hpre
  have G := geo_of hdisj hrt.1.1
  have hb1 : (entryC.envAt k (g0 m0) m0).base 1 = aOf m0 := g0_a
  obtain ⟨-, l16, -, -, l48⟩ := idx_loads hb1 hidx
  have hn2 := two_le_size hwf
  have hnl : t.slots.size < 2 ^ 63 := by have := G.sl; omega
  have hc0 := roomC_eval (E := entryC.envAt k (g0 m0) m0) l48 l16 hwf.load hnl
  refine At2.walkE hC.toOk hp hA (entry_in hC hac hpre) wE ⟨trivial, trivial, rfl, trivial, trivial⟩
    ⟨fun st' ⟨hm, hcs, hpc⟩ ↦ ?_, fun st' ⟨hm, hcs, hpc⟩ ↦ ?_, fun st' ⟨hm, hcs, hpc⟩ ↦ ?_,
      fun st' ⟨hm, hcs, hpc⟩ ↦ ?_, trivial⟩
  · have hr : 2 * (t.len + 1) ≤ t.slots.size := by
      have : roomC.eval (entryC.envAt k (g0 m0) m0) = true := hcs.1
      rw [hc0] at this; exact of_decide_eq_true this
    exact hroom hr _ _ (room_edge hpre hr hm hpc)
  · exfalso
    have : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 1 16 8) (.load 1 16 8)) (.lit 0)).eval
        (entryC.envAt k (g0 m0) m0) = true := hcs.1
    simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.and_self,
      l16, beq_iff_eq] at this
    have := congrArg BitVec.toNat this
    simp only [BitVec.toNat_ofNat] at this
    omega
  · have hg : t.slots.size < 2 * (t.len + 1) := by
      have : roomC.eval (entryC.envAt k (g0 m0) m0) = false := hcs.2.2.1
      rw [hc0] at this; exact Nat.lt_of_not_le (of_decide_eq_false this)
    have h58 : t.slots.size < 2 ^ 58 := by
      have : (SBool.cmp .eq .W64 (.bin .shr .W64 (.load 1 16 8) (.lit 58)) (.lit 0)).eval
          (entryC.envAt k (g0 m0) m0) = true := hcs.2.1
      simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, l16,
        beq_iff_eq] at this
      have := congrArg BitVec.toNat this
      rw [show shiftCount .W64 (BitVec.ofNat 64 58) = 58 from rfl] at this
      change ((BitVec.ofNat 64 t.slots.size >>> 58).toNat = (0#64).toNat) at this
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.shiftRight_eq_div_pow] at this
      have hsl := G.sl
      have h1 : t.slots.size % 2 ^ 64 = t.slots.size := Nat.mod_eq_of_lt (by omega)
      rw [h1] at this
      rcases Nat.div_eq_zero_iff.mp this with h | h
      · exact absurd h (by positivity)
      · exact h
    exact hgrow hg h58 st' hm hpc
  · have hg : t.slots.size < 2 * (t.len + 1) := by
      have : roomC.eval (entryC.envAt k (g0 m0) m0) = false := hcs.2.1
      rw [hc0] at this; exact Nat.lt_of_not_le (of_decide_eq_false this)
    have h58 : 2 ^ 58 ≤ t.slots.size := by
      have : (SBool.cmp .eq .W64 (.bin .shr .W64 (.load 1 16 8) (.lit 58)) (.lit 0)).eval
          (entryC.envAt k (g0 m0) m0) = false := hcs.1
      simp only [SBool.eval, CmpOp.apply, Sym.eval, BinOp.apply, low_W64, ext_W64, l16,
        beq_eq_false_iff_ne] at this
      rw [show shiftCount .W64 (BitVec.ofNat 64 58) = 58 from rfl] at this
      refine Nat.le_of_not_lt fun hlt ↦ this (BitVec.eq_of_toNat_eq ?_)
      change (BitVec.ofNat 64 t.slots.size >>> 58).toNat = (0#64).toNat
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega), Nat.div_eq_of_lt hlt,
        Nat.zero_mod]
    exact (stop_leaf hC hp hA rfl (fun i hi ↦ by rw [g0_17]; exact hac.frame hC hrt.1.1 hrt.1.2.1 (by omega)) hm wE_S3_rsp s18
        hpc).monoR
      fun _ h ↦ hstop hg h58 _ ⟨_, by simp [stopEntries], h.1⟩

omit [Host] in
/-- `place` keeps the slot count. -/
theorem place_size (t : Index) (x : K) (kk : Nat) : (t.place x kk).slots.size = t.slots.size := by
  simp only [Index.place, Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]

/-- **The probe's return is the contract's**, with room for the key: the table placed in its blocks,
the runtime's state the entry's. -/
theorem post_of_done (hpre : BasePre rt S σ hc t m0) (hroom : 2 * (t.len + 1) ≤ t.slots.size)
    {st : MachineState} (h : DoneI rt S σ m0 (hc.blocks t.slots.size) (· = σ) hc t st) :
    st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧ InsertPost rt S σ hc t m0 st.data := by
  obtain ⟨hpc, hsp, hsv, hdf, hidx, σc, rfl, hF, hbl, hno, -, hhk⟩ := h
  refine ⟨hpc, hsp, hdf, σc, hc, post_rel hsv hF, hno, ?_, ?_,
    .inr rfl, ⟨.inl ?_, hhk⟩⟩
  · show IndexAt _ _ _ (t.insert (xOf m0) (kOf m0))
    rw [Index.insert_of_room hroom]; exact hidx
  · intro b
    rw [Index.insert_of_room hroom, place_size]
    constructor
    · intro hb
      by_cases hbo : b ∈ hc.blocks t.slots.size
      · exact .inr hbo
      · exact .inl ⟨hb, hbo⟩
    · rintro (h | hb)
      · exact h.1
      · exact (hbl b hb).1
  · show hc.blocks (t.insert (xOf m0) (kOf m0)).slots.size = hc.blocks t.slots.size
    rw [Index.insert_of_room hroom, place_size]

/-- **`Index::insert` from its entry**: with room for the key, the contract; past half full, the
caller's continuation at `malloc`'s call, or `capacity_overflow` from `2 ^ 58` slots on. A run that does
not return is in `Stp`. -/
theorem insert_run (hC : C.OkW) (hac : InsIn C S m0) (hp : Placed code k) (hpre : BasePre C.rt S σ hc t m0) {Stp : MachineState → Prop}
    (hstop : t.slots.size < 2 * (t.len + 1) → 2 ^ 58 ≤ t.slots.size → ∀ st, AtStop st → Stp st)
    (hgrow : t.slots.size < 2 * (t.len + 1) → t.slots.size < 2 ^ 58 → ∀ st',
      Match (entryC.envAt k (g0 m0) m0) wE.S2 st'.data →
      Stop.Ok (entryC.envAt k (g0 m0) m0) k st' (.call "malloc" 28) →
      Eventually C.tr (fun st ↦ (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
        InsertPost C.rt S σ hc t m0 st.data) ∨ Stp st) st') :
    Eventually C.tr (fun st ↦ (st.pc = retOf m0 ∧ rspOf st.data = rspOf m0 + 8#64 ∧
      InsertPost C.rt S σ hc t m0 st.data) ∨ Stp st) ⟨m0, Host.addrOf k⟩ :=
  entry_step hC hac hp hpre (fun hg h58 _ h ↦ .inr (hstop hg h58 _ h))
    (fun hr _ _ hA ↦ (probe_spec hC hac hp hpre.2.2.2.2.1.2.2.2.2 hA).monoR fun _ h ↦
      .inl (post_of_done hpre hr h))
    hgrow

theorem basePre_of {S : Nat} {m : MachineData} (h : InsertPre rt S σ hc t m) :
    BasePre rt S σ hc t m :=
  ⟨h.1, (by call_rule h.2.1), h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

/-- `Index::insert`'s address. -/
theorem entry_addr (hp : Placed code k) : Kraken.label! indexInsertLabel = Host.addrOf k := by
  rw [show indexInsertLabel = entryLabel from rfl, hp.label ProverX64V3Clmul.Execute.IndexInsert.entry_at,
    show entryOffset = 0 from rfl, Nat.add_zero]

end

end ProverX64V3Clmul.Hints.Insert
