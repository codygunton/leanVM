module

public import ProverX64V3Clmul.Execute.ExecOnce.Inv2
public import ProverX64V3Clmul.Execute.ExecOnce.Walks2
import ProverAsm.Heavy

/-!
# `execute_once` (x86-64): the hint map's loop's entry steps (134, 146)

- `hloop_step`: from `hloop` (`PHm`, the events' buffer and capacity) with `h = hs.length`, either
  `h = 0` and on to `p231` (`P231`: no entry, no chunk, the table still zero), or the first group
  at `grp0` (`PGrp0`);
- `grp0_step`: the first group's mask, to `item` with nothing taken (`PItem` at `t = 0`, group 0,
  slot 0).

The facts and lemmas the loop's other steps share:
- `PGrp0`, the facts at `grp0`;
- `fresh_area`: new read-only windows that are areas apart from the result and the `Vec` are fresh
  (`fresh_win`'s, for any area);
- `align10`: region 10's 16-alignment fact from `ctrl % 16 = 0`;
- `atOk_zeros`: a table of zeros is `hmFold`'s at `0` entries;
- `merge8_low`: `MOV r8, imm` into a register leaves the immediate in its low byte;
- `tabBlk_of_idx`: the table's block from `IdxOk`.
-/

namespace ProverX64V3Clmul.Execute.ExecOnce

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (Region InRegions)
open ProverX64V3Clmul.Execute.SegRun (Fr)
open ProverX64V3Clmul.Execute.ExecuteExecuteOnce (code)
open ProverAsm.Model.Execute (RHint)
open ProverAsm.Model.End (fullPos)
open ProverX64V3Clmul.Execute.SegRun.Worker (getLsbD_replaceLow notGrpS)

@[expose] public section

variable [Kraken.Labels]

/-- **At `grp0`** (146): the map has entries, the first group's control bytes at ghost 42; the
events' block and the index table. -/
structure PGrp0 (c : Call) (nc : Nat) (hs : List (Nat × List RHint)) (ctrl : BitVec 64)
    (g : Nat → BitVec 64) (d : MachineData) : Prop extends P1Base c nc g d where
  ne : hs ≠ []
  g33 : g 33 = BitVec.ofNat 64 hs.length
  g35 : g 35 = BitVec.ofNat 64 hs.length
  g42 : g 42 = ctrl
  evTab : EvTab nc hs.length g
  rt : ∃ σ' bl, c.fr.RtNow σ' ((g 34, 32 * hs.length) :: bl) d ∧ IdxOk nc g d.dmem bl

end

public section

variable [Host] {k : Nat} {c : Call} {nc : Nat} {hs : List (Nat × List RHint)} {ctrl : BitVec 64}
  {N : Nat}

/-! ## Shared lemmas -/

omit [Host] in
/-- `MOV r8, imm`: the low byte the immediate's. -/
theorem merge8_low (x y : BitVec 64) :
    (BinOp.apply .merge .W8 x y).toNat % 2 ^ 8 = y.toNat % 2 ^ 8 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
  by_cases hi : i < 8
  · simp only [hi, decide_true, Bool.true_and]
    rw [← BitVec.getLsbD, ← BitVec.getLsbD]
    simp only [BinOp.apply]
    rw [getLsbD_replaceLow (by decide) _ _ (by omega)]
    simp [hi, low, Width.bits]
  · simp [hi]

omit [Host] in
/-- **A table of zeros** holds `0` for every `pc`. -/
theorem atOk_zeros {d : DataMem} {tab : BitVec 64} (hz : Zeros d tab (4 * nc)) :
    AtOk d tab nc (List.replicate nc 0) := fun pc hpc => by
  have hb : ∀ i < 4, d.get? (tab + BitVec.ofNat 64 (4 * pc) + BitVec.ofNat 64 i) = some 0 :=
    fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have := hz (4 * pc + i) (by simp only [List.length_replicate]; omega)
      simpa using this
  refine ⟨fun i hi => by rw [hb i hi]; rfl, ?_⟩
  rw [show (List.replicate nc 0).getD pc 0 = 0 by simp [List.getD_eq_getElem?_getD]]
  unfold wordOf
  apply List.sum_eq_zero
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
  rw [hb i (List.mem_range.mp hi)]
  simp

omit [Host] in
/-- The table's block, from `IdxOk`. -/
theorem tabBlk_of_idx {g g' : Nat → BitVec 64} {d : DataMem} {bl : List Region}
    (hI : IdxOk nc g d bl) (h32 : g' 32 = g 32) : TabBlk nc g' bl := by
  rcases hI with ⟨h0, -, rfl⟩ | ⟨h0, rfl, -⟩
  · exact .inl ⟨h0, rfl⟩
  · exact .inr ⟨h0, by rw [h32]⟩

omit [Host] in
/-- **The table as `hmFold`'s at `0` entries**, from `IdxOk`. -/
theorem atOk_of_idx {g : Nat → BitVec 64} {d : DataMem} {bl : List Region}
    (hI : IdxOk nc g d bl) : AtOk d (g 32) nc (hmFold nc hs 0).1 := by
  rcases hI with ⟨rfl, -, -⟩ | ⟨-, -, hz⟩
  · exact fun pc hpc => absurd hpc (Nat.not_lt_zero _)
  · exact atOk_zeros hz

/-- **Region 10's alignment**, its base `ctrl`-aligned. -/
theorem align10 {env : Env} {b : BitVec 64} {n : Nat} (h : env.regions[10]? = some (b, n))
    (hal : b.toNat % 16 = 0) : ∀ q ∈ [alignFact 10 16], (q.1.eval env).toNat < q.2 := by
  intro q hq
  rw [List.mem_singleton] at hq
  subst hq
  simp only [alignFact, Sym.eval, BinOp.apply, low_W64, ext_W64, BitVec.toNat_and]
  rw [Env.base_eq h, BitVec.ofInt_ofNat, BitVec.add_zero,
    show (BitVec.ofNat 64 (16 - 1)).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  simp only [Nat.reducePow]
  omega

/-- **New read-only windows on areas** apart from the result and the `Vec` are fresh. -/
theorem fresh_area (he : Entry c) {B : Cut2} {more : List (Nat × Nat)} (hrs : B.rs = baseRs ++ more)
    (hro : ∀ j, j ∈ baseRo ∨ (10 ≤ j ∧ j < B.rs.length) → j ∈ B.ro) (hborn : B.born = [])
    {g' : Nat → BitVec 64} {p : Nat} (hp : 10 ≤ p) (h17 : g' 17 = c.fr.base)
    (hrdi : g' Reg64.rdi.idx = c.res) (hr9 : g' Reg64.r9.idx = c.vec)
    (hw : ∀ r, p ≤ r → ∀ b n, (B.regions g')[r]? = some (b, n) →
      c.fr.Area b n ∧ Apart b n c.res 296 ∧ Apart b n c.vec 24)
    {d : MachineData} (hk : c.fr.Keeps d) : Fresh2 c.m0 d c.fr.Out B g' p := by
  have hlen : ∀ r b n, (B.regions g')[r]? = some (b, n) → r < B.rs.length := fun r b n h => by
    rw [Cut.regions_get] at h
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at h
    cases h
  intro r hr b n hb
  have hrl := hlen r b n hb
  obtain ⟨harea, hres, hvec⟩ := hw r hr b n hb
  have hcl := he.ok.clean_of_area harea
  refine ⟨(hcl.mapped hk), hcl.1, fun r2 b2 n2 hne hb2 hro2 => ?_, fun _ => hcl.2.2,
    fun h => by simp [hborn] at h⟩
  have hrro : r ∈ B.ro := hro r (.inr ⟨by omega, hrl⟩)
  have hr2 : r2 ∉ B.ro := hro2.resolve_left (fun h => h hrro)
  have hlt : r2 < 10 := by
    rcases Nat.lt_or_ge r2 10 with h | h
    · exact h
    · exact absurd (hro r2 (.inr ⟨h, hlen r2 b2 n2 hb2⟩)) hr2
  rw [Cut.regions_get, hrs, List.getElem?_append_left (by simp [baseRs]; omega)] at hb2
  have nro : ∀ j ∈ baseRo, r2 ≠ j := fun j hj h => hr2 (h ▸ hro j (.inl hj))
  match r2, hlt, hb2 with
  | 0, _, hb2 =>
    simp only [baseRs, List.getElem?_cons_zero, Option.map_some, Option.some.injEq,
      Prod.mk.injEq] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    rw [h17]; exact Apart.symm' (he.ok.area_frame harea)
  | 1, _, hb2 =>
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    rw [hrdi]; exact hres
  | 4, _, hb2 =>
    simp only [baseRs, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.some.injEq, Prod.mk.injEq] at hb2
    obtain ⟨rfl, rfl⟩ := hb2
    rw [hr9]; exact hvec
  | 2, _, _ => exact absurd rfl (nro 2 (by decide))
  | 3, _, _ => exact absurd rfl (nro 3 (by decide))
  | 5, _, _ => exact absurd rfl (nro 5 (by decide))
  | 6, _, _ => exact absurd rfl (nro 6 (by decide))
  | 7, _, _ => exact absurd rfl (nro 7 (by decide))
  | 8, _, _ => exact absurd rfl (nro 8 (by decide))
  | 9, _, _ => exact absurd rfl (nro 9 (by decide))

omit [Host] in
theorem fullPos_length_le {d : DataMem} : (fullPos d ctrl N).length ≤ N := by
  unfold fullPos
  exact (List.length_filter_le _ _).trans (by rw [List.length_range])

omit [Host] in
/-- At least one group when the map has entries. -/
theorem grp_first (he2 : Entry2 c nc hs ctrl N) (hne : hs ≠ []) : 16 * 0 + 16 ≤ N := by
  have h1 := fullPos_length_le (d := c.m0.dmem) (ctrl := ctrl) (N := N)
  have h3 := he2.count
  have h2 : hs.length ≠ 0 := fun h => hne (List.eq_nil_of_length_eq_zero h)
  have := he2.nmod
  omega

/-! ## The steps -/

/-- **`hloop`'s step**: `h = 0`, no entry, to `p231`; else the first group at `grp0`. -/
theorem hloop_step (hp : Placed code k) (he : Entry c) (he2 : Entry2 c nc hs ctrl N)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtC k c hloop (PHm c nc hs.length) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ (∃ g', AtC k c grp0 (PGrp0 c nc hs ctrl) g' st') ∨
      ∃ g', AtC k c p231 (P231 c nc hs ctrl N) g' st') st := by
  have hH : PHm c nc hs.length g st.data := hA.p
  obtain ⟨hk0, hk1⟩ := ok_hloop
  set E := hloop.envAt k g st.data with hE
  obtain ⟨σ', bl, eb, hrt, hI, heb⟩ := hH.rt
  have hlt : hs.length < 2 ^ 64 := by have := he2.hLt; omega
  refine At2.walk hp hA wHloop ⟨trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- `h = 0`: on to `p231`
    have h0 : g 33 = 0#64 := of_decide_eq_true (zE.symm.trans hc.1)
    have hnil : hs = [] := by
      rw [hH.g33] at h0
      have := congrArg BitVec.toNat h0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
      exact List.eq_nil_of_length_eq_zero this
    subst hnil
    have hpc' : st'.pc = Host.addrOf (k + p231.i) := hpc
    have hW := edgeOk2_within hk0
    obtain ⟨-, h34, h35, rfl⟩ := heb.resolve_right fun h => h.1 rfl
    have hrt1 := rtNow_leaf hA hrt hm hW (frame_writes he (more := []) rfl hA hrt)
    have hI1 := idx_leaf he (more := []) rfl hA hm hW hrt (fun _ h => h) (by rfl) hI
    exact .done _ (.inr ⟨_, At2.next hA hm hpc' hk0 (fresh2_none (by decide))
      (fun q hq => by cases hq) (fun q hq => by cases hq)
      (frame_cov (A := hloop) (B := p231) (mA := []) (mB := []) rfl rfl rfl rfl (by rfl))
      { toP1Base := ⟨hm.df.trans hH.df, hH.mf, hH.none, hH.g31, hH.g30, hH.g36⟩
        g33 := hH.g33
        g43 := rfl
        g45 := rfl
        ev := fun i hi => absurd hi (Nat.not_lt_zero _)
        at' := atOk_of_idx hI1
        cap := .inl ⟨rfl, h34, h35⟩
        evTab := fun h => absurd rfl h
        g49 := rfl
        chunks := .inl ⟨by decide, rfl, by
          show (BinOp.apply .merge .W8 _ (BitVec.ofNat 64 1)).toNat % 256 = 1
          rw [show (256 : Nat) = 2 ^ 8 from rfl, merge8_low]; rfl⟩
        chTab := fun h => absurd (by decide) h
        rt := ⟨σ', bl, hrt1, tabBlk_of_idx hI1 rfl⟩ }⟩)
  · -- `h ≠ 0`: the first group
    have hne0 : g 33 ≠ 0#64 := of_decide_eq_false (zE.symm.trans hc.1)
    have hne : hs ≠ [] := fun h => hne0 (by rw [hH.g33, h]; rfl)
    obtain ⟨-, h35, rfl, hap⟩ := heb.resolve_left fun h => hne0 (by rw [hH.g33, h.1])
    have hpc' : st'.pc = Host.addrOf (k + grp0.i) := hpc
    have hW := edgeOk2_within hk1
    have hkm : c.fr.Keeps st'.data := hA.kept.trans (hm.kept_ro hA.wf)
    have hctrl : (gOf σG0 E) 42 = ctrl := by
      show E.load 2 72 8 = ctrl
      rw [prog_load he (more := []) rfl rfl hA (o := 72) (by decide), he2.ctrlW.2,
        BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have hN := grp_first he2 hne
    have hg0 := he2.grp hne 0 hN
    rw [Nat.mul_zero, BitVec.add_zero] at hg0
    have hreg10 : (grp0.envAt k (gOf σG0 E) st'.data).regions[10]? = some (ctrl, 16) := by
      show (grp0.regions (gOf σG0 E))[10]? = _
      rw [Cut.regions_get, ← hctrl]
      rfl
    exact .done _ (.inl ⟨_, At2.next hA hm hpc' hk1
      (fresh_area he (B := grp0) (more := [(42, 16)]) rfl
        (fun j hj => by
          rcases hj with hj | ⟨h1, h2⟩
          · exact List.mem_append_left _ hj
          · obtain rfl : j = 10 := by
              simp only [grp0, baseRs, List.length_append, List.length_cons, List.length_nil] at h2
              omega
            decide)
        rfl le_rfl (by show g 17 = _; exact hA.fixed.base_eq.trans rfl)
        (by show g Reg64.rdi.idx = _; exact hA.fixed.regs .rdi)
        (by show g Reg64.r9.idx = _; exact hA.fixed.regs .r9)
        (fun r hr b n hb => by
          rcases Nat.lt_or_ge r 11 with h | h
          · obtain rfl : r = 10 := by omega
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hb.symm.trans hreg10))
            exact hg0
          · rw [Cut.regions_get, List.getElem?_eq_none (by simp [grp0, baseRs]; omega)] at hb
            cases hb)
        hkm)
      (fun q hq => by cases hq)
      (align10 hreg10 (he2.al hne))
      (frame_cov (A := hloop) (B := grp0) (mA := []) (mB := [(42, 16)]) rfl rfl rfl rfl (by rfl))
      { toP1Base := ⟨hm.df.trans hH.df, hH.mf, hH.none, hH.g31, hH.g30, hH.g36⟩
        ne := hne
        g33 := hH.g33
        g35 := h35
        g42 := hctrl
        evTab := hap
        rt := ⟨σ', bl, rtNow_leaf hA hrt hm hW (frame_writes he (more := []) rfl hA hrt),
          idx_leaf he (more := []) rfl hA hm hW hrt (fun _ h => List.mem_cons_of_mem _ h) (by rfl)
            hI⟩ }⟩)

/-- **`grp0`'s step**: the first group's mask (`NOT` of its top bits), to `item` with nothing
taken. -/
theorem grp0_step (hp : Placed code k) (he : Entry c) (he2 : Entry2 c nc hs ctrl N)
    {g : Nat → BitVec 64} {st : MachineState} (hA : AtC k c grp0 (PGrp0 c nc hs ctrl) g st) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ g', AtC k c item (PItem c nc hs ctrl N 0 0 0) g' st')
      st := by
  have hG : PGrp0 c nc hs ctrl g st.data := hA.p
  obtain ⟨σ', bl, hrt, hI⟩ := hG.rt
  refine At2.walk hp hA wGrp0 ⟨trivial, trivial⟩ ⟨fun st' ⟨hm, _, hpc⟩ => ?_, trivial⟩
  have hpc' : st'.pc = Host.addrOf (k + item.i) := hpc
  have hW := edgeOk2_within ok_grp0
  set E := grp0.envAt k g st.data with hE
  have hreg10 : E.regions[10]? = some (ctrl, 16) := by
    show (grp0.regions g)[10]? = _
    rw [Cut.regions_get, ← hG.g42]
    rfl
  have hN := grp_first he2 hG.ne
  have hg0 := he2.grp hG.ne 0 hN
  rw [Nat.mul_zero, BitVec.add_zero] at hg0
  have hmask : ((notGrpS 10).eval E).toNat % 2 ^ 16 = grpBits c.m0.dmem ctrl 0 :=
    notGrp_grpBits fun j hj => by
      rw [Env.base_eq hreg10, Nat.mul_zero, Nat.zero_add]
      exact area_same he (more := [(42, 16)]) rfl rfl hA hg0.1 hj
  have hI1 := idx_leaf he (more := [(42, 16)]) rfl hA hm hW hrt
    (fun _ h => List.mem_cons_of_mem _ h) (by rfl) hI
  exact .done _ ⟨_, At2.next hA hm hpc' ok_grp0 (fresh2_none (by decide))
    (fun q hq => by cases hq) (fun q hq => by cases hq)
    (frame_cov (A := grp0) (B := item) (mA := [(42, 16)]) (mB := []) rfl rfl rfl rfl (by rfl))
    ⟨{ toP1Base := ⟨hm.df.trans hG.df, hG.mf, hG.none, hG.g31, hG.g30, hG.g36⟩
       ne := hG.ne
       g33 := hG.g33
       tLe := Nat.zero_le _
       j0Le := by decide
       inN := hN
       tEq := by rw [List.filter_eq_nil_iff.mpr fun x _ => by simp]; rfl
       g41 := by
         show E.base 10 + BitVec.ofInt 64 0 = _
         rw [Env.base_eq hreg10]
         simp
       g42 := by
         show E.base 10 + BitVec.ofInt 64 16 = _
         rw [Env.base_eq hreg10]
         rfl
       g43 := rfl
       g44 := hG.g33.trans (by rw [Nat.sub_zero])
       g45 := rfl
       g35 := hG.g35
       evTab := hG.evTab
       rt := ⟨σ', bl, rtNow_leaf hA hrt hm hW (frame_writes he (more := [(42, 16)]) rfl hA hrt),
         tabBlk_of_idx hI1 rfl, fun i hi => absurd hi (Nat.not_lt_zero _), atOk_of_idx hI1⟩ },
      List.length_pos_iff.mpr hG.ne,
      by
        show ((notGrpS 10).eval E).toNat % 2 ^ 16 = _
        rw [Nat.shiftRight_zero, Nat.shiftLeft_zero]
        exact hmask⟩⟩

end

#guard_axioms hloop_step
#guard_axioms grp0_step

end ProverX64V3Clmul.Execute.ExecOnce
