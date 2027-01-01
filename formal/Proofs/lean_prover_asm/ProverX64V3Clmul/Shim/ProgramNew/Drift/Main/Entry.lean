module

public import ProverX64V3Clmul.Shim.ProgramNew.Drift.Main.Inv
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Commit.X64.Arith
public import ProverAsm.Commit.X64.Absorb.Div
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Shim.ProgramNew.Drift.Main.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Isa.FieldKVec2

/-!
# `driftsort_main`: the entry

The entry cut (`entryGot 4176 [] ["malloc", "free"]`) holds at the entry (`entry_at`). From it
(`entry_step`): up to 128 entries of scratch, the frame's, to `ds`; above, to `ma`.
`capacity_overflow` is refuted: the slice has at most `2^14` entries, so `len - len / 2` is below
`2^59` and the scratch's bytes below `2^63 - 7`.
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Drift.Main

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Bus.X64.Sort
open ProverAsm.Bus.X64 (RtAt NewBlk gotAt_of_regions)
open ProverAsm.Commit.X64 (ult_toNat eq_toNat)
open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open ProverAsm.Bus.X64.Coarsen (ult64)
open ProverX64V3Clmul.Isa.FieldKVec2
open ProverX64V3Clmul.Shim.ProgramNew.Coll (Ent)

set_option Elab.async false

@[expose] public section

sym_walk wEntry := run code (jumpTable code) cuts entry.i entry.S

/-- The entry's edge to `ds`: the scratch's entries, the frame's 128 entries at its offset 32. -/
def σS : List (Nat × Sym) := [(20, rS), (21, .lit 128), (23, .ptr 0 32)]

/-- The entry's edge to `ma`: the scratch's entries, the entries allocated and their bytes. -/
def σM : List (Nat × Sym) := [(20, rS), (21, kS), (22, .bin .shl .W64 kS (.lit 5))]

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {xs : List Ent} {m0 : MachineData}

/-- The entry's ghosts. -/
abbrev g0 [Kraken.Labels] (m0 : MachineData) : Nat → BitVec 64 := entryG m0 4176 (gotLabs syms)

theorem g0_17 : g0 m0 17 = rspOf m0 - BitVec.ofNat 64 4176 := by
  rw [g0, entryG_low (by decide)]; rfl

theorem g0_reg (r : Reg64) : g0 m0 r.idx = m0.regs.get64 r := by
  rw [g0, entryG_low (by cases r <;> decide)]; exact fixedG_reg m0 4176 r

theorem g0_18 : g0 m0 18 = gotAddr "malloc" := by
  unfold g0 entryG
  rw [dite_eq_left ⟨by decide, by simp [gotLabs, syms]⟩]
  rfl

theorem g0_19 : g0 m0 19 = gotAddr "free" := by
  unfold g0 entryG
  rw [dite_eq_left ⟨by decide, by simp [gotLabs, syms]⟩]
  rfl

/-- The entry's regions: the frame, the GOT slots. -/
theorem entry_regions {d : MachineData} :
    (entry.envAt k (g0 m0) d).regions =
      [(rspOf m0 - BitVec.ofNat 64 4176, 4184), (gotAddr "malloc", 8), (gotAddr "free", 8)] := by
  show [(g0 m0 17, 4184), (g0 m0 18, 8), (g0 m0 19, 8)] = _
  rw [g0_17, g0_18, g0_19]

omit [Host] in
theorem syms_sub : syms.Sublist runtimeSyms := by decide

/-- The GOT slots of `malloc` and `free`. -/
theorem pre_got (hpre : Pre rt S σ0 xs m0) : GotAt m0 S [] syms :=
  (gotAt_of_regions (rs := []) (pre_rt hpre) ⟨fun _ h => absurd h List.not_mem_nil, .nil⟩ syms_sub).1

/-- **At the entry.** -/
theorem entry_at (hpre : Pre rt S σ0 xs m0) (hS : 4176 ≤ S) :
    At2 k m0 4176 (Out σ0 S m0) Hp entry (fun _ d => d.df = false) (g0 m0) ⟨m0, Host.addrOf k⟩ := by
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  have hgot := pre_got hpre
  have hF := toNat_sub_ofNat (x := rspOf m0) (n := 4176) (by omega)
  have hfr : ∀ i < 4184, (rspOf m0 - BitVec.ofNat 64 4176 + BitVec.ofNat 64 i).toNat =
      (rspOf m0).toNat - 4176 + i := fun i hi => by rw [toNat_add_ofNat _ _ (by omega), hF]
  have hfo := fun i (hi : i < 4184) => frame_ok hpre hS (a := rspOf m0 - BitVec.ofNat 64 4176 +
    BitVec.ofNat 64 i) (by rw [hfr i hi]; omega) (by rw [hfr i hi]; omega)
  have hmal : "malloc" ∈ syms := by decide
  have hfree : "free" ∈ syms := by decide
  have hgm := fun {l} (hl : l ∈ syms) {i} (hi : i < 8) => got_mine hpre (syms_sub.subset hl) (i := i) hi
  have hfg : ∀ {l}, l ∈ syms → Apart (rspOf m0 - BitVec.ofNat 64 4176) (4184) (gotAddr l) 8 :=
    fun hl => ProverAsm.Bus.X64.LayoutOf.StackOffsets.apart_of_disj (P := fun a => scratchRet m0 S a)
      (Q := Mine σ0 S m0) (by decide) (by decide) (fun i hi => frame_stack hpre hS
        (by rw [hfr i hi]; omega) (by rw [hfr i hi]; omega)) (fun i hi => hgm hl hi)
      fun a h1 h2 => h2.2.2.1 h1
  have hwf : (entry.envAt k (g0 m0) m0).WFRo := by
    refine ProverAsm.Commit.X64.wfro_of (fun x hx => ?_) (fun x hx => ?_) ?_
    · rw [entry_regions] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · unfold NoWrap; rw [hF]; omega
      · exact (hgot.1 _ hmal).2.1
      · exact (hgot.1 _ hfree).2.1
    · rw [entry_regions] at hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact fun i hi => (hfo i hi).1
      · exact GotAt.mapped hgot hmal
      · exact GotAt.mapped hgot hfree
    · rw [entry_regions]
      have hmf : Apart (gotAddr "malloc") 8 (gotAddr "free") 8 := by
        have := hgot.2; simp only [syms, List.pairwise_cons, List.mem_cons, List.not_mem_nil,
          or_false, forall_eq] at this
        exact this.1
      simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
        forall_eq, List.Pairwise.nil, and_true, IsEmpty.forall_iff, implies_true]
      exact ⟨⟨hfg hmal, hfg hfree⟩, hmf⟩
  refine At2.entry2 hwf
    (entryGot_words (rest := []) (syms := syms) (ret := 34) (fun _ hl _ hi => hgot.byte hl hi))
    (fun r b n hr i hi => ?_) hpre.2.1.df
  have hr' : (entry.envAt k (g0 m0) m0).regions[r]? = some (b, n) := hr
  rw [entry_regions] at hr'
  match r, hr' with
  | 0, hr' =>
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr'
    obtain ⟨rfl, rfl⟩ := hr'
    exact (hfo i hi).2.2
  | 1, hr' =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hr'
    obtain ⟨rfl, rfl⟩ := hr'
    exact (hgm hmal hi).not_out hpre
  | 2, hr' =>
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
      Prod.mk.injEq] at hr'
    obtain ⟨rfl, rfl⟩ := hr'
    exact (hgm hfree hi).not_out hpre

omit [Host] in
/-- A byte's merge into a register: its low byte the byte. -/
private theorem setWidth_replaceLow (v : BitVec 64) (y : BitVec 8) :
    BitVec.setWidth 8 (v.replaceLow y) = y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.replaceLow, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  have h := BitVec.getLsbD_append (x := v.drop 8) (y := y) (i := i)
  simp only [hi, ite_true] at h
  rw [BitVec.getLsbD_eq_getElem hi, BitVec.getLsbD_eq_getElem (by omega)] at h
  simp [hi, show i < 64 by omega]
  exact h

omit [Host] in
/-- `32 x` of an entry count, by the code's shift. -/
theorem shl5_toNat {x : BitVec 64} (h : x.toNat ≤ 2 ^ 20) :
    (BinOp.apply .shl .W64 x (BitVec.ofNat 64 5)).toNat = 32 * x.toNat := by
  have hc : shiftCount .W64 (BitVec.ofNat 64 5) = 5 := by decide
  simp only [BinOp.apply, low_W64, ext_W64, hc, BitVec.toNat_shiftLeft]
  rw [Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
  omega

/-- **From the entry**: up to 128 entries of scratch to `ds`, above to `ma`. -/
theorem entry_step (hp : Placed code k) (hS : 4176 ≤ S) (hpre : Pre rt S σ0 xs m0) :
    Eventually (step1 Host.exe) (fun st =>
      (∃ g, At2 k m0 4176 (Out σ0 S m0) Hp ds (PDs rt σ0 m0 xs) g st (rtRel σ0.own)) ∨
      (∃ g, At2 k m0 4176 (Out σ0 S m0) Hp ma (PMa rt σ0 m0 xs) g st (rtRel σ0.own)))
      ⟨m0, Host.addrOf k⟩ := by
  have hA := (entry_at (k := k) hpre hS).toRel (rel := rtRel σ0.own)
  have hdf : m0.df = false := hpre.2.1.df
  have hrt0 := pre_rt hpre
  have hrtA : RtAt rt σ0 m0 σ0 m0 := ⟨hrt0.2.1, ⟨hrt0.2.2.1, hrt0.2.2.2.2.1, rfl, rfl⟩, fun a h => .inl h⟩
  have hn : (g0 m0 4).toNat = xs.length := by
    rw [show (4 : Nat) = Reg64.rsi.idx from rfl, g0_reg]; exact pre_n hpre
  have hn14 := hpre.2.2.2.2.1
  have hr : (rS.eval (entry.envAt k (g0 m0) m0)).toNat = rN xs.length := by
    rw [rS_eval]; exact congrArg rN hn
  have hk : (kS.eval (entry.envAt k (g0 m0) m0)).toNat = max (rN xs.length) 48 := by
    rw [kS_eval, show (entry.envAt k (g0 m0) m0).vars 4 = g0 m0 4 from rfl, hn]
  have hle := rN_le xs.length
  have hv := hpre.2.2.2.2.2.1
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wEntry ⟨trivial, trivial, rfl, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- up to 128 entries: the frame's
    have hc1 : (rS.eval (entry.envAt k (g0 m0) m0)).toNat < 129 := by
      have h : SBool.eval (entry.envAt k (g0 m0) m0) (.cmp .ult .W64 rS (.lit 129)) = true := hc.1
      simpa [SBool.eval, Sym.eval, ult64] using h
    refine .done _ (.inl ⟨_, hA.next (B := ds) hm hpc (σ := σS) (p := 3) (lim := [(0, 0, 4176)])
      (by decide +kernel) (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
        .inr) ⟨(ProverAsm.Bus.X64.Coarsen.df_leaf hm).trans hdf, hr,
        v_leaf hpre hS hA rfl hm (lim := [(0, 0, 4176)]) (by decide +kernel) (by decide) rfl hv,
        hole_leaf hpre hS hA rfl hm (lim := [(0, 0, 4176)]) (by decide +kernel) (by decide),
        σ0, rtAt_leaf hpre hS hA rfl hm (lim := [(0, 0, 4176)]) (by decide +kernel) (by decide) hrtA,
        .inl ⟨by omega, ?_, rfl, rfl⟩⟩⟩)
    show (entry.envAt k (g0 m0) m0).base 0 + BitVec.ofInt 64 32 = g0 m0 17 + BitVec.ofNat 64 32
    rw [Env.base_eq (env := entry.envAt k (g0 m0) m0) (b := g0 m0 17) (n := 4184) rfl]
    rfl
  · -- above: `malloc`
    have hc1 : 129 ≤ (rS.eval (entry.envAt k (g0 m0) m0)).toNat := by
      have h : SBool.eval (entry.envAt k (g0 m0) m0) (.cmp .ult .W64 rS (.lit 129)) = false := hc.2.1
      simpa [SBool.eval, Sym.eval, ult64] using h
    refine .done _ (.inr ⟨_, hA.next (B := ma) hm hpc (σ := σM) (p := 3) (lim := [(0, 0, 4176)])
      (by decide +kernel) (fresh2_none (by decide)) (fun q hq => by cases hq) (fun q hq => by cases hq)
      (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h))
        .inr) ⟨(ProverAsm.Bus.X64.Coarsen.df_leaf hm).trans hdf, hr, by omega,
          by show (kS.eval (entry.envAt k (g0 m0) m0)).toNat = _; rw [hk]; omega, ?_,
        v_leaf hpre hS hA rfl hm (lim := [(0, 0, 4176)]) (by decide +kernel) (by decide) rfl hv,
        rtAt_leaf hpre hS hA rfl hm (lim := [(0, 0, 4176)]) (by decide +kernel) (by decide) hrtA,
        hole_leaf hpre hS hA rfl hm (lim := [(0, 0, 4176)]) (by decide +kernel) (by decide)⟩⟩)
    show (BinOp.apply .shl .W64 (kS.eval (entry.envAt k (g0 m0) m0)) (BitVec.ofNat 64 5)).toNat = _
    rw [shl5_toNat (by rw [hk]; omega), hk]
    omega
  · -- `capacity_overflow`: refuted, both of its tests pass
    exfalso
    have h := hc.1
    have hh : (halfS.eval (entry.envAt k (g0 m0) m0)).toNat ≤ 2 ^ 14 := by
      rw [halfS_eval, show (entry.envAt k (g0 m0) m0).vars 4 = g0 m0 4 from rfl, hn]; omega
    have c1 : CmpOp.apply .eq .W64 (BinOp.apply .shr .W64 (halfS.eval (entry.envAt k (g0 m0) m0))
        (BitVec.ofNat 64 59)) (BitVec.ofNat 64 0) = true := by
      rw [eq_toNat, ProverAsm.Commit.X64.Absorb.shr_apply_toNat _ (by decide), Nat.shiftRight_eq_div_pow,
        BitVec.toNat_ofNat]
      simp only [decide_eq_true_eq]
      exact Nat.div_eq_of_lt (by omega)
    have c2 : CmpOp.apply .ult .W64 (BinOp.apply .shl .W64 (kS.eval (entry.envAt k (g0 m0) m0))
        (BitVec.ofNat 64 5)) (BitVec.ofNat 64 9223372036854775801) = true := by
      rw [ult_toNat, shl5_toNat (by rw [hk]; omega), hk, BitVec.toNat_ofNat]
      simp only [decide_eq_true_eq]
      omega
    have e : ∀ a b : BitVec 64, (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8
        (BinOp.apply .merge .W8 a (BitVec.ofNat 64 1)) (BinOp.apply .merge .W8 b (BitVec.ofNat 64 1)))
        (BitVec.ofNat 64 0)) = true := fun a b => by
      simp only [CmpOp.apply, BinOp.apply, low, ext, Width.bits, setWidth_replaceLow]
      decide
    have h' : (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8
        (BinOp.apply .merge .W8 (BinOp.apply .shr .W64 (halfS.eval (entry.envAt k (g0 m0) m0))
          (BitVec.ofNat 64 59)) (if CmpOp.apply .eq .W64 (BinOp.apply .shr .W64
            (halfS.eval (entry.envAt k (g0 m0) m0)) (BitVec.ofNat 64 59)) (BitVec.ofNat 64 0) = true
            then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))
        (BinOp.apply .merge .W8 (BitVec.ofNat 64 9223372036854775801)
          (if CmpOp.apply .ult .W64 (BinOp.apply .shl .W64 (kS.eval (entry.envAt k (g0 m0) m0))
            (BitVec.ofNat 64 5)) (BitVec.ofNat 64 9223372036854775801) = true
            then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)))
        (BitVec.ofNat 64 0)) = false := h
    simp only [c1, c2, ↓reduceIte] at h'
    rw [e] at h'
    exact absurd h' (by decide)

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Drift.Main
