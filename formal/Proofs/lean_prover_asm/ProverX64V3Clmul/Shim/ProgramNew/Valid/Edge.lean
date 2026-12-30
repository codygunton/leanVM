module

public import ProverX64V3Clmul.Shim.ProgramNew.Valid.Facts

/-!
# `Program::new`'s check: its edges

- `PValid0.congr`, `PLoop.congr`: the facts over ghosts that agree where they are stated;
- `fresh_words`: the words of instruction `pc` new at an edge into a loop cut (`Fresh2`);
- `alias_loop`: a loop cut's aliases;
- `to_err`, `to_iv`: a leaf at `.LBB188_132` (the check failed) or at `.LBB188_134` (every
  instruction valid).
-/

namespace ProverX64V3Clmul.Shim.ProgramNew.Valid

open ProverAsm.Commit.X64 (toNat_sub_ofNat)
open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Build.X64 ProverAsm.Model.End ProverAsm.Model.End.Repr
open ProverX64V3Clmul.Isa.ProgramNew
open ProverX64V3Clmul.Shim.ProgramNew

set_option Elab.async false
set_option linter.unusedSectionVars false

@[expose] public section

/-- An edge's writes lie in its ranges. -/
theorem writes_of_edgeOk2 {σ : List (Nat × Sym)} {A B : Cut2} {p : Nat} {Sy : SState}
    {lim : List (Nat × Nat × Nat)} (h : edgeOk2 σ A B p Sy lim = true) : writesWithin Sy lim = true := by
  simp only [edgeOk2, Bool.and_eq_true] at h
  exact h.1.1.2

section
variable [Kraken.Labels] {rt : Runtime} {r : Run}

/-- `valid0`'s facts over ghosts that agree below `80`. -/
theorem PValid0.congr {g g' : Nat → BitVec 64} {d : MachineData} (h : ∀ j < 80, g' j = g j)
    (hv : PValid0 rt r g d) : PValid0 rt r g' d := by
  obtain ⟨henc, ⟨h0, h57, hal, h30, h33, h36, hm, h48⟩, hrt, hw⟩ := hv
  refine ⟨henc, ⟨h0, h57, by rw [h 31 (by decide)]; exact hal, by rw [h 30 (by decide), h30],
    by rw [h 33 (by decide), h33],
    by rw [h 36 (by decide), h36], fun i hi h8 => ?_, ?_⟩, by rw [h 31 (by decide)]; exact hrt,
    by rw [h 31 (by decide)]; exact hw⟩
  · have : i < 16 := hi
    rw [h (40 + i) (by omega)]
    exact hm i hi h8
  · rw [h 48 (by decide), h 31 (by decide), h48]

/-- The loop's facts over ghosts that agree below `106`. -/
theorem PLoop.congr {pc : Nat} {g g' : Nat → BitVec 64} {d : MachineData}
    (h : ∀ j < 106, g' j = g j) (hv : PLoop rt r pc g d) : PLoop rt r pc g' d := by
  obtain ⟨hv0, hp, h30, hpc, h80, h81, hcol, hel, hval⟩ := hv
  have hcolG : ∀ i < 13, colG.getD i 0 < 106 := fun i hi => by interval_cases i <;> decide
  refine ⟨PValid0.congr (fun j hj => h j (by omega)) hv0, hp, h30, hpc, by rw [h 80 (by decide), h80],
    by rw [h 81 (by decide), h81], fun i hi => ?_, fun i hi => ?_, hval⟩
  · rw [h _ (hcolG i hi), h 31 (by decide), hcol i hi]
  · rw [h (93 + i) (by omega), h _ (hcolG i hi), h 80 (by decide), hel i hi]

/-- The ghosts of a substitution off its keys. -/
theorem gOf_off {σ : List (Nat × Sym)} {env : Env} {j : Nat} (h : σ.lookup j = none) :
    gOf σ env j = env.vars j := by
  simp only [gOf, sv, h, Option.getD_none, Sym.eval]

/-- Word `cols[i]`'s address: the buffer plus `8 (cols[i] n + pc)`. -/
theorem elem_addr {pc : Nat} {g : Nat → BitVec 64} {d : MachineData} (hP : PLoop rt r pc g d)
    {i : Nat} (hi : i < 13) :
    g (93 + i) = g 31 + BitVec.ofNat 64 (8 * (cols.getD i 0 * r.prog.length + pc)) := by
  obtain ⟨-, -, -, -, h80, -, hcol, hel, -⟩ := hP
  rw [hel i hi, hcol i hi, h80]
  simp only [← BitVec.natCast_eq_ofNat, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat]
  ring

end

section
variable [Host] {rt : Runtime} {S : Nat} {r : Run}

/-- The regions of a loop cut. -/
theorem loopCut_rs (j : Nat) (regs : List (Reg64 × Sym)) (bd : List (Sym × Nat)) :
    (loopCut j regs bd).rs = baseRs ++ elemRs := rfl

/-- A loop cut's region `11 + i`. -/
theorem loopCut_elem (j : Nat) {regs : List (Reg64 × Sym)} {bd : List (Sym × Nat)} {i : Nat}
    (hi : i < 13) : (loopCut j regs bd).rs[11 + i]? = some (93 + i, 8) := by
  rw [loopCut_rs, List.getElem?_append_right (by simp [baseRs])]
  simp only [baseRs, List.length_cons, List.length_nil, elemRs]
  rw [show 11 + i - 11 = i by omega, List.getElem?_map, List.getElem?_range hi]
  rfl

/-- A byte of the word region `i` of instruction `pc`: the stacked buffer's. -/
theorem word_byte {pc : Nat} {g : Nat → BitVec 64} {d : MachineData} (hP : PLoop rt r pc g d)
    {i t : Nat} (hi : i < 13) (ht : t < 8) :
    g (93 + i) + BitVec.ofNat 64 t =
      g 31 + BitVec.ofNat 64 (8 * (cols.getD i 0 * r.prog.length + pc) + t) ∧
      8 * (cols.getD i 0 * r.prog.length + pc) + t < 128 * r.prog.length := by
  refine ⟨by rw [elem_addr hP hi, Sym.addr_add], ?_⟩
  obtain ⟨-, -, -, hpc, -⟩ := hP
  have hs := cols_lt hi
  have := Nat.mul_le_mul_right r.prog.length (show cols.getD i 0 + 1 ≤ 16 by omega)
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

/-- **A loop cut's aliases**: the words' addresses. -/
theorem alias_loop {pc j : Nat} {regs : List (Reg64 × Sym)} {bd : List (Sym × Nat)} {g : Nat → BitVec 64} {d : MachineData}
    (hP : PLoop rt r pc g d) :
    ∀ q ∈ (loopCut j regs bd).aliases, q.1.eval ((loopCut j regs bd).envAt r.k g d) =
      ((loopCut j regs bd).envAt r.k g d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hq
  have hi' := List.mem_range.mp hi
  obtain ⟨-, -, -, -, -, -, -, hel, -⟩ := hP
  have hb : ((loopCut j regs bd).envAt r.k g d).regions[11 + i]? = some (g (93 + i), 8) := by
    show ((loopCut j regs bd).regions g)[11 + i]? = _
    rw [Cut.regions_get, loopCut_elem j hi']
    rfl
  rw [Env.base_eq hb, hel i hi']
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, ProverAsm.Bus.X64.Coarsen.envAt_vars,
    BitVec.ofInt_ofNat]
  exact (BitVec.add_zero _).symm

/-- **The words of instruction `pc` are new regions of a loop cut**: data memory, not wrapping,
apart from the frame, the slot and `TABLES`, born (the stacked buffer, handed out since the
entry). -/
theorem fresh_words (hr : r.Ok rt S) (hS : fsz ≤ S) {pc j : Nat} {regs : List (Reg64 × Sym)}
    {bd : List (Sym × Nat)} {g : Nat → BitVec 64}
    {d : MachineData} (hP : PLoop rt r pc g d)
    (h17 : g 17 = rspOf r.m0 - BitVec.ofNat 64 fsz) (h5 : g 5 = reg r.m0 .rdi)
    (h23 : g 23 = addrOf gPowTablesLabel) :
    Fresh2 r.m0 d (Out r.σ0 S r.m0) (loopCut j regs bd) g 11 := by
  have hpre := hr.2
  obtain ⟨hS0, hS1⟩ := stack_facts hpre
  intro rr hrr b n hb
  have hlt := regions_lt (B := (loopCut j regs bd).toCut) hb
  have hlen : (loopCut j regs bd).rs.length = 24 := rfl
  obtain ⟨i, hi, rfl⟩ : ∃ i < 13, rr = 11 + i := ⟨rr - 11, by omega, by omega⟩
  have hb' : ((loopCut j regs bd).regions g)[11 + i]? = some (g (93 + i), 8) := by
    rw [Cut.regions_get, loopCut_elem j hi]
    rfl
  rw [hb] at hb'
  simp only [Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  -- the stacked buffer: live, owned, mapped, not wrapping
  have hv := hP.1
  obtain ⟨-, hG, hrt, hw⟩ := hv
  obtain ⟨-, σ, hrtσ, -, -, -, hown, -, -⟩ := hrt
  have hblk := hown.2 (g 31, 128 * r.prog.length) (List.mem_singleton_self _)
  obtain ⟨-, hlive, hbytes⟩ := hblk
  obtain ⟨hmapB, hnwB, -⟩ := hrtσ.2.1.1.2.2 _ hlive
  dsimp only at hmapB hnwB
  have hbyte : ∀ t < 8, (r.σ0.own (g (93 + i) + BitVec.ofNat 64 t) ∨
      (r.m0.dmem.get? (g (93 + i) + BitVec.ofNat 64 t)).isNone) := fun t ht => by
    obtain ⟨he, hlt'⟩ := word_byte hP hi ht
    rw [he]
    exact hbytes _ hlt'
  -- a byte the function reads from the entry is no word's
  have hdis : ∀ a, (r.m0.dmem.get? a).isSome → ¬r.σ0.own a → ∀ t < 8,
      a ≠ g (93 + i) + BitVec.ofNat 64 t := fun a hm ho t ht he => by
    have hbt := hbyte t ht
    rw [← he] at hbt
    rcases hbt with h | h
    · exact ho h
    · rw [Option.isNone_iff_eq_none.mp h] at hm
      cases hm
  obtain ⟨he0, hlt0⟩ := word_byte hP hi (t := 0) (by decide)
  have hnw : NoWrap (g (93 + i)) 8 := by
    unfold NoWrap at hnwB ⊢
    have := toNat_add_ofNat (g 31) (8 * (cols.getD i 0 * r.prog.length + pc) + 0) (by omega)
    rw [← he0, show g (93 + i) + BitVec.ofNat 64 0 = g (93 + i) from BitVec.add_zero _] at this
    omega
  refine ⟨fun t ht => ?_, hnw, fun r2 b2 n2 hne hb2 hro => ?_, fun hnb => absurd ?_ hnb,
    fun _ t ht => ?_⟩
  · obtain ⟨he, hlt'⟩ := word_byte hP hi ht
    rw [he]
    exact hmapB _ hlt'
  · -- the regions not read-only: the frame, the slot, `TABLES`
    have hr2 : r2 = 0 ∨ r2 = 1 ∨ r2 = 8 := by
      have hlt2 := regions_lt (B := (loopCut j regs bd).toCut) hb2
      rw [hlen] at hlt2
      have hroE : (loopCut j regs bd).ro = roBase ++ elemIdx := rfl
      have hro2 : r2 ∉ (loopCut j regs bd).ro := by
        rcases hro with h | h
        · exact absurd (by
            rw [hroE]
            exact List.mem_append_right _ (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩)) h
        · exact h
      rw [hroE] at hro2
      revert hro2
      interval_cases r2 <;> decide
    have hb2' : ((loopCut j regs bd).regions g)[r2]? = some (b2, n2) := hb2
    refine Classical.byContradiction fun hap => ?_
    have hn2 : 0 < n2 := by
      rcases hr2 with rfl | rfl | rfl <;>
      · rw [Cut.regions_get] at hb2'
        simp only [loopCut, mk, baseRs, List.cons_append, List.getElem?_cons_zero,
          List.getElem?_cons_succ, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb2'
        omega
    obtain ⟨a, ⟨h1, h2⟩, h3, h4⟩ := common_of_not_apart (by decide) hn2 hap
    obtain ⟨t, ht, rfl⟩ := addr_of_range h1 h2
    refine hdis _ ?_ ?_ t ht rfl <;>
    · rcases hr2 with rfl | rfl | rfl
      all_goals rw [Cut.regions_get] at hb2'
      all_goals simp only [loopCut, mk, baseRs, List.cons_append, List.getElem?_cons_zero,
        List.getElem?_cons_succ, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hb2'
      all_goals obtain ⟨rfl, rfl⟩ := hb2'
      · rw [h17, toNat_sub_ofNat (by omega)] at h3 h4
        have := frame_ok hpre hS h3 (by omega)
        first | exact this.1 | exact this.2.1
      · obtain ⟨s, hs, hse⟩ := addr_of_range h3 h4
        rw [hse, show g Reg64.rdi.idx = g 5 from rfl, h5]
        have := res_mine hpre hs
        first | exact this.1 | exact this.2.1
      · obtain ⟨s, hs, hse⟩ := addr_of_range h3 h4
        rw [hse, h23]
        have := (tables_safe hpre hs).1
        first | exact this.1 | exact this.2.1
  · show 11 + i ∈ elemIdx
    exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
  · rcases hbyte t ht with h | h
    · exact .inl (.inl h)
    · exact .inr (Option.isNone_iff_eq_none.mp h)

/-- The stacked buffer's block, `128 n` bytes. -/
theorem vecBlock_stacked {g : Nat → BitVec 64} (hG : EncG r g) :
    vecBlock 8 (g 36).toNat (g 31).toNat = [(g 31, 128 * r.prog.length)] := by
  obtain ⟨h0, h57, -, -, -, h36, -⟩ := hG
  have h16 : 16 * r.prog.length < 2 ^ 64 := by
    have := Nat.mul_lt_mul_of_pos_left h57 (show 0 < 16 by decide)
    exact Nat.lt_trans this (by decide)
  rw [h36, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h16]
  unfold vecBlock
  split
  · omega
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  congr 2
  omega

/-- A cut of the check's: the frame's region and its dirty ranges. -/
def CheckCut (A : Cut2) : Prop := A.rs[0]? = some (17, fsz + 8) ∧ DirtyOk A = true

/-- **A leaf at `.LBB188_132`, the check failed**: at `err`. -/
theorem to_err (hr : r.Ok rt S) (hS : fsz ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : r.At S A P g st) (hc : CheckCut A) (hv : PValid0 rt r g st.data)
    (hm : Match (A.envAt r.k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (r.k + err.i))
    (hok : edgeOk2 [] A err 11 Sy [(0, 0, fsz)] = true)
    (hcv : (A.dirty ++ [(0, 0, fsz)]).all (covered [] [] A err) = true)
    (herr : ∃ e, programNewE r.prog = .error e) : r.In S err (PErr rt r) st' := by
  have hlim : writesWithin Sy [(0, 0, fsz)] = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  have hv' := pv0_leaf hr hS hA hc.1 hm hlim hv
  refine ⟨_, hA.next (B := err) hm hpc (σ := []) (p := 11) hok (fresh2_none (by decide))
    (fun q hq => by cases hq) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) hcv h)) .inr)
    ?_⟩
  show PErr rt r g st'.data
  obtain ⟨-, hG, hrt, -⟩ := hv'
  exact ⟨herr, by rw [vecBlock_stacked hG]; exact hrt.weaken False.elim⟩

/-- **A leaf at `.LBB188_134`, every instruction valid**: at `iv`. -/
theorem to_iv (hr : r.Ok rt S) (hS : fsz ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st' : MachineState}
    {Sy : SState} (hA : r.At S A P g st) (hc : CheckCut A) (hv : PValid0 rt r g st.data)
    (hm : Match (A.envAt r.k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (r.k + iv.i))
    (hok : edgeOk2 [] A iv 11 Sy [(0, 0, fsz)] = true)
    (hcv : (A.dirty ++ [(0, 0, fsz)]).all (covered [] [] A iv) = true)
    (hok' : programNewE r.prog = .ok (stackedOf r.prog)) : r.In S iv (PIv rt r) st' := by
  have hlim : writesWithin Sy [(0, 0, fsz)] = true := by
    simp only [edgeOk2, Bool.and_eq_true] at hok
    exact hok.1.1.2
  have hv' := pv0_leaf hr hS hA hc.1 hm hlim hv
  refine ⟨_, hA.next (B := iv) hm hpc (σ := []) (p := 11) hok (fresh2_none (by decide))
    (fun q hq => by cases hq) (fun q hq => by cases hq)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) hcv h)) .inr)
    ?_⟩
  show PIv rt r g st'.data
  obtain ⟨-, hG, hrt, hw⟩ := hv'
  exact ⟨hok', hG, hrt, hw⟩

end

end

end ProverX64V3Clmul.Shim.ProgramNew.Valid
