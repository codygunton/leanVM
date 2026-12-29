module

public import ProverAsm.Bus.X64.Sort.SmallE.Mid

/-!
# `small_sort_general<(usize, F192)>`: the merge's loop

`mg_step`: one step of `bidirectional_merge` from each end: the fronts' smaller (the left one's on a tie) to the
output's front, the backs' larger (the right one's on a tie) to its back (`ends_step` on the merge of the halves'
tags); then the loop again, or its end `od` after `h` steps. The code branches on both comparisons: four leaves, each
storing its two elements (`mg_leaf`), each going on to the loop (`mg_loop`) or its end (`mg_end`).
-/

namespace ProverAsm.Bus.X64.Sort.SmallE

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Sort ProverAsm.Model.Sort ProverAsm.Bus.X64.Sort.IpnKey ProverAsm.Bus.X64.Sort.SmallP
open ProverX64V3Clmul.Whir.TransposeForwardNttSparseExtClosure0Closure03
open ProverAsm.Bus.X64.LayoutTables (rsp_sub)

set_option Elab.async false

@[expose] public section

/-! ## The code's arithmetic -/

section
variable [Kraken.Labels] {E : Env}

/-- A front's step: `32` when `c`, from its bit's byte. -/
theorem ev_sel32 (x : Sym) (c : SBool) :
    (Sym.bin .shl .W32 (.bin .merge .W8 (.lit 0) (sel x c)) (.lit 5)).eval E =
      if c.eval E then BitVec.ofNat 64 32 else 0#64 := by
  show BinOp.apply .shl .W32 (BinOp.apply .merge .W8 (BitVec.ofNat 64 0) (UnOp.apply .trunc .W8
    (BinOp.apply .merge .W8 (x.eval E) (if c.eval E = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0))))
    (BitVec.ofNat 64 5) = _
  simp only [UnOp.apply, BinOp.apply, low8_replaceLow]
  cases c.eval E <;> decide

/-- The left back's step: one element back when `c`. -/
theorem ev_backL (c : SBool) :
    (x32 (.bin .sub .W64 (.lit 0) (bit1 c))).eval E = if c.eval E then BitVec.ofNat 64 (2 ^ 64 - 32) else 0#64 := by
  show BinOp.apply .shl .W64 (BinOp.apply .sub .W64 (BitVec.ofNat 64 0)
    (if c.eval E = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)) (BitVec.ofNat 64 5) = _
  cases c.eval E <;> decide

/-- The right back's step: one element back unless `c`. -/
theorem ev_backR (c : SBool) :
    (x32 (addF (2 ^ 64 - 1) (bit1 c))).eval E = if c.eval E then 0#64 else BitVec.ofNat 64 (2 ^ 64 - 32) := by
  show BinOp.apply .shl .W64 (BinOp.apply .add .W64 (BitVec.ofNat 64 (2 ^ 64 - 1))
    (if c.eval E = true then BitVec.ofNat 64 1 else BitVec.ofNat 64 0)) (BitVec.ofNat 64 5) = _
  cases c.eval E <;> decide

end

/-- An element `32` bytes on, as a ghost plus `32`. -/
theorem el_succ' (b : BitVec 64) (j : Nat) : BitVec.ofNat 64 32 + el b j = el b (j + 1) := by
  rw [BitVec.add_comm, el_succ]

/-! ## The merge's leaf -/

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ : RtState} {xs : List TE} {m0 : MachineData}

/-- **A leaf that writes two elements of the slice**: regions `r1`, `r2` at its elements `k1`, `k2`, its range
`[0, 32)` of each: the runtime kept, the slice the two set, the scratch kept. -/
theorem leaf_two (hpre : Pre rt S σ xs m0) (hSt : 1664 ≤ S) {A : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop}
    {g : Nat → BitVec 64} {st st' : MachineState} {Sy : SState} (hA : AtP k S xs m0 A P g st)
    (hA0 : A.rs[0]? = some fr) (hm : Match (A.envAt k g st.data) Sy st'.data) {r1 r2 k1 k2 : Nat}
    (hr1 : (A.envAt k g st.data).regions[r1]? = some (el (reg m0 .rdi) k1, 32))
    (hr2 : (A.envAt k g st.data).regions[r2]? = some (el (reg m0 .rdi) k2, 32))
    (hw : writesWithin Sy (frD ++ [(r1, 0, 32), (r2, 0, 32)]) = true) {V : List TE}
    (hVl : V.length = xs.length) (hk1 : k1 < xs.length) (hk2 : k2 < xs.length) (hinv : rt.Inv σ st.data.dmem)
    (hv : EAt st.data (reg m0 .rdi) V) {x1 x2 : TE}
    (hx1 : UsizeEAt st'.data.dmem (el (reg m0 .rdi) k1) x1) (hx2 : UsizeEAt st'.data.dmem (el (reg m0 .rdi) k2) x2)
    {M : List TE} (hM : 64 + 32 * M.length ≤ 1608) (hsc : EAt st.data (sp m0) M) :
    rt.Inv σ st'.data.dmem ∧ EAt st'.data (reg m0 .rdi) ((V.set k1 x1).set k2 x2) ∧ EAt st'.data (sp m0) M ∧
      ∀ a, InLim (A.envAt k g st.data) [(r1, 0, 32), (r2, 0, 32)] a → Out S 48 m0 a ∨ Hs m0 32 xs.length g a := by
  obtain ⟨hS0, hS, hS1⟩ := stk hpre hSt
  have hend := slice_end hpre.1
  have h0 := env0 hA hA0 (d := st.data)
  have hso := hm.sameOutside_within hA.wf hw
  have hoff := (slice_facts hpre.1).1
  -- where a written byte lies
  have hwhere : ∀ a, InLim (A.envAt k g st.data) (frD ++ [(r1, 0, 32), (r2, 0, 32)]) a →
      ((rspOf m0).toNat - 48 ≤ a.toNat ∧ a.toNat < (rspOf m0).toNat + 8) ∨
        ∃ j, (j = k1 ∨ j = k2) ∧ ∃ t < 32, a = reg m0 .rdi + BitVec.ofNat 64 (32 * j + t) := by
    intro a ⟨q, hq, b, n, hb, h1, h2⟩
    simp only [frD, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl
    · rw [h0, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      rw [rsp_sub (by omega)] at h1 h2
      simp only at h1 h2
      exact .inl ⟨by omega, by omega⟩
    · rw [hr1, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      simp only at h1 h2
      rw [el_v_toNat hpre (by omega)] at h1 h2
      refine .inr ⟨k1, .inl rfl, a.toNat - (reg m0 .rdi).toNat - 32 * k1, by omega, ?_⟩
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
    · rw [hr2, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      simp only at h1 h2
      rw [el_v_toNat hpre (by omega)] at h1 h2
      refine .inr ⟨k2, .inr rfl, a.toNat - (reg m0 .rdi).toNat - 32 * k2, by omega, ?_⟩
      apply BitVec.eq_of_toNat_eq
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
  have hinv' : rt.Inv σ st'.data.dmem := rt.inv_frame σ _ _ hinv fun a ho => hso a fun ha => by
    rcases hwhere a ha with ⟨h1, h2⟩ | ⟨j, hj, t, ht, rfl⟩
    · exact frame_not_own hpre.1 (show 48 ≤ S by omega) h1 h2 ho
    · exact slice_not_own hpre.1 (i := 32 * j + t) (by rcases hj with rfl | rfl <;> omega) ho
  refine ⟨hinv', fun i hi => ?_, ElemsAt.of_eq usizeEAt_local hsc fun j hj => hso _ fun ha => ?_,
    fun a ⟨q, hq, h⟩ => .inr (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact rest_sl hpre hr1 (by omega) ⟨_, List.mem_singleton_self _, h⟩ g
      · exact rest_sl hpre hr2 (by omega) ⟨_, List.mem_singleton_self _, h⟩ g)⟩
  · -- the slice
    simp only [List.length_set] at hi
    by_cases h2 : i = k2
    · subst h2
      rw [List.getElem_set_self]
      exact hx2
    rw [List.getElem_set_ne (Ne.symm h2)]
    by_cases h1 : i = k1
    · subst h1
      rw [List.getElem_set_self]
      exact hx1
    rw [List.getElem_set_ne (Ne.symm h1)]
    refine usizeEAt_local _ _ _ _ (hv i (by rw [hVl]; omega)) fun t ht => ?_
    rw [off, addr_add]
    refine hso _ fun ha => ?_
    rcases hwhere _ ha with ⟨h3, h4⟩ | ⟨j, hj, t', ht', he⟩
    · exact (off_frame hpre.1 (show 48 ≤ S by omega) hoff (i := 32 * i + t) (by omega)).1
        (by rw [← addr_add] at h3 h4 ⊢; exact ⟨h3, h4⟩)
    · have := congrArg BitVec.toNat he
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by rcases hj with rfl | rfl <;> omega)] at this
      rcases hj with rfl | rfl <;> omega
  · -- the scratch
    have hsp : (sp m0).toNat = (lc m0).toNat + 64 := by rw [sp_lc, lc_add_toNat (by omega) (by omega)]
    have hj' : (sp m0 + BitVec.ofNat 64 j).toNat = (sp m0).toNat + j := by
      have := lc_toNat (m0 := m0) (by omega)
      exact toNat_add_ofNat _ _ (by omega)
    rcases hwhere _ ha with ⟨h3, h4⟩ | ⟨i, hi, t, ht, he⟩
    · rw [hj', hsp, lc_toNat (by omega)] at h3
      omega
    · have hout : Out S 48 m0 (sp m0 + BitVec.ofNat 64 j) :=
        out_of_lc hpre hSt (by rw [hj', hsp]; omega) (by rw [hj', hsp]; omega)
      rw [he] at hout
      exact (off_frame hpre.1 (show 48 ≤ S by omega) hoff (i := 32 * i + t)
        (by rcases hi with rfl | rfl <;> omega)).2 hout

omit [Host] in
/-- A comparison of two scratch elements' keys. -/
theorem c_sc [Kraken.Labels] {E : Env} {W : List TE} (hW : ElemsAt UsizeEAt 32 E.mem0 (sp m0) W) {r1 r2 i j : Nat}
    (h1 : E.regions[r1]? = some (el (sp m0) i, 32)) (h2 : E.regions[r2]? = some (el (sp m0) j, 32))
    (hi : i < W.length) (hj : j < W.length) :
    (SBool.cmp .ult .W64 (.load r1 0 8) (.load r2 0 8)).eval E = !tle ueKey.key W j i := by
  rw [ev_ultN (x := (W.getD i default).1) (y := (W.getD j default).1)
    (by rw [ev_load, load_key (K := ueKey) h1 hW hi (by rw [Nat.add_zero, ofNat0]), kb_eq])
    (by rw [ev_load, load_key (K := ueKey) h2 hW hj (by rw [Nat.add_zero, ofNat0]), kb_eq])
    (kw_lt (K := ueKey) hW hi) (kw_lt (K := ueKey) hW hj)]
  show _ = !decide ((W.getD j default).1 ≤ (W.getD i default).1)
  generalize (W.getD i default).1 = X
  generalize (W.getD j default).1 = Y
  by_cases h : X < Y
  · rw [decide_eq_true h, decide_eq_false (Nat.not_le.mpr h)]; rfl
  · rw [decide_eq_false h, decide_eq_true (Nat.not_lt.mp h)]; rfl

/-- **From the merge's loop**: one step from each end, then the loop again, or after `h` steps its end. -/
theorem mg_step (hp : Placed code k) (hpre : Pre rt S σ xs m0) (hSt : 1664 ≤ S) {g : Nat → BitVec 64}
    {st : MachineState} (hA : AtP k S xs m0 mg (PMg rt σ xs m0) g st) :
    Eventually (step1 Host.exe) (Next k S rt σ xs m0 10 g st.data) st := by
  obtain ⟨⟨hdf, hinv⟩, W, kk, a, b, p, q, V, ⟨hWl, hWlp, hWls, hWrp, hWrs, hW⟩, hkh,
    ⟨ha, hpp, hb, hq, hD, hT, hVl, hVt, hVd, hV⟩, g43, g44, g45, g46, g47, g48, g49⟩ := hA.p
  have hlb := len_bound hpre
  have h32 := hpre.2
  have hh : hl xs = xs.length / 2 := rfl
  obtain ⟨hS0, -, -⟩ := stk hpre hSt
  have g18 : g 18 = lc m0 := loc_ghost hA rfl (r := 1) rfl (by decide +kernel)
  rw [← hWl] at hD hT hVd hb hq hVl
  rw [show ueKey.key = fun x : TE => x.1 from rfl] at *
  obtain ⟨hab, hpq⟩ := ends_counts _ (by omega) (by omega) ha hb hpp hq hD hT
  have hst := ends_step (fun x : TE => x.1) (L := W) (V := V) (by omega) hWls hWrs hkh (by omega) ha hb hpp hq hD hT
    hVl hVt hVd
  obtain ⟨ha1, hb1, hp1, hq1, ha', hb', hp', hq', hD', hT', hVl', hVt', hVd'⟩ := hst
  -- the cut's regions
  let E := mg.envAt k g st.data
  have h0 := env0 hA (A := mg) rfl (d := st.data)
  have hR : ∀ r, E.regions[r]? = (mg.rs[r]?).map fun (p : Nat × Nat) => (g p.1, p.2) :=
    Cut.regions_get mg.toCut g
  have r2 : E.regions[2]? = some (el (sp m0) a, 32) := by rw [hR]; show some (g 43, 32) = _; rw [g43]
  have r3 : E.regions[3]? = some (el (sp m0) (hl xs + b), 32) := by rw [hR]; show some (g 44, 32) = _; rw [g44]
  have r4 : E.regions[4]? = some (el (sp m0) (p - 1), 32) := by
    rw [hR]; show some (g 45, 32) = _; rw [pred_of hp1 g45]
  have r5 : E.regions[5]? = some (el (sp m0) (hl xs + q - 1), 32) := by
    rw [hR]; show some (g 46, 32) = _; rw [pred_of (by omega) g46]
  have r6 : E.regions[6]? = some (el (reg m0 .rdi) kk, 32) := by rw [hR]; show some (g 47, 32) = _; rw [g47]
  have r7 : E.regions[7]? = some (el (reg m0 .rdi) (xs.length - kk - 1), 32) := by
    rw [hR]; show some (g 48, 32) = _; rw [g48, show xs.length - 1 - kk = xs.length - kk - 1 by omega]
  -- the comparisons
  have hcF : cF.eval E = !tle (fun x : TE => x.1) W a (hl xs + b) := c_sc hW r3 r2 (by omega) (by omega)
  have hcB : cB.eval E = !tle (fun x : TE => x.1) W (p - 1) (hl xs + q - 1) := c_sc hW r5 r4 (by omega) (by omega)
  set TF := tle (fun x : TE => x.1) W a (hl xs + b) with hTF
  set TB := tle (fun x : TE => x.1) W (p - 1) (hl xs + q - 1) with hTB
  -- the elements the leaf stores
  have hsc : ∀ {r i : Nat}, E.regions[r]? = some (el (sp m0) i, 32) → i < W.length →
      UsizeEAt E.mem0 (E.base r + BitVec.ofNat 64 0) (W.getD i default) :=
    fun hr hi => by rw [Env.base_eq hr, ofNat0, getD_eq hi]; exact hW _ hi
  have hg49 : (Sym.var 49).eval E = BitVec.ofNat 64 (hl xs - kk) := g49
  have hg49' : (g 49).toNat = hl xs - kk := by rw [g49, toNat_small (by omega)]
  rw [hWl] at hD' hT' hVl' hVt' hVd' hb' hq'
  -- a leaf: its two stores, its registers
  have leaf : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data → writesWithin Sy limM = true →
      cpE Sy 6 0 (ldW (if TF then 2 else 3)) = true → cpE Sy 7 0 (ldW (if TB then 5 else 4)) = true →
      Base rt σ st'.data ∧ EAt st'.data (reg m0 .rdi) ((V.set kk (W.getD (if TF then a else hl xs + b) default)).set
        (xs.length - kk - 1) (W.getD (if TB then hl xs + q - 1 else p - 1) default)) ∧ EAt st'.data (sp m0) W ∧
      ∀ a, InLim E [(6, 0, 32), (7, 0, 32)] a → Out S 48 m0 a ∨ Hs m0 32 xs.length g a := by
    intro Sy st' hm hw c6 c7
    have x1 : UsizeEAt E.mem0 (E.base (if TF then 2 else 3) + BitVec.ofNat 64 0)
        (W.getD (if TF then a else hl xs + b) default) := by
      rcases Bool.eq_false_or_eq_true TF with hT | hT <;> rw [hT] <;>
        simp only [Bool.false_eq_true, ↓reduceIte]
      · exact hsc r2 (by omega)
      · exact hsc r3 (by omega)
    have x2 : UsizeEAt E.mem0 (E.base (if TB then 5 else 4) + BitVec.ofNat 64 0)
        (W.getD (if TB then hl xs + q - 1 else p - 1) default) := by
      rcases Bool.eq_false_or_eq_true TB with hT | hT <;> rw [hT] <;>
        simp only [Bool.false_eq_true, ↓reduceIte]
      · exact hsc r5 (by omega)
      · exact hsc r4 (by omega)
    have p1 := put_at hm r6 c6 (by omega) (fun w _ => rfl) x1
    have p2 := put_at hm r7 c7 (by omega) (fun w _ => rfl) x2
    rw [ofNat0] at p1 p2
    obtain ⟨hinv', hv', hsc', hrest⟩ := leaf_two hpre hSt hA rfl hm r6 r7 hw (hVl.trans hWl) (by omega) (by omega)
      hinv hV p1 p2 (by omega) hW
    exact ⟨⟨(Coarsen.df_leaf hm).trans hdf, hinv'⟩, hv', hsc', hrest⟩
  -- the next values of the ghosts, by the leaf's registers
  have regs : ∀ {Sy : SState}, mgStep Sy = true →
      (rg Sy .rdx).eval E = el (sp m0) (if TF then a + 1 else a) ∧
      (rg Sy .rcx).eval E = el (sp m0) (hl xs + (if TF then b else b + 1)) ∧
      (rg Sy .r13).eval E + BitVec.ofNat 64 32 = el (sp m0) (if TB then p else p - 1) ∧
      (rg Sy .r8).eval E + BitVec.ofNat 64 32 = el (sp m0) (hl xs + (if TB then q - 1 else q)) ∧
      (rg Sy .r9).eval E = el (reg m0 .rdi) (kk + 1) ∧
      (rg Sy .r10).eval E = el (reg m0 .rdi) (xs.length - 1 - (kk + 1)) ∧
      (rg Sy .rsi).eval E = BitVec.ofNat 64 (hl xs - (kk + 1)) := by
    intro Sy hr
    simp only [mgStep, Bool.and_eq_true, beq_iff_eq] at hr
    obtain ⟨⟨⟨⟨⟨⟨e43, e44⟩, e45⟩, e46⟩, e47⟩, e48⟩, e49⟩ := hr
    have z32 : BitVec.ofNat 64 (2 ^ 64 - 32) + BitVec.ofNat 64 32 = 0#64 := by decide
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [e43, ev_addS, ev_sel32, ev_not, hcF, Bool.not_not, ev_var, Coarsen.envAt_vars, g43]
      rcases Bool.eq_false_or_eq_true TF with hT | hT <;> rw [hT] <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · rw [el_succ']
      · rw [BitVec.zero_add]
    · rw [e44, ev_addS, ev_sel32, hcF, ev_var, Coarsen.envAt_vars, g44]
      rcases Bool.eq_false_or_eq_true TF with hT | hT <;> rw [hT] <;>
        simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      · rw [BitVec.zero_add]
      · rw [el_succ', Nat.add_assoc]
    · rw [e45, ev_addS, ev_backL, hcB, ev_var, Coarsen.envAt_vars]
      rcases Bool.eq_false_or_eq_true TB with hT | hT <;> rw [hT] <;>
        simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      · rw [BitVec.zero_add, g45]
      · rw [pred_of hp1 g45, BitVec.add_comm (BitVec.ofNat 64 (2 ^ 64 - 32)), BitVec.add_assoc, z32,
          BitVec.add_zero]
    · rw [e46, ev_addS, ev_backR, hcB, ev_var, Coarsen.envAt_vars]
      rcases Bool.eq_false_or_eq_true TB with hT | hT <;> rw [hT] <;>
        simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
      · rw [pred_of (by omega) g46, BitVec.add_comm (BitVec.ofNat 64 (2 ^ 64 - 32)), BitVec.add_assoc, z32,
          BitVec.add_zero, show hl xs + q - 1 = hl xs + (q - 1) by omega]
      · rw [BitVec.zero_add, g46]
    · rw [e47, ev_addF, ev_var, Coarsen.envAt_vars, g47, el_succ']
    · rw [e48, ev_addF, ev_var, Coarsen.envAt_vars, g48, BitVec.add_comm, el_pred _ (by omega),
        show xs.length - 1 - kk - 1 = xs.length - 1 - (kk + 1) by omega]
    · rw [e49, ev_dec hg49 (by omega) (by omega), show hl xs - kk - 1 = hl xs - (kk + 1) by omega]
  -- on to the loop
  have loop : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data → st'.pc = Host.addrOf (k + mg.i) →
      edgeOk2 (σMg Sy) mg mg 1 Sy limM = true → mgStep Sy = true →
      cpE Sy 6 0 (ldW (if TF then 2 else 3)) = true → cpE Sy 7 0 (ldW (if TB then 5 else 4)) = true →
      kk + 1 < hl xs → Next k S rt σ xs m0 10 g st.data st' := by
    intro Sy st' hm hpc hok hr c6 c7 hk
    obtain ⟨hb, hv', hsc', hrest⟩ := leaf hm (ww_edge hok) c6 c7
    obtain ⟨v43, v44, v45, v46, v47, v48, v49⟩ := regs hr
    have f17 : gOf (σMg Sy) E 17 = g 17 := rfl
    have hfr := fresh_mg (m0 := m0) (B := mg) (g' := gOf (σMg Sy) E) (d := st'.data) hpre hSt
      (hA.kept.trans (hm.kept_ro hA.wf)) rfl rfl rfl (f17.trans (base17 hA)) g18
      (a1 := if TF then a + 1 else a) (a2 := hl xs + (if TF then b else b + 1))
      (a3 := (if TB then p else p - 1) - 1) (a4 := hl xs + (if TB then q - 1 else q) - 1)
      (by split <;> omega) (by split <;> omega) (by split <;> omega) (by split <;> omega) v43 v44
      (pred_of (by split <;> omega) v45) (pred_of (by split <;> omega) v46)
      (k1 := kk + 1) (k2 := xs.length - 1 - (kk + 1)) (by omega) (by omega) (by omega) v47 v48
    have hR' : ∀ r, (mg.envAt k (gOf (σMg Sy) E) st'.data).regions[r]? =
        (mg.rs[r]?).map fun (p : Nat × Nat) => (gOf (σMg Sy) E p.1, p.2) := Cut.regions_get mg.toCut _
    have hA' : AtP k S xs m0 mg (PMg rt σ xs m0) (gOf (σMg Sy) E) st' :=
      to_cut hA hm hpc hok rfl rfl rfl rfl f17 hrest hfr (fun q hq => by
          simp only [mg, List.mem_append] at hq
          rcases hq with hq | hq
          · exact al_locA (regs0 rfl (f17.trans (base17 hA)))
              (Env.base_eq (by rw [hR']; show some (g 18, 64) = _; rw [g18])) q hq
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> exact al_var (by rw [hR']; rfl))
        (fun q hq => by cases hq)
        ⟨hb, W, kk + 1, _, _, _, _, _, ⟨hWl, hWlp, hWls, hWrp, hWrs, hsc'⟩, by omega,
          ⟨ha', hp', hb', hq', hD', hT', hVl', hVt', hVd', hv'⟩, v43, v44, v45, v46, v47, v48, v49⟩
    have h49 : (gOf (σMg Sy) E 49).toNat = hl xs - (kk + 1) := by
      rw [show gOf (σMg Sy) E 49 = _ from v49, toNat_small (by omega)]
    exact Next.to 10 hA' (μ_inner (n := 10) (n' := 10) rfl (by simp only [inner, h49, hg49']; omega) _ _)
  -- on to the end
  have fin : ∀ {Sy : SState} {st' : MachineState}, Match E Sy st'.data → st'.pc = Host.addrOf (k + od.i) →
      edgeOk2 (σOd Sy) mg od 1 Sy limM = true → mgStep Sy = true →
      cpE Sy 6 0 (ldW (if TF then 2 else 3)) = true → cpE Sy 7 0 (ldW (if TB then 5 else 4)) = true →
      kk + 1 = hl xs → Next k S rt σ xs m0 10 g st.data st' := by
    intro Sy st' hm hpc hok hr c6 c7 hk
    obtain ⟨hb, hv', hsc', hrest⟩ := leaf hm (ww_edge hok) c6 c7
    obtain ⟨v43, v44, v45, v46, v47, -, -⟩ := regs hr
    have f17 : gOf (σOd Sy) E 17 = g 17 := rfl
    have hfr := fresh_od (m0 := m0) (B := od) (g' := gOf (σOd Sy) E) (d := st'.data) hpre hSt
      (hA.kept.trans (hm.kept_ro hA.wf)) rfl rfl rfl (f17.trans (base17 hA)) g18
      (a1 := if TF then a + 1 else a) (a2 := hl xs + (if TF then b else b + 1))
      (by split <;> omega) (by split <;> omega) v43 v44 (k1 := hl xs) (by omega)
      (v47.trans (by rw [hk]))
    have hR' : ∀ r, (od.envAt k (gOf (σOd Sy) E) st'.data).regions[r]? =
        (od.rs[r]?).map fun (p : Nat × Nat) => (gOf (σOd Sy) E p.1, p.2) := Cut.regions_get od.toCut _
    have hA' : AtP k S xs m0 od (POd rt σ xs m0) (gOf (σOd Sy) E) st' :=
      to_cut hA hm hpc hok rfl rfl rfl rfl f17 hrest hfr (fun q hq => by
          simp only [od, List.mem_append] at hq
          rcases hq with ((hq | hq) | hq) | hq
          · exact al_locA (regs0 rfl (f17.trans (base17 hA)))
              (Env.base_eq (by rw [hR']; show some (g 18, 64) = _; rw [g18])) q hq
          · exact al_elA (by rw [hR']; rfl) q hq
          · exact al_elA (by rw [hR']; rfl) q hq
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
            subst hq
            exact al_var (by rw [hR']; rfl))
        (fun q hq => by cases hq)
        ⟨hb, by omega, W, _, _, _, _, _, ⟨hWl, hWlp, hWls, hWrp, hWrs, hsc'⟩,
          by rw [← hk]; exact ⟨ha', hp', hb', hq', hD', hT', hVl', hVt', hVd', hv'⟩,
          v43, v44, v45, v46, v47.trans (by rw [hk])⟩
    exact Next.to 11 hA' (μ_rank (n' := 11) (n := 10) (by decide) _ _ _ _)
  have hrr := rMg
  simp only [Bool.and_eq_true] at hrr
  obtain ⟨⟨⟨q0, q1⟩, q2⟩, q3⟩ := hrr
  have hcc0 := cMg0
  have hcc1 := cMg1
  have hcc2 := cMg2
  have hcc3 := cMg3
  simp only [Bool.and_eq_true] at hcc0 hcc1 hcc2 hcc3
  -- the leaves' conditions: the steps left, the back's comparison, the front's
  have cond : ∀ {b0 bB bF : Bool},
      (SBool.cmp .eq .W64 (.bin .sub .W64 (.var 49) (.lit 1)) (.lit 0)).eval E = b0 → cB.eval E = bB →
      cF.eval E = bF → (b0 = true ↔ kk + 1 = hl xs) ∧ TB = !bB ∧ TF = !bF := by
    intro b0 bB bF h0' hB hF
    rw [ev_eqN (ev_dec hg49 (by omega) (by omega)) (y := 0) rfl (by omega) (by decide)] at h0'
    refine ⟨by rw [← h0']; simp only [decide_eq_true_eq]; constructor <;> intro <;> omega, ?_, ?_⟩
    · rw [← hB, hcB, Bool.not_not]
    · rw [← hF, hcF, Bool.not_not]
  refine At2.walk hp hA (cuts := cuts) (jt := jumpTable code) wMg
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ ?_
  refine ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
    fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  all_goals
    have c1 := hc.1
    have c2 := hc.2.1
    have c3 := hc.2.2.1
    dsimp only at c1 c2 c3
    obtain ⟨k0, kB, kF⟩ := cond c1 c2 c3
    simp only [Bool.not_true, Bool.not_false] at kB kF
  · exact .done _ (fin hm hpc okMgOd0 q0 (by rw [kF]; exact hcc0.1) (by rw [kB]; exact hcc0.2) (k0.1 rfl))
  · exact .done _ (loop hm hpc okMgMg0 q0 (by rw [kF]; exact hcc0.1) (by rw [kB]; exact hcc0.2)
      (by
        rcases Nat.lt_or_ge (kk + 1) (hl xs) with h | h
        · exact h
        · exact absurd (k0.2 (by omega)) (by decide)))
  · exact .done _ (fin hm hpc okMgOd1 q1 (by rw [kF]; exact hcc1.1) (by rw [kB]; exact hcc1.2) (k0.1 rfl))
  · exact .done _ (loop hm hpc okMgMg1 q1 (by rw [kF]; exact hcc1.1) (by rw [kB]; exact hcc1.2)
      (by
        rcases Nat.lt_or_ge (kk + 1) (hl xs) with h | h
        · exact h
        · exact absurd (k0.2 (by omega)) (by decide)))
  · exact .done _ (fin hm hpc okMgOd2 q2 (by rw [kF]; exact hcc2.1) (by rw [kB]; exact hcc2.2) (k0.1 rfl))
  · exact .done _ (loop hm hpc okMgMg2 q2 (by rw [kF]; exact hcc2.1) (by rw [kB]; exact hcc2.2)
      (by
        rcases Nat.lt_or_ge (kk + 1) (hl xs) with h | h
        · exact h
        · exact absurd (k0.2 (by omega)) (by decide)))
  · exact .done _ (fin hm hpc okMgOd3 q3 (by rw [kF]; exact hcc3.1) (by rw [kB]; exact hcc3.2) (k0.1 rfl))
  · exact .done _ (loop hm hpc okMgMg3 q3 (by rw [kF]; exact hcc3.1) (by rw [kB]; exact hcc3.2)
      (by
        rcases Nat.lt_or_ge (kk + 1) (hl xs) with h | h
        · exact h
        · exact absurd (k0.2 (by omega)) (by decide)))

end

end

end ProverAsm.Bus.X64.Sort.SmallE
