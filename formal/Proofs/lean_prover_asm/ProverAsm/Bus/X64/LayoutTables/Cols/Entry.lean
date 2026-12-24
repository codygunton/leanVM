module

public import ProverAsm.Bus.X64.LayoutTables.Cols.Search

/-!
# `cols`' `try_map`: the entry and the contract

The entry cut (`colsEntry`): the frame, the result's `8 · n` bytes at RDI, the names' `16 · n` bytes at RSI
(read-only). Its walk reads the names' words and reaches the first search's head (`EntryOk`, the edge's ghosts
`σ` the names' words and column `0`): `entry_step`. With the searches (`searches`), `cols_spec`: the instance meets
`ColsSpec`.
-/

namespace ProverAsm.Bus.X64.LayoutTables.Cols

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Model.Layout.Verifier

set_option Elab.async false

@[expose] public section

/-- The entry: the frame, the result (RDI, `8 · n` bytes), the names (RSI, `16 · n` bytes, read-only). -/
def colsEntry (F n : Nat) : Cut2 := Cut2.entry F [(5, 8 * n), (4, 16 * n)] [] [] 0 [2]

/-- The entry's edge to the first search: the names' words, column `0`. -/
def σEntry (n : Nat) : List (Nat × Sym) :=
  (List.range (2 * n)).map (fun j => (20 + j, .load 2 (8 * j) 8)) ++
    [(50, .lit 0), (51, .bin .add .W64 (.var 3) (.bin .shl .W64 (.lit 0) (.lit 4)))]

/-- The entry's walk reaches the first search's head, each leaf an edge to it. -/
def EntryOk (I : Inst) (lv : List Leaf) : Bool :=
  lv.all fun lf => lf.stop == .at (I.hI 0) && edgeOk2 (σEntry I.n) (colsEntry I.F I.n) (I.H 0) 2 lf.S [(0, 0, I.F)]

theorem lookup_map_range {β : Type} (f : Nat → β) (a : Nat) :
    ∀ m j, j < m → ((List.range m).map (fun i => (a + i, f i))).lookup (a + j) = some (f j) := by
  intro m
  induction m with
  | zero => intro j hj; omega
  | succ m ih =>
    intro j hj
    rw [List.range_succ, List.map_append, List.lookup_append]
    by_cases h : j < m
    · rw [ih j h]; rfl
    · obtain rfl : j = m := by omega
      have : ((List.range j).map (fun i => (a + i, f i))).lookup (a + j) = none := by
        rw [List.lookup_eq_none_iff]
        intro p hp
        simp only [List.mem_map, List.mem_range] at hp
        obtain ⟨i, hi, rfl⟩ := hp
        simp
        omega
      rw [this]
      simp

theorem lookup_map_range_none {β : Type} (f : Nat → β) (a m j : Nat) (h : j < a ∨ a + m ≤ j) :
    ((List.range m).map (fun i => (a + i, f i))).lookup j = none := by
  rw [List.lookup_eq_none_iff]
  intro p hp
  simp only [List.mem_map, List.mem_range] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  simp
  omega

section
variable [Kraken.Labels] {env : Env} {n : Nat}

theorem eE_name {j : Nat} (hj : j < 2 * n) : gOf (σEntry n) env (20 + j) = env.load 2 (8 * j) 8 := by
  unfold gOf sv σEntry
  rw [List.lookup_append, lookup_map_range (fun j => Sym.load 2 (8 * j) 8) 20 _ _ hj]
  rfl

theorem eE_low {j : Nat} (hj : j < 20) : gOf (σEntry n) env j = env.vars j := by
  unfold gOf sv σEntry
  rw [List.lookup_append, lookup_map_range_none _ _ _ _ (.inl hj)]
  simp [List.lookup, show (j == 50) = false from beq_eq_false_iff_ne.mpr (by omega),
    show (j == 51) = false from beq_eq_false_iff_ne.mpr (by omega)]
  rfl

theorem eE50 (hn : n ≤ 9) : gOf (σEntry n) env 50 = BitVec.ofNat 64 0 := by
  unfold gOf sv σEntry
  rw [List.lookup_append, lookup_map_range_none _ _ _ _ (.inr (by omega))]
  rfl

theorem eE51 (hn : n ≤ 9) : gOf (σEntry n) env 51 =
    BinOp.apply .add .W64 (env.vars 3) (BinOp.apply .shl .W64 (BitVec.ofNat 64 0) (BitVec.ofNat 64 4)) := by
  unfold gOf sv σEntry
  rw [List.lookup_append, lookup_map_range_none _ _ _ _ (.inr (by omega))]
  rfl

end

section
variable [Host] {k S : Nat} {cs ns : List String} {pc pn : List (BitVec 64)} {m0 : MachineData}
  {code : List Directive} {jt : List (Nat × Nat)} {cuts : List Nat} {I : Inst} {lv : List Leaf}

/-- The entry's regions. -/
theorem entry_regions {F n : Nat} {d : MachineData} :
    ((colsEntry F n).envAt k (entryG m0 F []) d).regions =
      [(rspOf m0 - BitVec.ofNat 64 F, F + 8), (reg m0 .rdi, 8 * n), (reg m0 .rsi, 16 * n)] := by
  show [(entryG m0 F [] 17, F + 8), (entryG m0 F [] 5, 8 * n), (entryG m0 F [] 4, 16 * n)] = _
  rw [entryG_low (by decide), entryG_low (by decide), entryG_low (by decide),
    show (5 : Nat) = Reg64.rdi.idx from rfl, show (4 : Nat) = Reg64.rsi.idx from rfl, fixedG_reg, fixedG_reg]
  rfl

/-- **The entry is well formed.** -/
theorem entry_wf (hpre : ColsPre S cs ns pc pn m0) (hF : I.F ≤ S) (hn : ns.length = I.n) :
    ((colsEntry I.F I.n).envAt k (entryG m0 I.F []) m0).WFRo := by
  obtain ⟨⟨hS0, hS1, hmap⟩, hstr, -, -, -, hmr, hor, hrd⟩ := pre_parts hpre
  obtain ⟨hap, hon⟩ := hrd (reg m0 .rsi, 16 * ns.length) (List.mem_append_left _ List.mem_cons_self)
  have hlo := rsp_sub (x := rspOf m0) hS0
  have hlF := rsp_sub (x := rspOf m0) (n := I.F) (by omega)
  have h1 := apart_frame' hor.2 hF hS0
  have h2 := apart_frame' hon.2 hF hS0
  have hnr := hor.1
  have hns := hon.1
  rw [hn] at h1 h2 hap hnr hns hmr
  refine wfro_of (fun x hx => ?_) (fun x hx => ?_) ?_
  · rw [entry_regions] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · unfold NoWrap; rw [hlF]; omega
    · exact hnr
    · exact hns
  · rw [entry_regions] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · intro i hi
      have := hmap (S - I.F + i) (by omega)
      rwa [show rspOf m0 - BitVec.ofNat 64 S + BitVec.ofNat 64 (S - I.F + i) =
        rspOf m0 - BitVec.ofNat 64 I.F + BitVec.ofNat 64 i by
          apply BitVec.eq_of_toNat_eq
          rw [toNat_add_ofNat _ _ (by rw [hlo]; omega), hlo, toNat_add_ofNat _ _ (by rw [hlF]; omega), hlF]
          omega] at this
    · exact hmr
    · have := strs_mapped hstr
      rwa [hn] at this
  · have a01 : Apart (rspOf m0 - BitVec.ofNat 64 I.F) (I.F + 8) (reg m0 .rdi) (8 * I.n) := by
      unfold Apart at h1 ⊢; omega
    have a02 : Apart (rspOf m0 - BitVec.ofNat 64 I.F) (I.F + 8) (reg m0 .rsi) (16 * I.n) := by
      unfold Apart at h2 ⊢; dsimp only at h2; omega
    have a12 : Apart (reg m0 .rdi) (8 * I.n) (reg m0 .rsi) (16 * I.n) := by
      unfold Apart at hap ⊢; dsimp only at hap; omega
    rw [entry_regions]
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.Pairwise.nil, and_true]
    exact ⟨⟨a01, a02⟩, a12, fun _ h => h.elim⟩

/-- **From the entry to the first search's head.** -/
theorem entry_step (hp : Placed code k) (hpre : ColsPre S cs ns pc pn m0) (hF : I.F ≤ S) (hn : ns.length = I.n)
    (hn0 : 0 < I.n) (hn9 : I.n ≤ 9) (hw : run code jt cuts 0 (colsEntry I.F I.n).S = some lv)
    (hok : EntryOk I lv = true) :
    Eventually (step1 Host.exe)
      (fun st => ∃ g, At2 k m0 I.F NoOut NoH (I.H 0) (PH I.F cs ns pn m0 0) g st) ⟨m0, Host.addrOf k⟩ := by
  have hparts := pre_parts hpre
  have hS : S ≤ (rspOf m0).toNat := hparts.1.1
  have hA : At2 k m0 I.F NoOut NoH (colsEntry I.F I.n) (fun _ d => d.df = m0.df) (entryG m0 I.F [])
      ⟨m0, Host.addrOf k⟩ :=
    At2.entry2 (entry_wf hpre hF hn) (fun w hw => by cases hw) (fun _ _ _ _ _ _ h => h) rfl
  let env := (colsEntry I.F I.n).envAt k (entryG m0 I.F []) m0
  have hreg : env.regions = _ := entry_regions (k := k) (m0 := m0) (F := I.F) (n := I.n) (d := m0)
  have hmem : ns.getD 0 "" ∈ cs := hparts.2.2.2.2.1 _ (by rw [getD_lt (by omega)]; exact List.getElem_mem _)
  have hcs0 : 0 < cs.length := List.length_pos_of_mem hmem
  have hσ : ∀ q ∈ σEntry I.n, q.1 ≠ 17 ∧ q.1 ≠ 5 := by
    intro q hq
    simp only [σEntry, List.mem_append, List.mem_map, List.mem_range, List.mem_cons, List.not_mem_nil,
      or_false] at hq
    rcases hq with ⟨j, -, rfl⟩ | rfl | rfl <;> dsimp only <;> omega
  have e3 : gOf (σEntry I.n) env 3 = reg m0 .rdx := (eE_low (by decide)).trans (fixedG_reg m0 I.F .rdx)
  have e50 : gOf (σEntry I.n) env 50 = BitVec.ofNat 64 0 := eE50 hn9
  have e51 : gOf (σEntry I.n) env 51 = reg m0 .rdx + BitVec.ofNat 64 (16 * 0) := by
    rw [eE51 hn9, add64', shl4']
    show fixedG m0 I.F Reg64.rdx.idx + _ = _
    rw [fixedG_reg]
    rfl
  refine At2.walk hp hA hw (allOf_of_forall fun lf hlf => ?_) (allOf_of_forall fun lf hlf st' hH => ?_)
  · have := List.all_eq_true.mp hok lf hlf
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    rw [this.1]
    trivial
  obtain ⟨hm, -, hpc⟩ := hH
  have hk : Kept m0.dmem st'.data.dmem := hA.kept.trans (hm.kept_ro hA.wf)
  have := List.all_eq_true.mp hok lf hlf
  simp only [Bool.and_eq_true, beq_iff_eq] at this
  obtain ⟨hst, hed⟩ := this
  rw [hst] at hpc
  obtain ⟨r0, r0', r1⟩ := regs01 (B := I.H 0) hA hσ hn rfl rfl
  have hso := hm.sameOutside_within hA.wf (edgeOk2_within hed)
  refine .done _ ⟨gOf (σEntry I.n) env, hA.next (B := I.H 0) (P' := PH I.F cs ns pn m0 0) hm hpc hed ?_ ?_
    (fun q hq => by cases hq) (fun a h => ?_) ⟨⟨hm.df, ?_, fun s' hs' => ?_, fun s' hs' => absurd hs' (by omega)⟩,
      ⟨by omega, by rw [e50]; exact hcs0, fun i' hi' => by rw [e50] at hi'; exact absurd hi' (by simp)⟩, ?_⟩⟩
  · refine fresh_rd hF hS r0' r1 (fun r hr hr' => ?_) rfl (fun r hr b l hb => ?_) hk
    · obtain rfl : r = 2 := by
        have : (I.H 0).rs.length = 3 := rfl
        omega
      simp [Inst.H, headC]
    · rw [Cut.regions_get] at hb
      match r, hb with
      | 2, hb =>
        simp only [Inst.H, headC, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
          Option.some.injEq, Prod.mk.injEq] at hb
        obtain ⟨rfl, rfl⟩ := hb
        rw [e51]
        exact (pre_rec hpre hcs0).1
  · intro q hq
    simp only [Inst.H, headC, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    show BinOp.apply .add .W64 (gOf (σEntry I.n) env 3) (BinOp.apply .shl .W64 (gOf (σEntry I.n) env 50)
      (BitVec.ofNat 64 4)) = gOf (σEntry I.n) env 51 + BitVec.ofInt 64 0
    rw [show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero, eE51 hn9, e50, eE_low (by decide)]
  · rcases h with ⟨q, hq, b, sz, hb, h1, h2⟩ | h
    · simp only [colsEntry, Cut2.entry, Cut.entry, List.nil_append, List.mem_singleton] at hq
      subst hq
      exact .inl ⟨(0, 0, I.F), List.mem_singleton_self _, b, sz,
        r0.trans ((show env.regions[0]? = some (entryG m0 I.F [] 17, I.F + 8) from rfl).symm.trans hb), h1, h2⟩
    · exact h.elim
  · refine hso.mono fun a ⟨q, hq, b, sz, hb, h1, h2⟩ => ?_
    rw [List.mem_singleton] at hq
    subst hq
    rw [hreg] at hb
    simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp only at h1 h2
    have hlF := rsp_sub (x := rspOf m0) (n := I.F) (by omega)
    rw [inRange_iff (by rw [hlF]; have := hparts.1.2.1; omega)]
    omega
  · have hs'' : s' < I.n := hn ▸ hs'
    obtain ⟨u1, u2, -⟩ := strs_at hparts.2.1 hs'
    have hb2 : env.base 2 = reg m0 .rsi := Env.base_eq (show env.regions[2]? = some (reg m0 .rsi, 16 * I.n) by
      rw [hreg]; rfl)
    refine ⟨?_, ?_⟩
    · rw [show nameP s' = 20 + 2 * s' from rfl, eE_name (by omega),
        show 8 * (2 * s') = 16 * s' by omega, LayoutOf.DyingNext.load_usize (by rw [hb2]; exact u1)]
      simp
    · rw [show nameL s' = 20 + (2 * s' + 1) by unfold nameL; omega, eE_name (by omega),
        show 8 * (2 * s' + 1) = 16 * s' + 8 by omega, LayoutOf.DyingNext.load_usize (by rw [hb2, ← addr_add]; exact u2)]
  · rw [e51, e50, show gOf (σEntry I.n) env 3 = reg m0 .rdx from e3]
    rfl

/-- **`cols`' `try_map` meets `ColsSpec`**, given its walks. -/
theorem cols_spec_of {n S : Nat} (I : Inst) (hp : Placed code k) (hIn : I.n = n) (hn0 : 0 < n) (hn9 : n ≤ 9)
    (hlab : Kraken.label! (colsLabel n) = Host.addrOf (k + 0)) (hW : Walks I code jt cuts)
    (hE : ∃ lv, run code jt cuts 0 (colsEntry I.F I.n).S = some lv ∧ EntryOk I lv = true) (hF : I.F ≤ S) :
    ColsSpec n S := by
  intro cs ns pc pn hlen m0 hpre
  rw [hlab, Nat.add_zero]
  obtain ⟨lv, hw, hok⟩ := hE
  have hn : ns.length = I.n := hlen.trans hIn.symm
  exact Eventually.bind (entry_step hp hpre hF hn (by omega) (by omega) hw hok) fun st ⟨g, hA⟩ =>
    searches hp hpre hF hn (by omega) hW _ 0 g st rfl (by omega) hA

end

end

end ProverAsm.Bus.X64.LayoutTables.Cols
