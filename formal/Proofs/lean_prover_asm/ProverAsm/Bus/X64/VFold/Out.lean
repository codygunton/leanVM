module

public import ProverAsm.Bus.X64.VFold.N9State

/-!
# `vertical::fold`'s task: the output group it writes

Group `g` of tree `t` not covered by the tree's runs, from the task's first group and below its
end, is one of the groups the task writes (`grp_mem`, `vfoldGroups`), so one of `outs`: data memory
at the entry, not wrapping, apart from the stack and from the result. `out_apart`: apart from each
region of a loop's cut; `out_fresh`: a cut's region 15 at it is new, as `Fresh2` asks. `dstG_eval`:
the code's address of the group, `dst t + 1536 g`.
-/

namespace ProverAsm.Bus.X64.VFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees ProverAsm.Commit.X64

set_option Elab.async false

public section

section
variable [Host] {rt : Runtime} {S k : Nat} {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq}
  {dst : Fin 3 → BitVec 64} {i : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData}

/-- **The group at the loop's head, not covered, is one the task writes.** -/
theorem grp_mem {g : Nat → BitVec 64} {d : MachineData} (hP : Ph S inputs dst i m0 g d)
    (ht : (task inputs i).1 < 3)
    (hnc : Vertical.covered (vRuns inputs (task inputs i).1) (16 * (g 31).toNat) (16 * (g 31).toNat + 16) = false) :
    ((⟨(task inputs i).1, ht⟩ : Fin 3), (g 31).toNat) ∈ vfoldGroups inputs i := by
  have h1 := hP.first
  have h2 := hP.lt
  rw [hP.en] at h2
  have hm : (g 31).toNat ∈ (List.range' (task inputs i).2 (min ((task inputs i).2 + Vertical.TASK)
      (vNOut inputs (task inputs i).1) - (task inputs i).2)).filter (fun g ↦
        !Vertical.covered (coarsen (inputs ⟨(task inputs i).1, ht⟩).ones 1) (16 * g) (16 * g + 16)) := by
    refine List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨h1, ?_⟩, ?_⟩
    · simp only [Vertical.TASK]; omega
    · simp only [vRuns, ht, ↓reduceDIte] at hnc
      rw [hnc]; rfl
  simp only [vfoldGroups]
  rw [dite_eq_left_of_eq_true (eq_true ht)]
  exact List.mem_map.mpr ⟨_, hm, rfl⟩

/-- **An output group**: data memory at the entry, not wrapping, apart from the stack (the frame
and the callees' stack included) and from the result. -/
theorem out_facts (hpre : VFoldPre rt S inputs r eq dst i inp m0) {j : Fin 3 × Nat}
    (hj : j ∈ vfoldGroups inputs i) :
    vfoldOut dst j ∈ outs inputs dst i m0 ∧ Mapped m0.dmem (vfoldOut dst j).1 1536 ∧
      NoWrap (vfoldOut dst j).1 1536 ∧
      Apart (vfoldOut dst j).1 1536 (rspOf m0 - BitVec.ofNat 64 S) (S + 8) ∧
      Apart (vfoldOut dst j).1 1536 (reg m0 .rdi) 288 := by
  obtain ⟨-, -, -, -, -, -, h7, h8, -⟩ := pre_parts hpre
  have hm : vfoldOut dst j ∈ outs inputs dst i m0 := List.mem_cons_of_mem _ (List.mem_map_of_mem hj)
  obtain ⟨hmap, hnw, hap⟩ := h7 _ hm
  exact ⟨hm, hmap, hnw, hap, ((List.pairwise_cons.mp h8).1 _ (List.mem_map_of_mem hj)).symm⟩

/-- **An output group is apart from each region of a loop's cut** (`loopRs`), given the regions'
ghosts: the frame's and the registers' (`Fixed`), the labels', `Pl`'s. -/
theorem out_apart (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {j : Fin 3 × Nat}
    (hj : j ∈ vfoldGroups inputs i) {c : Cut2} (hc : c.rs.take 15 = loopRs) {G : Nat → BitVec 64}
    {d : MachineData} (hf : Fixed m0 48 G) (hP : Pl S inputs dst i m0 G d)
    (hlab : ∀ l ∈ labs, G (15 + l.2) = (Kraken.label! l.1).toBitVec)
    {r2 : Nat} {b2 : BitVec 64} {n2 : Nat} (hr2 : r2 < 15) (hb : (c.regions G)[r2]? = some (b2, n2)) :
    Apart (vfoldOut dst j).1 1536 b2 n2 := by
  obtain ⟨hmem, -, hnw, hap, hres⟩ := out_facts hpre hj
  obtain ⟨hl1, hl2, hl3⟩ := loc_range hpre hS hP.loc
  obtain ⟨-, -, -, -, -, -, ht3, -⟩ := task_facts hpre
  have ht : (G 30).toNat < 3 := by rw [hP.t]; exact ht3
  have hnw' : NoWrap (vfoldOut dst j).1 (vfoldOut dst j).2 := hnw
  have inpA : ∀ {a : BitVec 64} {n : Nat}, NoWrap a n ∧ Mapped m0.dmem a n ∧ Within inp a n → 0 < n →
      Apart (vfoldOut dst j).1 1536 a n := fun h hn =>
    ((within_off hpre (by omega) h.2.2 h.1 hn).2.1 _ hmem hnw' (by show 0 < 1536; decide)).symm
  have obj : ∀ j < 7, NoWrap (envW m0 j) envSz[j]! ∧ Mapped m0.dmem (envW m0 j) envSz[j]! ∧
      Within inp (envW m0 j) envSz[j]! := fun j hj => env_objs hpre hj
  have lab : ∀ {l : Label} {n : Nat}, (l, n) ∈ labs → G (15 + n) = (Kraken.label! l).toBitVec :=
    fun h => hlab _ h
  have e : (c.regions G)[r2]? = (loopRs.map fun p => (G p.1, p.2))[r2]? := by
    rw [Cut.regions_get, ← List.getElem?_take_of_lt hr2, hc, List.getElem?_map]
  rw [e] at hb
  match r2, hr2, hb with
  | 0, _, hb =>
    cases hb
    dsimp only
    rw [hf.base_eq]
    exact (apart_frame hpre (by omega) hap hnw).1
  | 1, _, hb =>
    cases hb
    dsimp only
    rw [show G 5 = reg m0 .rdi from hf.regs .rdi]
    exact hres
  | 2, _, hb =>
    cases hb
    dsimp only
    rw [show G 4 = reg m0 .rsi from hf.regs .rsi]
    obtain ⟨a, b, c⟩ := envblk_facts hpre
    exact inpA ⟨a, b, c⟩ (by decide)
  | 3, _, hb =>
    cases hb
    dsimp only
    rw [show G 18 = _ from lab (l := gotLabel "memcpy") (n := 3) (by simp [labs])]
    exact ((got_facts hpre (l := "memcpy") (by simp)).2.2.2 _ hmem).symm
  | 4, _, hb =>
    cases hb
    dsimp only
    rw [show G 19 = _ from lab (l := gotLabel "memset") (n := 4) (by simp [labs])]
    exact ((got_facts hpre (l := "memset") (by simp)).2.2.2 _ hmem).symm
  | 5, _, hb =>
    cases hb
    dsimp only
    rw [show G 20 = _ from lab (l := ".LCPI400_0") (n := 5) (by simp [labs])]
    exact ((const_facts hpre (t := (".LCPI400_0", wordsLE [1])) (by simp [consts])).2.2.2.2.1 _ hmem hnw'
      (by show 0 < 1536; decide)).symm
  | 6, _, hb =>
    cases hb
    dsimp only
    rw [show G 21 = _ from lab (l := ".LCPI400_1") (n := 6) (by simp [labs])]
    exact ((const_facts hpre (t := (".LCPI400_1", reduceNibbles ++ reduceNibbles)) (by simp [consts])).2.2.2.2.1
      _ hmem hnw' (by show 0 < 1536; decide)).symm
  | 7, _, hb =>
    cases hb
    dsimp only
    rw [show G 22 = _ from lab (l := oneL) (n := 7) (by simp [labs])]
    exact ((const_facts hpre (t := (oneL, wordsLE [1, 0, 0])) (by simp [consts])).2.2.2.2.1 _ hmem hnw'
      (by show 0 < 1536; decide)).symm
  | 8, _, hb =>
    cases hb
    dsimp only
    exact (apart_on_stack hpre hap (by omega) (by omega)).symm
  | 9, _, hb =>
    cases hb
    dsimp only
    have l8 : (G 23 - BitVec.ofNat 64 8).toNat = (G 23).toNat - 8 :=
      ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)
    rw [hP.ret]
    exact (apart_on_stack hpre hap (by rw [l8]; omega) (by rw [l8]; omega)).symm
  | 10, _, hb =>
    cases hb
    dsimp only
    rw [hP.eqh]
    exact inpA (obj 1 (by decide)) (by decide)
  | 11, _, hb =>
    cases hb
    dsimp only
    rw [hP.chal]
    exact inpA (obj 5 (by decide)) (by decide)
  | 12, _, hb =>
    cases hb
    dsimp only
    rw [hP.outs]
    exact inpA (obj 6 (by decide)) (by decide)
  | 13, _, hb =>
    cases hb
    dsimp only
    rw [hP.runs]
    exact inpA (obj_sub (obj 3 (by decide)) (show 24 * (G 30).toNat + 24 ≤ 72 by omega) (by decide)) (by decide)
  | 14, _, hb =>
    cases hb
    dsimp only
    rw [hP.inpt]
    exact inpA (obj_sub (obj 4 (by decide)) (show 40 * (G 30).toNat + 40 ≤ 120 by omega) (by decide)) (by decide)

/-- **An output group, a cut's region 15, is new**: as `Fresh2` asks, from region 15 on. -/
theorem out_fresh (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {j : Fin 3 × Nat}
    (hj : j ∈ vfoldGroups inputs i) {c : Cut2} (hc : c.rs = loopRs ++ [(50, 1536)]) (hborn : c.born = [8, 9])
    {G : Nat → BitVec 64} {d : MachineData} (hf : Fixed m0 48 G) (hP : Pl S inputs dst i m0 G d)
    (hlab : ∀ l ∈ labs, G (15 + l.2) = (Kraken.label! l.1).toBitVec) (h50 : G 50 = (vfoldOut dst j).1)
    {d' : MachineData} (hk : Kept m0.dmem d'.dmem) : Fresh2 m0 d' (Out S m0) c G 15 := by
  obtain ⟨-, hmap, hnw, hap, -⟩ := out_facts hpre hj
  have hc15 : c.rs.take 15 = loopRs := by rw [hc]; rfl
  have hlen : c.rs.length = 16 := by rw [hc]; rfl
  intro r' hr' b n hb
  have hr : r' = 15 := by
    have := (List.getElem?_eq_some_iff.mp hb).1
    simp only [Cut.regions, List.length_map, hlen] at this
    omega
  subst hr
  rw [Cut.regions_get, hc] at hb
  simp only [show (loopRs ++ [(50, 1536)])[15]? = some (50, 1536) from rfl, Option.map_some,
    Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  rw [h50]
  refine ⟨fun t ht => hk _ (hmap t ht), hnw, fun r2 b2 n2 hne hb2 _ => ?_,
    fun _ => (apart_frame hpre (by omega) hap hnw).2, fun h => absurd h (by rw [hborn]; decide)⟩
  have hr2 : r2 < 15 := by
    have := (List.getElem?_eq_some_iff.mp hb2).1
    simp only [Cut.regions, List.length_map, hlen] at this
    omega
  exact out_apart hpre hS hj hc15 hf hP hlab hr2 hb2

/-- The label regions' ghosts at a cut from `f` on. -/
theorem labs_ghosts {c : Cut2} {Out' : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop}
    {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 Out' H c P g st) (hc : c.rs.take 10 = baseRs) (hl : c.labels = labs) :
    ∀ l ∈ labs, g (15 + l.2) = (Kraken.label! l.1).toBitVec := by
  have hb : ∀ r < 10, ∀ p, baseRs[r]? = some p → (c.envAt k g st.data).base r = g p.1 := fun r hr p hp =>
    Env.base_eq (show (c.regions g)[r]? = some (g p.1, p.2) by
      rw [Cut.regions_get, ← List.getElem?_take_of_lt hr, hc, hp]; rfl)
  have hlk : ∀ l r, labs.lookup l = some r → (c.envAt k g st.data).base r = (Kraken.label! l).toBitVec :=
    fun l r h => hA.m.labels l r (by show c.labels.lookup l = some r; rw [hl]; exact h)
  intro l hl'
  simp only [labs, List.mem_cons, List.not_mem_nil, or_false] at hl'
  rcases hl' with rfl | rfl | rfl | rfl | rfl
  · exact (hb 3 (by decide) _ rfl).symm.trans (hlk _ 3 (by decide))
  · exact (hb 4 (by decide) _ rfl).symm.trans (hlk _ 4 (by decide))
  · exact (hb 5 (by decide) _ rfl).symm.trans (hlk _ 5 (by decide))
  · exact (hb 6 (by decide) _ rfl).symm.trans (hlk _ 6 (by decide))
  · exact (hb 7 (by decide) _ rfl).symm.trans (hlk _ 7 (by decide))

/-- **The output group's address as the code computes it** (`dstG`): tree `t`'s output's address,
the word `8 t` of region 12 (the outputs' addresses), plus `1536 g`. -/
theorem dstG_eval (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 48 ≤ S) {env : Env} {d : MachineData}
    (hM : Mem S inputs dst i m0 d) (h0 : env.mem0 = d.dmem) (h12 : env.base 12 = envW m0 6)
    {t : Fin 3} (h30 : env.vars 30 = BitVec.ofNat 64 t.val) :
    dstG.eval env = off (dst t) (1536 * (env.vars 31).toNat) := by
  obtain ⟨tv, e, n, o, i', x, q, tp, -, -, -, -, -, -, h6, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, ht⟩ := env_m0 hpre
  have e6 : envW m0 6 = q := by rw [envW, word_of_usizeAt h6, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨-, -, hw6⟩ := env_objs hpre (j := 6) (by decide)
  have hu : UsizeAt d.dmem (env.base 12 + BitVec.ofNat 64 (8 * t.val)) (dst t).toNat := by
    rw [h12]
    exact usize_now hpre hS hM (by rw [e6]; exact (ht t).2.2.2)
      (within_sub (n := 24) hw6 (by have := t.isLt; omega))
  have hl : env.load 12 (8 * t.val) 8 = dst t := by
    rw [load_usize (by rw [h0]; exact hu), BitVec.ofNat_toNat, BitVec.setWidth_eq]
  show BinOp.apply .add .W64 (env.load 12 (0 + (BinOp.apply .mul .W64 (env.vars 30) (BitVec.ofNat 64 8)).toNat) 8)
    (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (env.vars 31) (BinOp.apply .mul .W64 (env.vars 31)
      (BitVec.ofNat 64 2))) (BitVec.ofNat 64 9)) = _
  rw [h30, bmul, t8_eq t.isLt, Nat.zero_add, hl, ProverAsm.Bus.X64.ProductsInto.badd, BitVec.add_comm,
    ← ProverAsm.Bus.X64.ProductsInto.badd, grp_addr]

end

end

end ProverAsm.Bus.X64.VFold
