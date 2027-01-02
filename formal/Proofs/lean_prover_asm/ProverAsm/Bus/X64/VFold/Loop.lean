module

public import ProverAsm.Bus.X64.VFold.Local
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.VFold.Cuts
public import ProverAsm.Bus.X64.Products.Closure.KitCovered

/-!
# `vertical::fold`'s task: what the loop's cuts share

- `fresh_ro`: a read-only object new at a cut from `f` on, as `Fresh2` asks;
- `bounds_loop`: the bounds of the loop's cuts (`mk`);
- `vRuns`, `rbuf`, `runs_facts`, `run_obj`: tree `t`'s identity's runs, coarsened once, as the
  code reads them.
-/

namespace ProverAsm.Bus.X64.VFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees ProverAsm.Commit.X64

set_option Elab.async false

@[expose] public section

/-- Tree `t`'s identity's runs, coarsened once; none past the three trees. -/
def vRuns (inputs : Fin 3 → Vertical.Input) (t : Nat) : List (Nat × Nat) :=
  if h : t < 3 then coarsen (inputs ⟨t, h⟩).ones 1 else []

/-- Tree `t`'s runs' buffer. -/
def rbuf (m0 : MachineData) (t : Nat) : BitVec 64 := word m0.dmem (off (off (envW m0 3) (24 * t)) 8)

section
variable [Host] {rt : Runtime} {S k : Nat} {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq}
  {dst : Fin 3 → BitVec 64} {i : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData}

/-- The challenge is 32-aligned. -/
theorem chal_align (hpre : VFoldPre rt S inputs r eq dst i inp m0) : (envW m0 5).toNat % 32 = 0 := by
  obtain ⟨tv, e, n, o, i', x, q, tp, -, -, -, -, -, h5, -, -, -, -, -, -, -, -, -, -, hal, -⟩ :=
    env_m0 hpre
  rw [envW, word_of_usizeAt h5, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  exact hal

/-- **A read-only object new at a cut from `f` on** (region `r ≥ 10`, read-only, the cut's
writable regions among the frame, the result, the local area and the return slot): as `Fresh2`
asks. -/
theorem fresh_ro (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {c : Cut2}
    (hc : c.rs.take 10 = baseRs) (hborn : c.born = [8, 9])
    (hro : ∀ x < c.rs.length, x ∉ c.ro → x = 0 ∨ x = 1 ∨ x = 8 ∨ x = 9)
    {G : Nat → BitVec 64} {d : MachineData} (hk : Kept m0.dmem d.dmem) (hl : LocOk m0 (G 23))
    (h24 : G 24 = G 23 - BitVec.ofNat 64 8) (h17 : G 17 = rspOf m0 - BitVec.ofNat 64 48)
    (h5 : G 5 = reg m0 .rdi) {rg : Nat} {b : BitVec 64} {n : Nat} (hr : 10 ≤ rg) (hrr : rg ∈ c.ro) (hn : 0 < n) (ho : NoWrap b n ∧ Mapped m0.dmem b n ∧ Within inp b n) :
    Mapped d.dmem b n ∧ NoWrap b n ∧
      (∀ r2 b2 n2, r2 ≠ rg → (c.regions G)[r2]? = some (b2, n2) → (rg ∉ c.ro ∨ r2 ∉ c.ro) →
        Apart b n b2 n2) ∧
      (rg ∉ c.born → ∀ j < n, ¬Out S m0 (b + BitVec.ofNat 64 j)) ∧
      (rg ∈ c.born → ∀ j < n, Out S m0 (b + BitVec.ofNat 64 j) ∨ m0.dmem.get? (b + BitVec.ofNat 64 j) = none) := by
  obtain ⟨n1, n2, n3, n4, n5, n6, n7⟩ := ro_new hpre hS hk hl ho hn
  have e : ∀ x < 10, (c.regions G)[x]? = (baseRs.map fun p => (G p.1, p.2))[x]? := fun x hx => by
    rw [Cut.regions_get, ← hc, List.getElem?_map, List.getElem?_take_of_lt hx]
  refine ⟨n1, n2, fun r2 b2 n2' hne hb2 hro2 => ?_, fun _ => n7,
    fun hb' => absurd hb' (by rw [hborn]; simp; omega)⟩
  have hlen : r2 < c.rs.length := by
    have := (List.getElem?_eq_some_iff.mp hb2).1
    simpa [Cut.regions] using this
  rcases hro r2 hlen (hro2.resolve_left (not_not.mpr hrr)) with rfl | rfl | rfl | rfl
  · rw [e 0 (by decide)] at hb2; cases hb2; rw [h17]; exact n3
  · rw [e 1 (by decide)] at hb2; cases hb2; rw [h5]; exact n4
  · rw [e 8 (by decide)] at hb2; cases hb2; exact n5
  · rw [e 9 (by decide)] at hb2; cases hb2; rw [h24]; exact n6

/-- **A cut's last region, a read-only object new at the edge**: `Fresh2` from it on. -/
theorem fresh_one (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {c : Cut2}
    (hc : c.rs.take 10 = baseRs) (hborn : c.born = [8, 9])
    (hro : ∀ x < c.rs.length, x ∉ c.ro → x = 0 ∨ x = 1 ∨ x = 8 ∨ x = 9) {rg : Nat}
    (hlen : c.rs.length = rg + 1) (hr : 10 ≤ rg) (hrr : rg ∈ c.ro)
    {G : Nat → BitVec 64} {d : MachineData} (hk : Kept m0.dmem d.dmem) (hl : LocOk m0 (G 23))
    (h24 : G 24 = G 23 - BitVec.ofNat 64 8) (h17 : G 17 = rspOf m0 - BitVec.ofNat 64 48)
    (h5 : G 5 = reg m0 .rdi) {b : BitVec 64} {n : Nat} (hb : (c.regions G)[rg]? = some (b, n))
    (hn : 0 < n) (ho : NoWrap b n ∧ Mapped m0.dmem b n ∧ Within inp b n) :
    Fresh2 m0 d (Out S m0) c G rg := by
  intro r' hr' b' n' hb'
  have : r' = rg := by
    have := (List.getElem?_eq_some_iff.mp hb').1
    simp only [Cut.regions, List.length_map] at this
    omega
  subst this
  rw [hb] at hb'
  cases hb'
  exact fresh_ro hpre hS hc hborn hro hk hl h24 h17 h5 hr hrr hn ho

/-- **The aliases of a cut with one more region** (`rg`, its base `e`): the return slot's, `e`'s. -/
theorem alias_one {c : Cut2} (hc : c.rs.take 10 = baseRs) {e : Sym} {rg n : Nat}
    (hal : c.aliases = [(.ptr 8 (-8), 9, 0), (e, rg, 0)]) {G : Nat → BitVec 64} {d : MachineData}
    (h24 : G 24 = G 23 - BitVec.ofNat 64 8) {b : BitVec 64}
    (hb : (c.envAt k G d).regions[rg]? = some (b, n)) (he : e.eval (c.envAt k G d) = b) :
    ∀ q ∈ c.aliases, q.1.eval (c.envAt k G d) = (c.envAt k G d).base q.2.1 + BitVec.ofInt 64 q.2.2 := by
  intro q hq
  rw [hal] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl
  · exact alias_ret hc h24 d
  · rw [he, Env.base_eq hb, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero]

/-- **The bounds of the loop's cuts**: `alignB`, the challenge 32-aligned (region 11), the tree
below 3 (ghost 30). -/
theorem bounds_loop (hpre : VFoldPre rt S inputs r eq dst i inp m0) {c : Cut2} (hc : c.rs.take 10 = baseRs)
    (hcb : c.bounds = alignB ++ [alignFact 11 32, alignFact 11 16, (.var 30, 3)]) {G : Nat → BitVec 64} (hl : LocOk m0 (G 23)) (h21 : G 21 = (Kraken.label! ".LCPI400_1").toBitVec)
    {d : MachineData} (h11 : (c.envAt k G d).base 11 = envW m0 5) (h30 : (G 30).toNat < 3) :
    ∀ q ∈ c.bounds, (q.1.eval (c.envAt k G d)).toNat < q.2 := by
  have hal := chal_align hpre
  intro q hq
  rw [hcb] at hq
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with hq | rfl | rfl | rfl
  · exact alignB_ok hpre hc hl h21 d q hq
  · show (BinOp.apply .and .W64 ((c.envAt k G d).base 11 + BitVec.ofInt 64 0)
      (BitVec.ofNat 64 (32 - 1))).toNat < 1
    rw [h11, ProverAsm.Bus.X64.ProductsInto.band, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
      BitVec.toNat_and, show (BitVec.ofNat 64 (32 - 1)).toNat = 2 ^ 5 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    omega
  · show (BinOp.apply .and .W64 ((c.envAt k G d).base 11 + BitVec.ofInt 64 0)
      (BitVec.ofNat 64 (16 - 1))).toNat < 1
    rw [h11, ProverAsm.Bus.X64.ProductsInto.band, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
      BitVec.toNat_and, show (BitVec.ofNat 64 (16 - 1)).toNat = 2 ^ 4 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
    omega
  · exact h30

/-- **Tree `t`'s runs**: its `Vec`'s buffer and length at the entry, the runs there, sorted. -/
theorem runs_facts (hpre : VFoldPre rt S inputs r eq dst i inp m0) {t : Nat} (ht : t < 3) :
    UsizeAt m0.dmem (off (off (envW m0 3) (24 * t)) 8) (rbuf m0 t).toNat ∧
      UsizeAt m0.dmem (off (off (envW m0 3) (24 * t)) 16) (vRuns inputs t).length ∧
      RangesAt m0.dmem (rbuf m0 t) (vRuns inputs t) ∧
      Within inp (rbuf m0 t) (16 * (vRuns inputs t).length) ∧ Sorted (vRuns inputs t) ∧
      rbuf m0 t ≠ 0 := by
  obtain ⟨tv, e, n, o, i', x, q, tp, -, -, -, h3, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, htr⟩ := env_m0 hpre
  have ho : envW m0 3 = o := by rw [envW, word_of_usizeAt h3, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨p, ⟨cap, -, hp, hl, -, -, hp0, -⟩, hrs, -, hwp⟩ := (htr ⟨t, ht⟩).2.1
  have hv : vRuns inputs t = coarsen (inputs ⟨t, ht⟩).ones 1 := by simp only [vRuns, ht, ↓reduceDIte]
  have hb : rbuf m0 t = p := by
    rw [rbuf, ho, word_of_usizeAt hp, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hb, hv, ho]
  exact ⟨hp, hl, hrs, hwp, sorted_coarsen (hpre.2.2.2.1 ⟨t, ht⟩).2.2.1.1 1, hp0⟩

/-- **An object within the bytes the task reads** is shorter than memory. -/
theorem size_lt (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 48 ≤ S) {a : BitVec 64} {n : Nat}
    (hw : Within inp a n) (hnw : NoWrap a n) : n < 2 ^ 64 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · decide
  have hap := (within_off hpre hS hw hnw hn).1
  have hsf := stack_facts hpre
  have := rsp_sub_toNat hpre (n := S) le_rfl
  unfold Apart at hap
  unfold NoWrap at hnw
  omega

omit [Host] in
/-- **Run `j` of a list of runs at `buf`** (16 bytes from `16 j`): not wrapping, data memory,
within the bytes the task reads; its start and end `usize`s. -/
theorem rng_obj {buf : BitVec 64} {l : List (Nat × Nat)} (hrs : RangesAt m0.dmem buf l)
    (hw : Within inp buf (16 * l.length)) {j : Nat} (hj : j < l.length) :
    (NoWrap (off buf (16 * j)) 16 ∧ Mapped m0.dmem (off buf (16 * j)) 16 ∧
      Within inp (off buf (16 * j)) 16) ∧
    UsizeAt m0.dmem (off buf (16 * j)) (l.getD j (0, 0)).1 ∧
    UsizeAt m0.dmem (off buf (16 * j + 8)) (l.getD j (0, 0)).2 := by
  obtain ⟨hnw, hrs⟩ := hrs
  obtain ⟨h1, h2⟩ := hrs j hj
  have hg : l.getD j (0, 0) = l[j] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  rw [hg]
  refine ⟨obj_sub ⟨hnw, ?_, hw⟩ (show 16 * j + 16 ≤ 16 * l.length by omega) (by decide), h1, h2⟩
  refine mapped_cover fun x hx => ?_
  obtain ⟨u1, u2⟩ := hrs (x / 16) (by omega)
  by_cases hx8 : x % 16 < 8
  · exact ⟨16 * (x / 16), _, by omega, by omega, u1⟩
  · exact ⟨16 * (x / 16) + 8, _, by omega, by omega, u2⟩

/-- **A `usize` the task reads, as the code loads it** at `o` into region `rg` (based at `a`). -/
theorem load_now (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 48 ≤ S) {env : Env} {d : MachineData}
    (hM : Mem S inputs dst i m0 d) (h0 : env.mem0 = d.dmem) {rg o v : Nat} {a : BitVec 64}
    (hb : env.base rg = a) (hu : UsizeAt m0.dmem (off a o) v) (hw : Within inp (off a o) 8) :
    env.load rg o 8 = BitVec.ofNat 64 v :=
  load_usize (by rw [hb, h0]; exact usize_now hpre hS hM hu hw)

/-- **Run `j`'s start and end as the code loads them** (region `rg` at the run, or at its end). -/
theorem rng_load (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 48 ≤ S) {env : Env} {d : MachineData}
    (hM : Mem S inputs dst i m0 d) (h0 : env.mem0 = d.dmem) {buf : BitVec 64} {l : List (Nat × Nat)}
    (hrs : RangesAt m0.dmem buf l) (hw : Within inp buf (16 * l.length)) {j rg : Nat} (hj : j < l.length) :
    (env.base rg = off buf (16 * j) → env.load rg 0 8 = BitVec.ofNat 64 (l.getD j (0, 0)).1) ∧
    (env.base rg = off buf (16 * j + 8) → env.load rg 0 8 = BitVec.ofNat 64 (l.getD j (0, 0)).2) := by
  obtain ⟨⟨-, -, hw'⟩, u1, u2⟩ := rng_obj hrs hw hj
  refine ⟨fun hb => load_usize ?_, fun hb => load_usize ?_⟩
  · rw [hb, h0, BitVec.add_zero]
    exact usize_now hpre hS hM u1 (by simpa [off] using within_sub hw' (o := 0) (n' := 8) (by omega))
  · rw [hb, h0, BitVec.add_zero]
    exact usize_now hpre hS hM u2 (by rw [← off_off]; exact within_sub hw' (o := 8) (n' := 8) (by omega))

/-- Run `j` of tree `t`'s coarsened runs (`rng_obj`). -/
theorem run_obj (hpre : VFoldPre rt S inputs r eq dst i inp m0) {t j : Nat} (ht : t < 3)
    (hj : j < (vRuns inputs t).length) :
    (NoWrap (off (rbuf m0 t) (16 * j)) 16 ∧ Mapped m0.dmem (off (rbuf m0 t) (16 * j)) 16 ∧
      Within inp (off (rbuf m0 t) (16 * j)) 16) ∧
    UsizeAt m0.dmem (off (rbuf m0 t) (16 * j)) ((vRuns inputs t).getD j (0, 0)).1 ∧
    UsizeAt m0.dmem (off (rbuf m0 t) (16 * j + 8)) ((vRuns inputs t).getD j (0, 0)).2 :=
  rng_obj (runs_facts hpre ht).2.2.1 (runs_facts hpre ht).2.2.2.1 hj

/-- Run `j` of tree `t`'s coarsened runs as the code loads it (`rng_load`). -/
theorem run_load (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 48 ≤ S) {env : Env} {d : MachineData}
    (hM : Mem S inputs dst i m0 d) (h0 : env.mem0 = d.dmem) {t j rg : Nat} (ht : t < 3)
    (hj : j < (vRuns inputs t).length) :
    (env.base rg = off (rbuf m0 t) (16 * j) →
      env.load rg 0 8 = BitVec.ofNat 64 ((vRuns inputs t).getD j (0, 0)).1) ∧
    (env.base rg = off (rbuf m0 t) (16 * j + 8) →
      env.load rg 0 8 = BitVec.ofNat 64 ((vRuns inputs t).getD j (0, 0)).2) :=
  rng_load (rg := rg) hpre hS hM h0 (runs_facts hpre ht).2.2.1 (runs_facts hpre ht).2.2.2.1 hj

/-- Tree `t`'s coarsened runs' count fits. -/
theorem runs_len (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 48 ≤ S) {t : Nat} (ht : t < 3) :
    16 * (vRuns inputs t).length < 2 ^ 64 :=
  size_lt hpre hS (runs_facts hpre ht).2.2.2.1 (runs_facts hpre ht).2.2.1.1

/-- Tree `t`'s input; none past the three trees. -/
def vIn (inputs : Fin 3 → Vertical.Input) (t : Nat) : Vertical.Input :=
  if h : t < 3 then inputs ⟨t, h⟩ else ⟨.rows #[], []⟩

/-- Tree `t`'s input's address. -/
def inA (m0 : MachineData) (t : Nat) : BitVec 64 := off (envW m0 4) (40 * t)

/-- Tree `t`'s input's identity runs' buffer. -/
def ibuf (m0 : MachineData) (t : Nat) : BitVec 64 := word m0.dmem (off (inA m0 t) 24)

/-- **Tree `t`'s input** at the entry, within the bytes the task reads. -/
theorem input_at (hpre : VFoldPre rt S inputs r eq dst i inp m0) {t : Nat} (ht : t < 3) :
    InputAt inp m0.dmem (inA m0 t) (vIn inputs t) ∧ Within inp (inA m0 t) 40 ∧ VInputOk (vIn inputs t) := by
  obtain ⟨tv, e, n, o, i', x, q, tp, -, -, -, -, h4, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, htr⟩ := env_m0 hpre
  have hi : envW m0 4 = i' := by rw [envW, word_of_usizeAt h4, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hv : vIn inputs t = inputs ⟨t, ht⟩ := by simp only [vIn, ht, ↓reduceDIte]
  have hw := (env_objs hpre (j := 4) (by decide)).2.2
  rw [hv, inA]
  exact ⟨by rw [hi]; exact (htr ⟨t, ht⟩).2.2.1,
    within_sub hw (show 40 * t + 40 ≤ envSz[4]! by simp [envSz]; omega), (hpre.2.2.2.1 ⟨t, ht⟩).2.2.1⟩

/-- **Tree `t`'s input's identity runs**: their buffer and count at the entry, the runs there,
sorted. -/
theorem ones_facts (hpre : VFoldPre rt S inputs r eq dst i inp m0) {t : Nat} (ht : t < 3) :
    UsizeAt m0.dmem (off (inA m0 t) 24) (ibuf m0 t).toNat ∧
      UsizeAt m0.dmem (off (inA m0 t) 32) (vIn inputs t).ones.length ∧
      RangesAt m0.dmem (ibuf m0 t) (vIn inputs t).ones ∧
      Within inp (ibuf m0 t) (16 * (vIn inputs t).ones.length) ∧ Sorted (vIn inputs t).ones := by
  obtain ⟨⟨-, -, p, hp, hl, hrs, hw⟩, -, hok⟩ := input_at hpre ht
  have hb : ibuf m0 t = p := by rw [ibuf, word_of_usizeAt hp, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hb]
  exact ⟨hp, hl, hrs, hw, hok.1⟩

/-- **The runs' header as the code loads it** (region `r` at tree `t`'s `Vec`): the buffer, the
count. -/
theorem runs_hdr (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 48 ≤ S) {env : Env} {d : MachineData}
    (hM : Mem S inputs dst i m0 d) (h0 : env.mem0 = d.dmem) {t rg : Nat} (ht : t < 3)
    (hb : env.base rg = off (envW m0 3) (24 * t)) :
    env.load rg 8 8 = rbuf m0 t ∧ env.load rg 16 8 = BitVec.ofNat 64 (vRuns inputs t).length := by
  obtain ⟨u8, u16, -⟩ := runs_facts hpre (inputs := inputs) ht
  have hw := (env_objs hpre (j := 3) (by decide)).2.2
  have w : ∀ o, o ≤ 16 → Within inp (off (off (envW m0 3) (24 * t)) o) 8 := fun o ho => by
    rw [off_off]; exact within_sub hw (show 24 * t + o + 8 ≤ envSz[3]! by simp [envSz]; omega)
  refine ⟨?_, load_usize (by rw [hb, h0]; exact usize_now hpre hS hM u16 (w 16 le_rfl))⟩
  rw [load_usize (by rw [hb, h0]; exact usize_now hpre hS hM u8 (w 8 (by omega))), BitVec.ofNat_toNat,
    BitVec.setWidth_eq]


end

end

end ProverAsm.Bus.X64.VFold
