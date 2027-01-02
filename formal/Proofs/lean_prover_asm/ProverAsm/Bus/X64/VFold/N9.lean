module

public import ProverAsm.Bus.X64.VFold.Stage
public import ProverAsm.Bus.X64.VFold.Call
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverAsm.Bus.X64.VFold.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Bus.FoldClosure4
import ProverAsm.Heavy
public meta import ProverAsm.Bus.X64.VFold.Call
public meta import ProverAsm.Bus.X64.VFold.Local

/-!
# `vertical::fold`'s task: the first input group, the group not covered

At `n9` the code stages the identity at 5632 and asks for `inputs[t].get(2 g)`: the input's runs
empty, rows go to `rw2` (`to_rw2`), groups past the end keep the identity (`to_g2_ones`), the others
are copied (`memcpy`, `copy_g2`); runs, their search (`n9_probe`, `n9_last`). The edges to `rw2`
and `g2` hold from any loop's cut, as the search's `f2` and `e2` also take them.

The staged group is a cut's words (`sgW`), ghosts from 400: `groupOf (stG g 400)`.
-/

namespace ProverAsm.Bus.X64.VFold

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Runtime.X64 ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64 ProverAsm.Bus.X64.Products
open ProverAsm.Bus.X64.Products.Closure
open ProverAsm.Model.Gkr ProverAsm.Contract.Bus.Callees ProverAsm.Commit.X64
open ProverX64V3Clmul.Bus.FoldClosure4

set_option Elab.async false

@[expose] public section

sym_walk wN9 := run code jumpTargets cuts n9.i n9.S

/-- A staged group's ghosts from `b` (`sgW`): block `v`'s word `(k, j)` is ghost `b + 12 v + 4 k + j`. -/
def stG (g : Nat → BitVec 64) (b : Nat) : Fin 16 → Fin 3 → Fin 4 → BitVec 64 :=
  fun v k j => g (b + (12 * v.val + 4 * k.val + j.val))

/-- Tree `t`'s input's data's buffer. -/
def dbuf (m0 : MachineData) (t : Nat) : BitVec 64 := word m0.dmem (off (inA m0 t) 8)

/-- An input's tag: `0` rows, `1` groups. -/
def tagOf (x : Vertical.Input) : Nat :=
  match x.data with
  | .rows _ => 0
  | .groups _ => 1

/-- An input's length: its rows or its groups. -/
def dlenOf (x : Vertical.Input) : Nat :=
  match x.data with
  | .rows v => v.size
  | .groups gs => gs.size

/-- `2 g`, as the code doubles. -/
def g2S : Sym := .bin .add .W64 (.var 31) (.var 31)

/-- The edge from `n9` to `rw2`. -/
def σN9R : List (Nat × Sym) :=
  [(47, g2S), (48, .load 14 8 8), (49, .load 14 16 8), (37, .load 14 24 8), (46, .load 14 32 8)]

/-- The input's runs' count halved. -/
def hlf2S : Sym := .bin .shr .W64 (.load 14 32 8) (.lit 1)

/-- The edge from `n9` to `p2`. -/
def σN9P : List (Nat × Sym) :=
  [(37, .load 14 24 8), (38, .bin .shl .W64 (.var 31) (.lit 5)), (39, hlf2S), (40, .lit 0),
    (41, .load 14 32 8), (42, hlf2S), (43, .bin .shl .W64 hlf2S (.lit 4)),
    (44, .bin .add .W64 (.load 14 24 8) (.bin .shl .W64 hlf2S (.lit 4))), (46, .load 14 32 8), (47, g2S)]

/-- The edge from `n9` to `f2`. -/
def σN9F : List (Nat × Sym) :=
  [(37, .load 14 24 8), (38, .bin .shl .W64 (.var 31) (.lit 5)), (39, .lit 0), (43, .lit 0),
    (44, .bin .add .W64 (.load 14 24 8) (.lit 0)), (46, .load 14 32 8), (47, g2S)]

/-- The edge from `n9`'s copy to `g2`. -/
def σN9C : List (Nat × Sym) := [(47, g2S), (37, .load 14 24 8), (46, .load 14 32 8)]

/-- A copied group's words at the local area's `o` as the call's memory results, ghosts from `b`. -/
def resS (o b : Nat) : List (Nat × Nat × Nat) := (List.range' b 192).map fun y => (8, o + 8 * (y - b), y)

/-- The input's runs from the second search on: their buffer (ghost 37) and count (46). -/
structure Runs [Kraken.Labels] (inputs : Fin 3 → Vertical.Input) (i : Nat) (m0 : MachineData)
    (g : Nat → BitVec 64) : Prop where
  rb : g 37 = ibuf m0 (task inputs i).1
  rc : g 46 = BitVec.ofNat 64 (tOnes inputs i).length

/-- The edges to `g2` with the identity staged: `2 g` (ghost 47), the runs (37, 46), the identity's
words. -/
def onesE (s47 s37 s46 : Sym) : List (Nat × Sym) := (47, s47) :: (37, s37) :: (46, s46) :: onesσ 400

/-- At the rows' path `rw2`: `Ph`, `2 g` (ghost 47) not covered, the rows (48) and their count (49). -/
structure Prw2 [Kraken.Labels] (S : Nat) (inputs : Fin 3 → Vertical.Input) (dst : Fin 3 → BitVec 64)
    (i : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Ph S inputs dst i m0 g d, Runs inputs i m0 g where
  g47 : g 47 = BitVec.ofNat 64 (2 * (g 31).toNat)
  nc : Vertical.covered (tOnes inputs i) (16 * (2 * (g 31).toNat)) (16 * (2 * (g 31).toNat) + 16) = false
  rows : ∃ v, (vIn inputs (task inputs i).1).data = .rows v ∧ g 48 = dbuf m0 (task inputs i).1 ∧
    g 49 = BitVec.ofNat 64 v.size

/-- After the first input group (`g2`): `Ph`, `2 g` (ghost 47), group `2 g` of the input staged at
5632 (ghosts from 400), the runs. -/
structure Pg2 [Kraken.Labels] (S : Nat) (inputs : Fin 3 → Vertical.Input) (dst : Fin 3 → BitVec 64)
    (i : Nat) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Ph S inputs dst i m0 g d, Runs inputs i m0 g where
  g47 : g 47 = BitVec.ofNat 64 (2 * (g 31).toNat)
  st : groupOf (stG g 400) = (vIn inputs (task inputs i).1).get (2 * (g 31).toNat)

/-! ## Lookups -/

theorem lookup_range' {F : Nat → Sym} : ∀ (n s x : Nat), s ≤ x → x < s + n →
    ((List.range' s n).map fun y => (y, F y)).lookup x = some (F x)
  | 0, _, _, h1, h2 => by omega
  | n + 1, s, x, h1, h2 => by
    rw [List.range'_succ, List.map_cons, List.lookup_cons]
    by_cases e : x = s
    · subst e; simp
    · rw [show (x == s) = false from beq_false_of_ne e]
      exact lookup_range' n (s + 1) x (by omega) (by omega)

theorem lookup_range'_lt {F : Nat → Sym} : ∀ (n s x : Nat), x < s →
    ((List.range' s n).map fun y => (y, F y)).lookup x = none
  | 0, _, _, _ => rfl
  | n + 1, s, x, h => by
    rw [List.range'_succ, List.map_cons, List.lookup_cons, show (x == s) = false from beq_false_of_ne (by omega)]
    exact lookup_range'_lt n (s + 1) x (by omega)

theorem onesσ_eq (b : Nat) : onesσ b =
    (List.range' b 192).map fun y => (y, if (y - b) % 12 < 4 then .var 99 else .lit 0) := by
  unfold onesσ
  rw [List.range'_eq_map_range, List.map_map]
  congr 1
  funext q
  simp

theorem onesσ_res (b : Nat) {q : Nat} (hq : q < 192) :
    (onesσ b).lookup (b + q) = some (if q % 12 < 4 then .var 99 else .lit 0) := by
  rw [onesσ_eq, lookup_range' 192 b _ (by omega) (by omega), Nat.add_sub_cancel_left]

theorem onesE_res {s47 s37 s46 : Sym} {q : Nat} (hq : q < 192) :
    (onesE s47 s37 s46).lookup (400 + q) = some (if q % 12 < 4 then .var 99 else .lit 0) := by
  rw [onesE, List.lookup_cons, show (400 + q == 47) = false from beq_false_of_ne (by omega), List.lookup_cons,
    show (400 + q == 37) = false from beq_false_of_ne (by omega), List.lookup_cons,
    show (400 + q == 46) = false from beq_false_of_ne (by omega), onesσ_res 400 hq]

/-- **The identity staged**: the ghosts from `b` an edge sets to the identity's words. -/
theorem stG_ones [Host] {c : Cut2} {k : Nat} {g : Nat → BitVec 64} {d : MachineData} {σ : List (Nat × Sym)}
    {b : Nat} (hσ : ∀ q < 192, σ.lookup (b + q) = some (if q % 12 < 4 then .var 99 else .lit 0))
    (h99 : g 99 = 1#64) :
    groupOf (stG (gOf σ (c.envAt k g d)) b) = Vertical.onesGroup := by
  rw [onesGroup_eq]
  congr 1
  funext v kk jj
  have hq : 12 * v.val + 4 * kk.val + jj.val < 192 := by omega
  show (sv σ (b + (12 * v.val + 4 * kk.val + jj.val))).eval (c.envAt k g d) = _
  rw [sv, hσ _ hq, Option.getD_some, show 12 * v.val + 4 * kk.val + jj.val = 12 * v.val + (4 * kk.val + jj.val) by omega,
    Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega : 4 * kk.val + jj.val < 12)]
  split_ifs with h4 h0 h0
  · exact h99
  · omega
  · omega
  · rfl

/-- A four-byte load of a word memory holds. -/
theorem load4 {env : Env} {rg : Nat} {a : BitVec 64} (hb : env.base rg = a) {v : Nat}
    (hW : WordAt env.mem0 a 4 v) : env.load rg 0 4 = BitVec.ofNat 64 v := by
  unfold Env.load
  rw [ofBytes_natCast, BitVec.ofInt_natCast, ← hW.2, hb]
  congr 1
  unfold wordOf
  simp only [List.range_succ, List.range_zero, List.nil_append, List.map_append, List.map_cons, List.map_nil,
    List.sum_append, List.sum_cons, List.sum_nil, natOfBytes_append_single, List.length_append, List.length_cons,
    List.length_nil, Nat.zero_add, Nat.reduceAdd]
  rw [show ∀ x : UInt8, Nat.ofBytes [x] = x.toNat from fun x => by simp [Nat.ofBytes]]
  ring

section
variable [Host] {rt : Runtime} {S : Nat} {inputs : Fin 3 → Vertical.Input} {r : E} {eq : SplitEq}
  {dst : Fin 3 → BitVec 64} {i : Nat} {inp : BitVec 64 → Prop} {m0 : MachineData} {k : Nat}
variable {C : WConf} [WIn C (TaskW S (outs inputs dst i m0) m0)]

/-- **Tree `t`'s input's header as the code loads it** (region `rg` at the input): the tag, the
data's buffer and length, the runs' buffer and count. -/
theorem inp_hdr (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 48 ≤ S) {env : Env} {d : MachineData}
    (hM : Mem S inputs dst i m0 d) (h0 : env.mem0 = d.dmem) {t rg : Nat} (ht : t < 3)
    (hb : env.base rg = inA m0 t) :
    env.load rg 0 4 = BitVec.ofNat 64 (tagOf (vIn inputs t)) ∧ env.load rg 8 8 = dbuf m0 t ∧
      env.load rg 16 8 = BitVec.ofNat 64 (dlenOf (vIn inputs t)) ∧ env.load rg 24 8 = ibuf m0 t ∧
      env.load rg 32 8 = BitVec.ofNat 64 (vIn inputs t).ones.length := by
  obtain ⟨⟨-, hdat, _p, hp, hl, -, -⟩, hw, -⟩ := input_at hpre ht
  have w : ∀ o, o + 8 ≤ 40 → Within inp (off (inA m0 t) o) 8 := fun o ho => within_sub hw ho
  have ptr : ∀ {o : Nat} {p : BitVec 64}, o + 8 ≤ 40 → PtrAt m0.dmem (off (inA m0 t) o) p →
      env.load rg o 8 = word m0.dmem (off (inA m0 t) o) := fun ho hp' => by
    rw [load_now hpre hS hM h0 hb hp' (w _ ho), word_of_usizeAt hp']
  have tag : ∀ {v : Nat}, WordAt m0.dmem (inA m0 t) 4 v → env.load rg 0 4 = BitVec.ofNat 64 v := fun hW =>
    load4 hb ⟨fun j hj => by
        rw [h0, byte_now hpre hS hM (by simpa using hw j (by omega))]; exact hW.1 j hj,
      by
        rw [← hW.2]; unfold wordOf; congr 1; apply List.map_congr_left; intro j hj
        rw [h0, byte_now hpre hS hM (by simpa using hw j (by have := List.mem_range.mp hj; omega))]⟩
  rcases hd : (vIn inputs t).data with v | gs <;> rw [hd] at hdat <;> obtain ⟨htag, q, hq, hsz, -⟩ := hdat <;>
    simp only [tagOf, dlenOf, hd] <;>
    exact ⟨tag htag, ptr (by omega) hq, load_now hpre hS hM h0 hb hsz (w 16 (by omega)), ptr (by omega) hp,
      load_now hpre hS hM h0 hb hl (w 32 (by omega))⟩

omit [Host] in
theorem shl5v (x : BitVec 64) (h : 32 * x.toNat < 2 ^ 64) :
    x <<< 5 = BitVec.ofNat 64 (16 * (2 * x.toNat)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq, show x.toNat * 2 ^ 5 = 16 * (2 * x.toNat) by ring,
    Nat.mod_eq_of_lt (by omega)]

omit [Host] in
theorem dbl_eval (x : BitVec 64) :
    BinOp.apply .add .W64 x x = BitVec.ofNat 64 (2 * x.toNat) := by
  rw [ProverAsm.Bus.X64.ProductsInto.badd, ofNat_toNat64 x, toNat_of x.isLt, ← BitVec.ofNat_add, ← Nat.two_mul]

omit [Host] in
/-- An input's group not covered, past the end of its groups: the identity. -/
theorem get_past {x : Vertical.Input} {gs : Array (Option Vertical.Group)} (hd : x.data = .groups gs)
    {g : Nat} (hnc : Vertical.covered x.ones (16 * g) (16 * g + 16) = false) (hg : gs.size ≤ g) :
    x.get g = Vertical.onesGroup := by
  unfold Vertical.Input.get
  rw [hnc, hd]
  simp only [Bool.false_eq_true, ↓reduceIte, Vertical.written, Array.getElem?_eq_none hg]

omit [Host] in
/-- A walk's leaf writes within its limits. -/
theorem edgeOk2_within {σ : List (Nat × Sym)} {A B : Cut2} {p : Nat} {Sy : SState} {lim : List (Nat × Nat × Nat)}
    (h : edgeOk2 σ A B p Sy lim = true) : writesWithin Sy lim = true := by
  simp only [edgeOk2, Bool.and_eq_true] at h
  exact h.1.1.2

/-- A ghost an edge does not set keeps its value. -/
theorem sv_keep {σ : List (Nat × Sym)} {env : Env} {j : Nat} (h : σ.lookup j = none) :
    (sv σ j).eval env = Sym.eval env (.var j) := by
  simp only [sv, h, Option.getD_none]

/-- The facts of the leaves of a walk from a loop's cut `A` with `Ph`: the input's header (region 14). -/
theorem stage_ctx (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hAc : A.rs.take 10 = baseRs)
    (hAl : A.S.labels.lookup ".LCPI400_1" = some 6) (hA14 : A.rs[14]? = some (29, 40)) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) A P g st)
    (hP : Ph S inputs dst i m0 g st.data) :
    (task inputs i).1 < 3 ∧ (g 31).toNat + 1 < 2 ^ 58 ∧ g 21 = (Kraken.label! ".LCPI400_1").toBitVec ∧
      g 17 = rspOf m0 - BitVec.ofNat 64 48 ∧ g 5 = reg m0 .rdi ∧ (g 30).toNat < 3 ∧
      (∀ {st' : MachineState} {Sy : SState}, Match (A.envAt k g st.data) Sy st'.data →
        writesWithin Sy dirtyB = true → Mem S inputs dst i m0 st'.data) ∧
      (∀ {st' : MachineState} {Sy : SState}, Match (A.envAt k g st.data) Sy st'.data →
        Kept m0.dmem st'.data.dmem) ∧
      let t := (task inputs i).1
      let env := A.envAt k g st.data
      env.load 14 0 4 = BitVec.ofNat 64 (tagOf (vIn inputs t)) ∧ env.load 14 8 8 = dbuf m0 t ∧
      env.load 14 16 8 = BitVec.ofNat 64 (dlenOf (vIn inputs t)) ∧ env.load 14 24 8 = ibuf m0 t ∧
      env.load 14 32 8 = BitVec.ofNat 64 (vIn inputs t).ones.length := by
  obtain ⟨ht3, -, h31, h21, h17, h5, h30⟩ := loop_facts hpre (by omega) hA hAc hAl hP
  have hb14 : (A.envAt k g st.data).base 14 = inA m0 (task inputs i).1 := by
    rw [Env.base_eq (show (A.envAt k g st.data).regions[14]? = some (g 29, 40) by
      show (A.regions g)[14]? = _
      rw [Cut.regions_get, hA14]; rfl), hP.inpt, hP.t]
    rfl
  exact ⟨ht3, h31, h21, h17, h5, h30, fun hm hw => mem_dirty hpre hS hAc hA hP.toBase hm hw,
    fun hm => hA.kept.trans (hm.kept_ro hA.wf), inp_hdr hpre (by omega) hP.mem rfl ht3 hb14⟩

/-- **A loop's cut without regions of its own** (`B`), given `Ph`: `Fresh2`, its aliases, its bounds. -/
theorem loop_post (hpre : VFoldPre rt S inputs r eq dst i inp m0) {B : Cut2} (hBr : B.rs = loopRs)
    (hBal : B.aliases = [(.ptr 8 (-8), 9, 0)])
    (hBb : B.bounds = alignB ++ [alignFact 11 32, alignFact 11 16, (.var 30, 3)])
    {G : Nat → BitVec 64} {d : MachineData} (hP : Ph S inputs dst i m0 G d)
    (h21 : G 21 = (Kraken.label! ".LCPI400_1").toBitVec) (h30 : (G 30).toNat < 3) :
    Fresh2 m0 d (Out S m0) B G 15 ∧
      (∀ q ∈ B.aliases, q.1.eval (B.envAt k G d) = (B.envAt k G d).base q.2.1 + BitVec.ofInt 64 q.2.2) ∧
      ∀ q ∈ B.bounds, (q.1.eval (B.envAt k G d)).toNat < q.2 := by
  have hc : B.rs.take 10 = baseRs := by rw [hBr]; rfl
  have h11 : (B.envAt k G d).regions[11]? = some (G 26, 192) := by
    show (B.regions G)[11]? = _
    rw [Cut.regions_get, hBr]
    rfl
  refine ⟨fresh2_none (by rw [hBr]; decide), fun q hq => ?_,
    bounds_loop hpre hc hBb hP.loc h21 (by rw [Env.base_eq h11]; exact hP.chal) h30⟩
  rw [hBal, List.mem_singleton] at hq
  subst hq
  exact alias_ret (k := k) hc hP.ret d

/-- **An edge to a loop's cut** `B` without regions of its own, from a loop's cut `A` with `Ph`
(`σ` keeps the ghosts below 37, `1` and the message's): at `B` with `P'`, given `Ph`, and a kept
fact `X` (`XKeep`) carried. -/
theorem to_loop (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {A B : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hAc : A.rs.take 10 = baseRs)
    (hAl : A.S.labels.lookup ".LCPI400_1" = some 6) (hA14 : A.rs[14]? = some (29, 40)) {g : Nat → BitVec 64}
    {st st' : MachineState} {Sy : SState} (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) A P g st)
    (hP : Ph S inputs dst i m0 g st.data) {σ : List (Nat × Sym)} (hσ : ∀ j < 37, σ.lookup j = none)
    (hσ99 : σ.lookup 99 = none) (hσm : ∀ j < 60, σ.lookup (100 + j) = none) (hBr : B.rs = loopRs)
    (hBal : B.aliases = [(.ptr 8 (-8), 9, 0)])
    (hBb : B.bounds = alignB ++ [alignFact 11 32, alignFact 11 16, (.var 30, 3)])
    (hok : edgeOk2 σ A B 15 Sy dirtyB = true) (hcv : (A.dirty ++ dirtyB).all (covered σ [] A B) = true)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + B.i))
    {X : (Nat → BitVec 64) → MachineData → Prop} (hX : XKeep S m0 X) (hx : X g st.data)
    {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hP' : Ph S inputs dst i m0 (gOf σ (A.envAt k g st.data)) st'.data →
      P' (gOf σ (A.envAt k g st.data)) st'.data) :
    ∃ G, At2 k m0 48 (Out S m0) (Hv inputs dst i m0) B (fun G d => P' G d ∧ X G d) G st' := by
  obtain ⟨-, -, h21, -, -, h30, hM', -⟩ := stage_ctx hpre hS hAc hAl hA14 hA hP
  have hkeep : ∀ j < 37, gOf σ (A.envAt k g st.data) j = g j := fun j hj => sv_keep (hσ j hj)
  have hPh := hP.keep (hM' hm (edgeOk2_within hok)) ((hm.df).trans hP.df) hkeep (sv_keep hσ99)
  obtain ⟨hfr, hal, hbd⟩ := loop_post hpre hBr hBal hBb hPh (by rw [hkeep 21 (by decide)]; exact h21)
    (by rw [hkeep 30 (by decide)]; exact h30)
  exact ⟨_, hA.next (H' := Hv inputs dst i m0) hm hpc hok hfr hal hbd
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) hcv h)) .inr)
    ⟨hP' hPh, hX _ _ _ _ hx (sv_keep (hσ 31 (by decide))) (sv_keep (hσ 33 (by decide)))
      (fun j hj => sv_keep (hσm j hj)) (stk_leaf hpre hS hAc hA hP.loc hm (edgeOk2_within hok))⟩⟩

/-- The rows' buffer and count an edge loads (ghosts 48 and 49, region 14 the input). -/
theorem rows_of (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hAc : A.rs.take 10 = baseRs)
    (hAl : A.S.labels.lookup ".LCPI400_1" = some 6) (hA14 : A.rs[14]? = some (29, 40)) {g : Nat → BitVec 64}
    {st : MachineState} (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) A P g st)
    (hP : Ph S inputs dst i m0 g st.data) {σ : List (Nat × Sym)}
    (h48 : σ.lookup 48 = some (.load 14 8 8)) (h49 : σ.lookup 49 = some (.load 14 16 8))
    {v : Array E} (hd : (vIn inputs (task inputs i).1).data = .rows v) :
    gOf σ (A.envAt k g st.data) 48 = dbuf m0 (task inputs i).1 ∧
      gOf σ (A.envAt k g st.data) 49 = BitVec.ofNat 64 v.size := by
  obtain ⟨-, -, -, -, -, -, -, -, -, l8, l16, -, -⟩ := stage_ctx hpre hS hAc hAl hA14 hA hP
  have hdl : dlenOf (vIn inputs (task inputs i).1) = v.size := by unfold dlenOf; rw [hd]
  refine ⟨?_, ?_⟩
  · show (sv σ 48).eval _ = _
    rw [sv, h48, Option.getD_some]
    exact l8
  · show (sv σ 49).eval _ = _
    rw [sv, h49, Option.getD_some, ← hdl]
    exact l16

/-- **To the rows' path** from a loop's cut `A` (`σ` sets `2 g`, the rows and their count): input
group `2 g` not covered, the input rows. -/
theorem to_rw2 (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hAc : A.rs.take 10 = baseRs)
    (hAl : A.S.labels.lookup ".LCPI400_1" = some 6) (hA14 : A.rs[14]? = some (29, 40)) {g : Nat → BitVec 64}
    {st st' : MachineState} {Sy : SState} (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) A P g st)
    (hP : Ph S inputs dst i m0 g st.data) {σ : List (Nat × Sym)} (hσ : ∀ j < 37, σ.lookup j = none)
    (hσ99 : σ.lookup 99 = none) (hσm : ∀ j < 60, σ.lookup (100 + j) = none)
    (h47 : (sv σ 47).eval (A.envAt k g st.data) = BitVec.ofNat 64 (2 * (g 31).toNat))
    (h37 : (sv σ 37).eval (A.envAt k g st.data) = ibuf m0 (task inputs i).1)
    (h46 : (sv σ 46).eval (A.envAt k g st.data) = BitVec.ofNat 64 (tOnes inputs i).length)
    (h48 : σ.lookup 48 = some (.load 14 8 8)) (h49 : σ.lookup 49 = some (.load 14 16 8))
    (hok : edgeOk2 σ A rw2 15 Sy dirtyB = true) (hcv : (A.dirty ++ dirtyB).all (covered σ [] A rw2) = true)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + rw2.i))
    {X : (Nat → BitVec 64) → MachineData → Prop} (hX : XKeep S m0 X) (hx : X g st.data)
    (hnc : Vertical.covered (tOnes inputs i) (16 * (2 * (g 31).toNat)) (16 * (2 * (g 31).toNat) + 16) = false)
    {v : Array E} (hd : (vIn inputs (task inputs i).1).data = .rows v) :
    AtCX k S inputs dst i m0 X rw2 Prw2 st' := by
  have h31' : gOf σ (A.envAt k g st.data) 31 = g 31 := sv_keep (hσ 31 (by decide))
  obtain ⟨r48, r49⟩ := rows_of hpre hS hAc hAl hA14 hA hP h48 h49 hd
  exact to_loop hpre hS hAc hAl hA14 hA hP hσ hσ99 hσm rfl rfl rfl hok hcv hm hpc hX hx fun hPh =>
    { toPh := hPh, rb := h37, rc := h46, g47 := h31' ▸ h47, nc := h31' ▸ hnc, rows := ⟨v, hd, r48, r49⟩ }

omit [Host] in
/-- The identity staged, `2 g` and the runs: the ghosts below 400 but 47, 37 and 46 kept. -/
theorem onesσ_none {s47 s37 s46 : Sym} {j : Nat} (hj : j < 400) (h47 : j ≠ 47) (h37 : j ≠ 37) (h46 : j ≠ 46) :
    (onesE s47 s37 s46).lookup j = none := by
  rw [onesE, List.lookup_cons, show (j == 47) = false from beq_false_of_ne h47, List.lookup_cons,
    show (j == 37) = false from beq_false_of_ne h37, List.lookup_cons, show (j == 46) = false from beq_false_of_ne h46,
    onesσ_eq]
  exact lookup_range'_lt 192 400 j hj

/-- **To `g2` with the identity staged** from a loop's cut `A` (`σ` sets `2 g` and the identity's
words): input group `2 g` the identity. -/
theorem to_g2_ones (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hAc : A.rs.take 10 = baseRs)
    (hAl : A.S.labels.lookup ".LCPI400_1" = some 6) (hA14 : A.rs[14]? = some (29, 40)) {g : Nat → BitVec 64}
    {st st' : MachineState} {Sy : SState} (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) A P g st)
    (hP : Ph S inputs dst i m0 g st.data) {s47 s37 s46 : Sym}
    (h47 : s47.eval (A.envAt k g st.data) = BitVec.ofNat 64 (2 * (g 31).toNat))
    (h37 : s37.eval (A.envAt k g st.data) = ibuf m0 (task inputs i).1)
    (h46 : s46.eval (A.envAt k g st.data) = BitVec.ofNat 64 (tOnes inputs i).length)
    (hok : edgeOk2 (onesE s47 s37 s46) A g2 15 Sy dirtyB = true)
    (hcv : (A.dirty ++ dirtyB).all (covered (onesE s47 s37 s46) [] A g2) = true)
    (hm : Match (A.envAt k g st.data) Sy st'.data) (hpc : st'.pc = Host.addrOf (k + g2.i))
    {X : (Nat → BitVec 64) → MachineData → Prop} (hX : XKeep S m0 X) (hx : X g st.data)
    (hget : (vIn inputs (task inputs i).1).get (2 * (g 31).toNat) = Vertical.onesGroup) :
    AtCX k S inputs dst i m0 X g2 Pg2 st' := by
  have hσ : ∀ j < 37, (onesE s47 s37 s46).lookup j = none := fun j hj =>
    onesσ_none (by omega) (by omega) (by omega) (by omega)
  have h31' : gOf (onesE s47 s37 s46) (A.envAt k g st.data) 31 = g 31 := sv_keep (hσ 31 (by decide))
  exact to_loop hpre hS hAc hAl hA14 hA hP hσ (onesσ_none (by omega) (by omega) (by omega) (by omega))
    (fun j hj => onesσ_none (by omega) (by omega) (by omega) (by omega)) rfl rfl rfl hok hcv hm hpc hX hx fun hPh =>
    { toPh := hPh, rb := h37, rc := h46, g47 := h31' ▸ h47,
      st := h31' ▸ hget ▸ stG_ones (fun q hq => onesE_res hq) hP.one }

/-- `n9`'s leaf to the probe `p2`: more than one run. -/
theorem n9_probe (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {g : Nat → BitVec 64}
    {st st' : MachineState} {X : (Nat → BitVec 64) → MachineData → Prop} (hX : XKeep S m0 X)
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) n9 (fun g d => Pn9 S inputs dst i m0 g d ∧ X g d) g st)
    (hm : Match (n9.envAt k g st.data) wN9.S3 st'.data) (hpc : st'.pc = Host.addrOf (k + p2.i))
    (hl2 : 1 < (tOnes inputs i).length) :
    AtCX k S inputs dst i m0 X p2 Pp2 st' := by
  have hP := hA.p.1
  obtain ⟨-, h31, h21, h17, h5, h30, hM', hk, -, -, -, l24, l32⟩ := stage_ctx hpre hS rfl rfl rfl hA hA.p.1.toPh
  obtain ⟨hrs, hw, -, hlen⟩ := tOnes_facts hpre (inputs := inputs) (by omega)
  change _ = BitVec.ofNat 64 (tOnes inputs i).length at l32
  let env := n9.envAt k g st.data
  let G := gOf σN9P env
  let n := (tOnes inputs i).length
  have hh : hlf2S.eval env = BitVec.ofNat 64 (n / 2) := by
    show BinOp.apply .shr .W64 (env.load 14 32 8) (BitVec.ofNat 64 1) = _
    rw [ProverAsm.Bus.X64.ProductsInto.bshr _ (by decide), l32, shr1 (by omega)]
  have h16 : BinOp.apply .shl .W64 (hlf2S.eval env) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * (n / 2)) := by
    rw [ProverAsm.Bus.X64.ProductsInto.bshl _ (by decide), hh, shl4 (by omega)]
  have e41 : (G 41).toNat = n := by
    show (env.load 14 32 8).toNat = _
    rw [l32]; exact toNat_of (by omega)
  have G44 : G 44 = off (ibuf m0 (task inputs i).1) (16 * (n / 2)) := by
    show BinOp.apply .add .W64 (env.load 14 24 8) (BinOp.apply .shl .W64 (hlf2S.eval env) (BitVec.ofNat 64 4)) = _
    rw [ProverAsm.Bus.X64.ProductsInto.badd, l24, h16]
  have hobj := (rng_obj hrs hw (j := n / 2) (by omega)).1
  rw [← G44] at hobj
  refine ⟨_, hA.next (B := p2) (H' := Hv inputs dst i m0) (P' := fun G d => Pp2 S inputs dst i m0 G d ∧ X G d)
    hm hpc (σ := σN9P) (p := 15) (lim := dirtyB) (by decide +kernel)
    (fresh_one hpre hS rfl rfl (by decide +kernel) rfl (by decide) (by decide +kernel) (hk hm) hP.loc hP.ret
      h17 h5 rfl (by decide) hobj)
    (alias_one rfl rfl hP.ret rfl rfl)
    (bounds_loop hpre (c := p2) (k := k) (G := G) (d := st'.data) rfl rfl hP.loc h21
      (by rw [Env.base_eq (show (p2.envAt k G st'.data).regions[11]? = some (g 26, 192) from rfl)];
          exact hP.chal) h30)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
    ⟨{toPh := hP.toPh.keep (hM' hm (by decide +kernel)) ((hm.df).trans hP.df)
        (fun j hj => gOf_keep n9 σN9P (by interval_cases j <;> rfl)) rfl,
      toProbe := ⟨l24, ?_, by rw [e41]; exact bs_init _ (by omega), by rw [e41]; exact hl2,
        by rw [e41]; exact hh, by rw [e41]; exact (Nat.zero_add _).symm ▸ hh,
        by rw [e41]; exact (Nat.zero_add _).symm ▸ h16, by rw [e41]; exact (Nat.zero_add _).symm ▸ G44⟩,
      rc := l32,
      g47 := by
        show BinOp.apply .add .W64 (g 31) (g 31) = BitVec.ofNat 64 (2 * (g 31).toNat)
        exact dbl_eval _ }, x_next hpre hS rfl hA hP.loc hm (by decide +kernel) (by decide) hX hA.p.2⟩⟩
  show BinOp.apply .shl .W64 (g 31) (BitVec.ofNat 64 5) = _
  rw [ProverAsm.Bus.X64.ProductsInto.bshl _ (by decide), shl5v _ (by omega), gOf_keep n9 σN9P rfl]

/-- `n9`'s leaf to the last probe `f2`: one run. -/
theorem n9_last (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {g : Nat → BitVec 64}
    {st st' : MachineState} {X : (Nat → BitVec 64) → MachineData → Prop} (hX : XKeep S m0 X)
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) n9 (fun g d => Pn9 S inputs dst i m0 g d ∧ X g d) g st)
    (hm : Match (n9.envAt k g st.data) wN9.S4 st'.data) (hpc : st'.pc = Host.addrOf (k + f2.i))
    (hl1 : (tOnes inputs i).length = 1) :
    AtCX k S inputs dst i m0 X f2 Pf2 st' := by
  have hP := hA.p.1
  obtain ⟨-, h31, h21, h17, h5, h30, hM', hk, -, -, -, l24, l32⟩ := stage_ctx hpre hS rfl rfl rfl hA hA.p.1.toPh
  obtain ⟨hrs, hw, -, -⟩ := tOnes_facts hpre (inputs := inputs) (by omega)
  let env := n9.envAt k g st.data
  let G := gOf σN9F env
  have G44 : G 44 = off (ibuf m0 (task inputs i).1) (16 * 0) := by
    show BinOp.apply .add .W64 (env.load 14 24 8) (BitVec.ofNat 64 0) = _
    rw [ProverAsm.Bus.X64.ProductsInto.badd, l24]
  have hobj := (rng_obj hrs hw (j := 0) (by omega)).1
  rw [← G44] at hobj
  have hinv := bs_init (l := tOnes inputs i) (16 * (2 * (g 31).toNat)) (by omega)
  rw [hl1] at hinv
  refine ⟨_, hA.next (B := f2) (H' := Hv inputs dst i m0) (P' := fun G d => Pf2 S inputs dst i m0 G d ∧ X G d)
    hm hpc (σ := σN9F) (p := 15) (lim := dirtyB) (by decide +kernel)
    (fresh_one hpre hS rfl rfl (by decide +kernel) rfl (by decide) (by decide +kernel) (hk hm) hP.loc hP.ret
      h17 h5 rfl (by decide) hobj)
    (alias_one rfl rfl hP.ret rfl rfl)
    (bounds_loop hpre (c := f2) (k := k) (G := G) (d := st'.data) rfl rfl hP.loc h21
      (by rw [Env.base_eq (show (f2.envAt k G st'.data).regions[11]? = some (g 26, 192) from rfl)];
          exact hP.chal) h30)
    (fun a h => h.elim (fun h => .inl (covered_all (ex := []) (fun _ _ => rfl) (by decide +kernel) h)) .inr)
    ⟨{toPh := hP.toPh.keep (hM' hm (by decide +kernel)) ((hm.df).trans hP.df)
        (fun j hj => gOf_keep n9 σN9F (by interval_cases j <;> rfl)) rfl,
      toLast := ⟨l24, ?_, hinv, rfl, G44⟩,
      rc := l32,
      g47 := by
        show BinOp.apply .add .W64 (g 31) (g 31) = BitVec.ofNat 64 (2 * (g 31).toNat)
        exact dbl_eval _ }, x_next hpre hS rfl hA hP.loc hm (by decide +kernel) (by decide) hX hA.p.2⟩⟩
  show BinOp.apply .shl .W64 (g 31) (BitVec.ofNat 64 5) = _
  rw [ProverAsm.Bus.X64.ProductsInto.bshl _ (by decide), shl5v _ (by omega), gOf_keep n9 σN9F rfl]


/-! ## The copy -/

omit [Host] in
theorem find_resS {o b j : Nat} : ∀ (n s : Nat), s ≤ j → j < s + n →
    ((List.range' s n).map fun y => ((8 : Nat), o + 8 * (y - b), y)).find? (fun q => q.2.2 == j) =
      some (8, o + 8 * (j - b), j)
  | 0, _, h1, h2 => by omega
  | n + 1, s, h1, h2 => by
    rw [List.range'_succ, List.map_cons, List.find?_cons]
    by_cases e : s = j
    · subst e; simp
    · rw [show (s == j) = false from beq_false_of_ne e]
      exact find_resS n (s + 1) (by omega) (by omega)

omit [Host] in
theorem find_resS_lt {o b j : Nat} : ∀ (n s : Nat), j < s →
    ((List.range' s n).map fun y => ((8 : Nat), o + 8 * (y - b), y)).find? (fun q => q.2.2 == j) = none
  | 0, _, _ => rfl
  | n + 1, s, h => by
    rw [List.range'_succ, List.map_cons, List.find?_cons, show (s == j) = false from beq_false_of_ne (by omega)]
    exact find_resS_lt n (s + 1) (by omega)

/-- The ghosts after the copy below its results: as the edge gives them. -/
theorem gC_low {σ : List (Nat × Sym)} {o b : Nat} {env : Env} {d : MachineData} {j : Nat} (hj : j < b) :
    gC σ [] (resS o b) env d j = (sv σ j).eval env := by
  unfold gC
  rw [show ([] : List (Reg64 × Nat)).find? (fun q => q.2 == j) = none from rfl]
  dsimp only
  rw [resS, find_resS_lt 192 b hj]

/-- The copy's results: the words at the local area. -/
theorem gC_res {σ : List (Nat × Sym)} {o b : Nat} {env : Env} {d : MachineData} {q : Nat} (hq : q < 192) :
    gC σ [] (resS o b) env d (b + q) = word d.dmem (env.base 8 + BitVec.ofNat 64 (o + 8 * q)) := by
  unfold gC
  rw [show ([] : List (Reg64 × Nat)).find? (fun x => x.2 == b + q) = none from rfl]
  dsimp only
  rw [resS, find_resS 192 b (by omega) (by omega), Nat.add_sub_cancel_left]

omit [Host] in
theorem shlN (n k : Nat) : BitVec.ofNat 64 n <<< k = BitVec.ofNat 64 (n * 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]

omit [Host] in
/-- Group `y`'s address, as the code computes it. -/
theorem grp_addr (p y : BitVec 64) :
    BinOp.apply .add .W64 (BinOp.apply .shl .W64 (BinOp.apply .add .W64 y
      (BinOp.apply .mul .W64 y (BitVec.ofNat 64 2))) (BitVec.ofNat 64 9)) p = off p (1536 * y.toNat) := by
  rw [ProverAsm.Bus.X64.ProductsInto.badd, bmul, ProverAsm.Bus.X64.ProductsInto.bshl _ (by decide),
    ProverAsm.Bus.X64.ProductsInto.badd, ofNat_toNat64 y, toNat_of y.isLt, ← BitVec.ofNat_mul, ← BitVec.ofNat_add,
    shlN, BitVec.add_comm, off]
  congr 2
  ring

/-- Group `2 g`'s address from `2 g` (`y`). -/
def grpS (y : Sym) : Sym :=
  .bin .add .W64 (.bin .shl .W64 (.bin .add .W64 y (.bin .mul .W64 y (.lit 2))) (.lit 9)) (.load 14 8 8)

/-- **The input's group `Y` copied** to the local area's `o` from a loop's cut `A` (`σ` keeps the
ghosts below 37 and `1`; the copy's words the ghosts from `b`): at the loop's cut `B` with `P'`,
given `Ph`, the ghosts below `b` as `σ` gives them and the staged group. -/
theorem copy_grp (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {Sm : Nat}
    (hcpy : MemcpyW C rt Sm) (hSm : Sm + 8888 ≤ S) {A B : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hAc : A.rs.take 10 = baseRs) (hAb : A.born = [8, 9])
    (hAl : A.S.labels.lookup ".LCPI400_1" = some 6) (hA14 : A.rs[14]? = some (29, 40)) {g : Nat → BitVec 64}
    {st st' : MachineState} {Sy : SState} (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) A P g st)
    (hP : Ph S inputs dst i m0 g st.data) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st' (.call "memcpy" B.i)) {o b : Nat} (ho : o + 1536 ≤ 8768)
    (hb : 160 ≤ b) (hrdi : Sy.reg .rdi = some (.ptr 8 o)) (hrdx : Sy.reg .rdx = some (.lit 1536))
    (hrsp : Sy.reg .rsp = some (.ptr 8 (-8))) {y : Sym} (hrsi : Sy.reg .rsi = some (grpS y)) {Y : Nat}
    (hy : y.eval (A.envAt k g st.data) = BitVec.ofNat 64 Y)
    {σ : List (Nat × Sym)} (hσ : ∀ j < 37, σ.lookup j = none) (hσ99 : σ.lookup 99 = none)
    (hσm : ∀ j < 60, σ.lookup (100 + j) = none)
    (hBr : B.rs = loopRs) (hBal : B.aliases = [(.ptr 8 (-8), 9, 0)])
    (hBb : B.bounds = alignB ++ [alignFact 11 32, alignFact 11 16, (.var 30, 3)])
    (hok : callOk2 σ [] (resS o b) A B 15 Sy dirtyC [(8, o, o + 1536)] [] = true)
    (hcv : (A.dirty ++ dirtyB ++ [(8, o, o + 1536)]).all (covered σ (exOf [] (resS o b)) A B) = true)
    {gs : Array (Option Vertical.Group)} (hd : (vIn inputs (task inputs i).1).data = .groups gs)
    (hnc : Vertical.covered (tOnes inputs i) (16 * Y) (16 * Y + 16) = false) (hg : Y < gs.size)
    {X : (Nat → BitVec 64) → MachineData → Prop} (hX : XKeep S m0 X) (hx : X g st.data)
    {P' : (Nat → BitVec 64) → MachineData → Prop}
    (hP' : ∀ G d, Ph S inputs dst i m0 G d → (∀ j < b, G j = (sv σ j).eval (A.envAt k g st.data)) →
      groupOf (stG G b) = (vIn inputs (task inputs i).1).get Y → P' G d) :
    Eventually C.tr (fun st2 => ∃ G, At2 k m0 48 (Out S m0) (Hv inputs dst i m0) B
      (fun G d => P' G d ∧ X G d) G st2) st' := by
  obtain ⟨ht3, h31, h21, h17, h5, h30, -, hk, -, l8, -, -, -⟩ := stage_ctx hpre hS hAc hAl hA14 hA hP
  let env := A.envAt k g st.data
  obtain ⟨⟨-, hdat, -⟩, -, hok'⟩ := input_at hpre ht3
  rw [hd] at hdat
  obtain ⟨-, p, hp8, -, hnw, hwin, hgrp⟩ := hdat
  have hdb : dbuf m0 (task inputs i).1 = p := by rw [dbuf, word_of_usizeAt hp8, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨G', hG'⟩ : ∃ G', gs[Y] = some G' := by
    cases e : gs[Y] with
    | some G' => exact ⟨G', rfl⟩
    | none =>
      have := hok'.2 gs hd Y hg e
      rw [hnc] at this
      exact absurd this (by decide)
  have hgA := hgrp Y hg
  rw [hG'] at hgA
  unfold NoWrap at hnw
  have e1536 : (off p (1536 * Y)).toNat = p.toNat + 1536 * Y := toNat_add_ofNat _ _ (by omega)
  have hsrcw : Within inp (off p (1536 * Y)) 1536 := within_sub hwin (by omega)
  have hsrcn : NoWrap (off p (1536 * Y)) 1536 := by unfold NoWrap; rw [e1536]; omega
  have hsf := stack_facts hpre
  obtain ⟨hr1, hr2, hr3⟩ := loc_range hpre hS hP.loc
  obtain ⟨-, -, h8, h9⟩ := regions_base (k := k) hAc g st.data
  have eo : (g 23 + BitVec.ofNat 64 o).toNat = (g 23).toNat + o := toNat_add_ofNat _ _ (by omega)
  have hw : writesWithin Sy dirtyC = true := by
    have h := hok
    simp only [callOk2, Bool.and_eq_true] at h
    exact h.1.1.1.1.2
  have hM1 := mem_dirtyC hpre hS hAc hA hP.toBase hm nil_W hw
  refine Eventually.monoR (copy_call hpre hS hcpy hSm (A := A) (B := B) (P' := fun G d => P' G d ∧ X G d)
    hAc hAb hA hP.toBase hm hpc (o := o) (n := 1536) (N := 1536) ho le_rfl
    (by rw [show reg st'.data .rdi = _ from hm.regs .rdi _ hrdi]
        show env.base 8 + BitVec.ofInt 64 (o : Int) = _
        rw [Env.base_eq h8, BitVec.ofInt_natCast])
    (by rw [show reg st'.data .rdx = _ from hm.regs .rdx _ hrdx]; rfl)
    (by rw [show rspOf st'.data = _ from hm.regs .rsp _ hrsp,
          alias_ret (k := k) (c := A) hAc hP.ret st.data, Env.base_eq h9, hP.ret,
          show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero])
    (src := off p (1536 * Y))
    (by
      rw [show reg st'.data .rsi = _ from hm.regs .rsi _ hrsi, ← hdb, ← l8]
      show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (BinOp.apply .add .W64 (y.eval env)
        (BinOp.apply .mul .W64 (y.eval env) (BitVec.ofNat 64 2))) (BitVec.ofNat 64 9)) (env.load 14 8 8) = _
      rw [grp_addr, hy, toNat_of (by omega)])
    (fun j hj => hk hm _ (GroupAt.mapped hgA j hj)) hsrcn
    (apart_on_stack hpre (within_off hpre (by omega) hsrcw hsrcn (by decide)).1 (by rw [eo]; omega)
      (by rw [eo]; omega))
    (σ := σ) (res := []) (resM := resS o b) (p := 15) nil_W hok hcv
    fun st2 hM2 hdf2 hcp hout => ?_) fun st2 h => ⟨_, h⟩
  let G := gC σ [] (resS o b) env st2.data
  have hlow : ∀ j < b, G j = (sv σ j).eval env := fun j hj => gC_low hj
  have hkeep : ∀ j < 37, G j = g j := fun j hj => (hlow j (by omega)).trans (sv_keep (hσ j hj))
  have hPh := hP.keep hM2 hdf2 hkeep ((hlow 99 (by omega)).trans (sv_keep hσ99))
  obtain ⟨hfr, hal, hbd⟩ := loop_post hpre hBr hBal hBb hPh (by rw [hkeep 21 (by decide)]; exact h21)
    (by rw [hkeep 30 (by decide)]; exact h30)
  refine ⟨hfr, hal, hbd, hP' G st2.data hPh hlow ?_, hX _ _ _ _ hx (hkeep 31 (by decide)) (hkeep 33 (by decide))
    (fun j hj => (hlow (100 + j) (by omega)).trans (sv_keep (hσm j hj)))
    (stk_call hpre hS hAc hA hP.toBase hm hw (o := o) (n := 1536) ho hout)⟩
  have hget : (vIn inputs (task inputs i).1).get Y = G' := by
    unfold Vertical.Input.get
    rw [show Vertical.covered (vIn inputs (task inputs i).1).ones _ _ = false from hnc, hd]
    simp only [Bool.false_eq_true, ↓reduceIte, Vertical.written, Array.getElem?_eq_getElem hg, hG']
  rw [hget]
  exact stG_copy hgA (GroupAt.mapped hgA) (o := o)
    (fun j hj => (hcp j hj).trans (byte_now hpre (by omega) hM1 (hsrcw j hj)))
    (fun q hq => by
      show gC _ _ _ _ _ _ = _
      rw [gC_res hq, Env.base_eq h8])

/-- **`Pg2`** from `Ph`, the ghosts below 400 as an edge's `σ` gives them, and the staged group. -/
theorem pg2_mk {σ : List (Nat × Sym)} {env : Env} {g G : Nat → BitVec 64} {d : MachineData}
    (hPh : Ph S inputs dst i m0 G d) (hG : ∀ j < 400, G j = (sv σ j).eval env)
    (h31 : (sv σ 31).eval env = g 31) (h47 : (sv σ 47).eval env = BitVec.ofNat 64 (2 * (g 31).toNat))
    (h37 : (sv σ 37).eval env = ibuf m0 (task inputs i).1)
    (h46 : (sv σ 46).eval env = BitVec.ofNat 64 (tOnes inputs i).length)
    (hst : groupOf (stG G 400) = (vIn inputs (task inputs i).1).get (2 * (g 31).toNat)) :
    Pg2 S inputs dst i m0 G d := by
  have e31 : G 31 = g 31 := (hG 31 (by decide)).trans h31
  exact
    { toPh := hPh, rb := (hG 37 (by decide)).trans h37, rc := (hG 46 (by decide)).trans h46,
      g47 := e31 ▸ (hG 47 (by decide)).trans h47, st := e31 ▸ hst }

/-- **The input's group copied** to 5632 from a loop's cut `A` (`σ` sets `2 g`): at `g2`. -/
theorem copy_g2 (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {Sm : Nat}
    (hcpy : MemcpyW C rt Sm) (hSm : Sm + 8888 ≤ S) {A : Cut2}
    {P : (Nat → BitVec 64) → MachineData → Prop} (hAc : A.rs.take 10 = baseRs) (hAb : A.born = [8, 9])
    (hAl : A.S.labels.lookup ".LCPI400_1" = some 6) (hA14 : A.rs[14]? = some (29, 40)) {g : Nat → BitVec 64}
    {st st' : MachineState} {Sy : SState} (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) A P g st)
    (hP : Ph S inputs dst i m0 g st.data) (hm : Match (A.envAt k g st.data) Sy st'.data)
    (hpc : Stop.Ok (A.envAt k g st.data) k st' (.call "memcpy" g2.i))
    (hrdi : Sy.reg .rdi = some (.ptr 8 5632)) (hrdx : Sy.reg .rdx = some (.lit 1536))
    (hrsp : Sy.reg .rsp = some (.ptr 8 (-8))) {y : Sym} (hrsi : Sy.reg .rsi = some (grpS y))
    (hy : y.eval (A.envAt k g st.data) = BitVec.ofNat 64 (2 * (g 31).toNat))
    {σ : List (Nat × Sym)} (hσ : ∀ j < 400, j ≠ 47 → j ≠ 37 → j ≠ 46 → σ.lookup j = none)
    (h47 : (sv σ 47).eval (A.envAt k g st.data) = BitVec.ofNat 64 (2 * (g 31).toNat))
    (h37 : (sv σ 37).eval (A.envAt k g st.data) = ibuf m0 (task inputs i).1)
    (h46 : (sv σ 46).eval (A.envAt k g st.data) = BitVec.ofNat 64 (tOnes inputs i).length)
    (hok : callOk2 σ [] (resS 5632 400) A g2 15 Sy dirtyC [(8, 5632, 5632 + 1536)] [] = true)
    (hcv : (A.dirty ++ dirtyB ++ [(8, 5632, 5632 + 1536)]).all (covered σ (exOf [] (resS 5632 400)) A g2) = true)
    {gs : Array (Option Vertical.Group)} (hd : (vIn inputs (task inputs i).1).data = .groups gs)
    (hnc : Vertical.covered (tOnes inputs i) (16 * (2 * (g 31).toNat)) (16 * (2 * (g 31).toNat) + 16) = false)
    (hg : 2 * (g 31).toNat < gs.size) {X : (Nat → BitVec 64) → MachineData → Prop} (hX : XKeep S m0 X) (hx : X g st.data) :
    Eventually C.tr (fun st2 => AtCX k S inputs dst i m0 X g2 Pg2 st2) st' := by
  have hσ' : ∀ j < 37, σ.lookup j = none := fun j hj => hσ j (by omega) (by omega) (by omega) (by omega)
  exact copy_grp hpre hS hcpy hSm hAc hAb hAl hA14 hA hP hm hpc (o := 5632) (b := 400) (by decide) (by decide) hrdi hrdx hrsp hrsi hy hσ'
    (hσ 99 (by omega) (by omega) (by omega) (by omega)) (fun j hj => hσ (100 + j) (by omega) (by omega) (by omega)
      (by omega)) rfl rfl rfl hok hcv hd hnc hg hX hx
    fun G d hPh hG hst => pg2_mk hPh hG (sv_keep (hσ' 31 (by decide))) h47 h37 h46 hst

/-! ## The edge -/

omit [Host] in
/-- The rows' tag. -/
theorem tag_rows (x : Vertical.Input)
    (c : (!CmpOp.apply .eq .W32 (BitVec.ofNat 64 (tagOf x)) (BitVec.ofNat 64 1)) = true) :
    ∃ v, x.data = .rows v := by
  unfold tagOf at c
  split at c
  · exact ⟨_, by assumption⟩
  · exact absurd c (by decide)

omit [Host] in
/-- The groups' tag. -/
theorem tag_groups (x : Vertical.Input)
    (c : (!CmpOp.apply .eq .W32 (BitVec.ofNat 64 (tagOf x)) (BitVec.ofNat 64 1)) = false) :
    ∃ gs, x.data = .groups gs := by
  unfold tagOf at c
  split at c
  · exact absurd c (by decide)
  · exact ⟨_, by assumption⟩

omit [Host] in
/-- The runs' count, zero or not. -/
theorem zero_cond {n : Nat} (hn : n < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 n)) (BitVec.ofNat 64 0) =
      decide (n = 0) := by
  rw [ProverAsm.Bus.X64.ProductsInto.band, BitVec.and_self, ProverAsm.Bus.X64.ProductsInto.beq64,
    Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun e => ofNat_inj hn (by decide) e, fun e => by rw [e]⟩

omit [Host] in
/-- The runs' count, one or not. -/
theorem one_cond {n : Nat} (hn : n < 2 ^ 64) :
    CmpOp.apply .eq .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 1) = decide (n = 1) := by
  rw [ProverAsm.Bus.X64.ProductsInto.beq64, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_eq]
  exact ⟨fun e => ofNat_inj hn (by decide) e, fun e => by rw [e]⟩

/-- `n9`'s leaf to the rows' path. -/
theorem n9_rows (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {g : Nat → BitVec 64}
    {st st' : MachineState} {X : (Nat → BitVec 64) → MachineData → Prop} (hX : XKeep S m0 X)
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) n9 (fun g d => Pn9 S inputs dst i m0 g d ∧ X g d) g st)
    (hm : Match (n9.envAt k g st.data) wN9.S0 st'.data) (hpc : st'.pc = Host.addrOf (k + rw2.i))
    {v : Array E} (hd : (vIn inputs (task inputs i).1).data = .rows v)
    (hl : (vIn inputs (task inputs i).1).ones = []) :
    AtCX k S inputs dst i m0 X rw2 Prw2 st' :=
  to_rw2 hpre hS rfl rfl rfl hA hA.p.1.toPh (σ := σN9R) (by decide) rfl (keepsM_none (by decide)) (dbl_eval _)
    (stage_ctx hpre hS rfl rfl rfl hA hA.p.1.toPh).2.2.2.2.2.2.2.2.2.2.2.1
    (stage_ctx hpre hS rfl rfl rfl hA hA.p.1.toPh).2.2.2.2.2.2.2.2.2.2.2.2 rfl rfl
    (by decide +kernel) (by decide +kernel) hm hpc hX hA.p.2 (by rw [tOnes, hl]; rfl) hd

/-- `n9`'s leaf past the input's groups: the identity staged. -/
theorem n9_past (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {g : Nat → BitVec 64}
    {st st' : MachineState} {X : (Nat → BitVec 64) → MachineData → Prop} (hX : XKeep S m0 X)
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) n9 (fun g d => Pn9 S inputs dst i m0 g d ∧ X g d) g st)
    (hm : Match (n9.envAt k g st.data) wN9.S1 st'.data) (hpc : st'.pc = Host.addrOf (k + g2.i))
    {gs : Array (Option Vertical.Group)} (hd : (vIn inputs (task inputs i).1).data = .groups gs)
    (hl : (vIn inputs (task inputs i).1).ones = []) (hg : gs.size ≤ 2 * (g 31).toNat) :
    AtCX k S inputs dst i m0 X g2 Pg2 st' :=
  to_g2_ones hpre hS rfl rfl rfl hA hA.p.1.toPh (s47 := g2S) (s37 := .load 14 24 8) (s46 := .load 14 32 8)
    (dbl_eval _) (stage_ctx hpre hS rfl rfl rfl hA hA.p.1.toPh).2.2.2.2.2.2.2.2.2.2.2.1
    (stage_ctx hpre hS rfl rfl rfl hA hA.p.1.toPh).2.2.2.2.2.2.2.2.2.2.2.2 (by decide +kernel) (by decide +kernel)
    hm hpc hX hA.p.2 (get_past hd (by rw [hl]; rfl) hg)

omit [Host] in
theorem n9C_ok : callOk2 σN9C [] (resS 5632 400) n9 g2 15 wN9.S2 dirtyC [(8, 5632, 5632 + 1536)] [] = true := by
  heavy_decide

omit [Host] in
theorem n9C_cv : (n9.dirty ++ dirtyB ++ [(8, 5632, 5632 + 1536)]).all
    (covered σN9C (exOf [] (resS 5632 400)) n9 g2) = true := by
  heavy_decide

/-- `n9`'s leaf to `memcpy`: the input's group `2 g`, copied to 5632, at `g2`. -/
theorem n9_copy (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S) {Sm : Nat}
    (hcpy : MemcpyW C rt Sm) (hSm : Sm + 8888 ≤ S) {g : Nat → BitVec 64}
    {st st' : MachineState} {X : (Nat → BitVec 64) → MachineData → Prop} (hX : XKeep S m0 X)
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) n9 (fun g d => Pn9 S inputs dst i m0 g d ∧ X g d) g st)
    (hm : Match (n9.envAt k g st.data) wN9.S2 st'.data)
    (hpc : Stop.Ok (n9.envAt k g st.data) k st' (.call "memcpy" g2.i))
    {gs : Array (Option Vertical.Group)} (hd : (vIn inputs (task inputs i).1).data = .groups gs)
    (hl : (vIn inputs (task inputs i).1).ones = []) (hg : 2 * (g 31).toNat < gs.size) :
    Eventually C.tr (fun st2 => AtCX k S inputs dst i m0 X g2 Pg2 st2) st' :=
  copy_g2 hpre hS hcpy hSm rfl rfl rfl rfl hA hA.p.1.toPh hm hpc rfl rfl rfl (y := g2S) rfl (dbl_eval _) (σ := σN9C)
    (fun j _ a b c => by
      rw [σN9C, List.lookup_cons, show (j == 47) = false from beq_false_of_ne a, List.lookup_cons,
        show (j == 37) = false from beq_false_of_ne b, List.lookup_cons, show (j == 46) = false from beq_false_of_ne c]
      rfl)
    (dbl_eval _) (stage_ctx hpre hS rfl rfl rfl hA hA.p.1.toPh).2.2.2.2.2.2.2.2.2.2.2.1
    (stage_ctx hpre hS rfl rfl rfl hA hA.p.1.toPh).2.2.2.2.2.2.2.2.2.2.2.2 n9C_ok n9C_cv hd (by rw [tOnes, hl]; rfl) hg hX hA.p.2

/-- **The group not covered** (`n9`): the identity staged, then the first input group: rows (to
`rw2`), groups past the end (the identity, to `g2`) or copied (to `g2`), or the search over the
input's runs (to `p2` or `f2`). -/
theorem n9_step (hp : Placed code k) (hpre : VFoldPre rt S inputs r eq dst i inp m0) (hS : 8888 ≤ S)
    {Sm : Nat} (hcpy : MemcpyW C rt Sm) (hSm : Sm + 8888 ≤ S) {X : (Nat → BitVec 64) → MachineData → Prop} (hX : XKeep S m0 X) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 48 (Out S m0) (Hv inputs dst i m0) n9 (fun g d => Pn9 S inputs dst i m0 g d ∧ X g d) g st) :
    Eventually C.tr (fun st => AtCX k S inputs dst i m0 X rw2 Prw2 st ∨
      AtCX k S inputs dst i m0 X g2 Pg2 st ∨ AtCX k S inputs dst i m0 X p2 Pp2 st ∨
      AtCX k S inputs dst i m0 X f2 Pf2 st) st := by
  obtain ⟨ht3, h31, -, -, -, -, -, -, l0, -, l16, -, l32⟩ := stage_ctx hpre hS rfl rfl rfl hA hA.p.1.toPh
  obtain ⟨-, -, -, hlen⟩ := tOnes_facts hpre (inputs := inputs) (by omega)
  obtain ⟨⟨-, hdat, -⟩, -, -⟩ := input_at hpre ht3
  let env := n9.envAt k g st.data
  have hl64 : (tOnes inputs i).length < 2 ^ 64 := by omega
  have hsz : ∀ {gs : Array (Option Vertical.Group)}, (vIn inputs (task inputs i).1).data = .groups gs →
      dlenOf (vIn inputs (task inputs i).1) = gs.size ∧ gs.size < 2 ^ 64 := fun hd => by
    rw [hd] at hdat
    obtain ⟨-, p, -, -, hnw, -⟩ := hdat
    unfold NoWrap at hnw
    refine ⟨by unfold dlenOf; rw [hd], by omega⟩
  have hult : ∀ {n : Nat}, n < 2 ^ 64 →
      CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (g 31) (g 31)) (BitVec.ofNat 64 n) =
        decide (2 * (g 31).toNat < n) := fun hn => by
    rw [dbl_eval, ProverAsm.Bus.X64.ProductsInto.bult, toNat_of (by omega), toNat_of hn]
  refine At2.walkWr hp hA (wr_at hpre.1.2.1 hS hA.fixed hA.p.1.toBase) (cuts := cuts) (jt := jumpTargets) wN9 ⟨trivial, trivial, rfl, trivial, trivial, trivial⟩
    ⟨fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_,
      fun st' ⟨hm, hc, hpc⟩ => ?_, fun st' ⟨hm, hc, hpc⟩ => ?_, trivial⟩
  · -- rows
    have c1 := hc.1
    have c2 := hc.2.1
    change (!CmpOp.apply .eq .W32 (env.load 14 0 4) (BitVec.ofNat 64 1)) = true at c1
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.load 14 32 8) (env.load 14 32 8))
      (BitVec.ofNat 64 0) = true at c2
    rw [l0] at c1
    rw [l32, zero_cond hl64, decide_eq_true_eq] at c2
    obtain ⟨v, hv⟩ := tag_rows _ c1
    exact .done _ (.inl (n9_rows hpre hS hX hA hm hpc hv (List.eq_nil_of_length_eq_zero c2)))
  · -- groups, past the end
    have c1 := hc.1
    have c2 := hc.2.1
    have c3 := hc.2.2.1
    change (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (g 31) (g 31)) (env.load 14 16 8)) = true at c1
    change (!CmpOp.apply .eq .W32 (env.load 14 0 4) (BitVec.ofNat 64 1)) = false at c2
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.load 14 32 8) (env.load 14 32 8))
      (BitVec.ofNat 64 0) = true at c3
    rw [l0] at c2
    obtain ⟨gs, hd⟩ := tag_groups _ c2
    obtain ⟨e, hs64⟩ := hsz hd
    rw [l16, e, hult hs64, Bool.not_eq_true', decide_eq_false_iff_not] at c1
    rw [l32, zero_cond hl64, decide_eq_true_eq] at c3
    exact .done _ (.inr (.inl (n9_past hpre hS hX hA hm hpc hd (List.eq_nil_of_length_eq_zero c3) (by omega))))
  · -- groups: the copy
    have c1 := hc.1
    have c2 := hc.2.1
    have c3 := hc.2.2.1
    change (!CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (g 31) (g 31)) (env.load 14 16 8)) = false at c1
    change (!CmpOp.apply .eq .W32 (env.load 14 0 4) (BitVec.ofNat 64 1)) = false at c2
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.load 14 32 8) (env.load 14 32 8))
      (BitVec.ofNat 64 0) = true at c3
    rw [l0] at c2
    obtain ⟨gs, hd⟩ := tag_groups _ c2
    obtain ⟨e, hs64⟩ := hsz hd
    rw [l16, e, hult hs64, Bool.not_eq_false', decide_eq_true_eq] at c1
    rw [l32, zero_cond hl64, decide_eq_true_eq] at c3
    exact Eventually.monoR (n9_copy hpre hS hcpy hSm hX hA hm hpc hd (List.eq_nil_of_length_eq_zero c3) c1)
      fun _ h => .inr (.inl h)
  · -- runs: the probe
    have c1 := hc.1
    have c2 := hc.2.1
    change (!CmpOp.apply .eq .W64 (env.load 14 32 8) (BitVec.ofNat 64 1)) = true at c1
    change CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.load 14 32 8) (env.load 14 32 8))
      (BitVec.ofNat 64 0) = false at c2
    rw [l32, one_cond hl64, Bool.not_eq_true', decide_eq_false_iff_not] at c1
    rw [l32, zero_cond hl64, decide_eq_false_iff_not] at c2
    exact .done _ (.inr (.inr (.inl (n9_probe hpre hS hX hA hm hpc (by omega)))))
  · -- one run: the last probe
    have c1 := hc.1
    change (!CmpOp.apply .eq .W64 (env.load 14 32 8) (BitVec.ofNat 64 1)) = false at c1
    rw [l32, one_cond hl64, Bool.not_eq_false', decide_eq_true_eq] at c1
    exact .done _ (.inr (.inr (.inr (n9_last hpre hS hX hA hm hpc c1))))

end
end

end ProverAsm.Bus.X64.VFold
