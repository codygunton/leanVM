module

public import ProverAsm.Bus.X64.Products.Round.Vert.Room
public import ProverAsm.Model.Gkr.Vertical.Kernels
public import ProverAsm.Runtime.Sites.BusGkr
import ProverAsm.Bus.X64.Products.Kit.Cmp
import ProverAsm.Bus.X64.Products.Two.LoopFacts
import ProverAsm.Bus.X64.Products.Round.WeightsFacts
import ProverAsm.Bus.X64.LayoutTables.Pair.Facts
import ProverAsm.Heavy

/-!
# The vertical fold: the three inputs

`head_run`: from 6251, at 1024 rows or more, to the first tree's spare buffer (6325): the three trees' inputs are at 1216, and the numbers of their folded groups in registers.
-/

namespace ProverAsm.Bus.X64.Products.Vert

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus ProverAsm.Statement.Bus.X64
open ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Bus.Callees ProverAsm.Bus.X64.Products.RowText ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.Frame ProverAsm.Bus.X64.Products.Build
open ProverAsm.Model.Gkr
open ProverAsm.Bus.X64.Products.Two (allOf_intro)
open LeanVM.Parameters

set_option Elab.async false

@[expose] public section

/-- The inputs of the fold: each tree's groups if it has some, its rows if not. -/
def inps (ls : Fin 3 → Layer) (t : Fin 3) : Vertical.Input := Vertical.toInput (verticalInputs ls t)

/-- The number of the folded groups of the tree `u`. -/
abbrev outN (ls : Fin 3 → Layer) : Nat → Nat := vNOut (inps ls)

/-- The number of elements of the input: of scalars, or of groups. -/
def inLen (s : Layer) : Nat := if s.groups.size = 0 then s.values.size else s.groups.size

/-- **The words of the input** of a tree: its tag, its slice, its runs of ones. -/
structure InWords (m0 : MachineData) (b : TreeBufs) (s : Layer) (t : Nat) (m : MachineData) : Prop where
  tag : FW m0 m (1216 + 40 * t) (if s.groups.size = 0 then 0 else 1)
  ptr : FW m0 m (1224 + 40 * t) (if s.groups.size = 0 then b.vp else b.gp).toNat
  len : FW m0 m (1232 + 40 * t) (inLen s)
  op : FW m0 m (1240 + 40 * t) b.op.toNat
  n : FW m0 m (1248 + 40 * t) s.ones.length

end

public section

theorem inps_ones (ls : Fin 3 → Layer) (t : Fin 3) : (inps ls t).ones = (ls t).ones := rfl

theorem inps_data (ls : Fin 3 → Layer) (t : Fin 3) : (inps ls t).data = if (ls t).groups.size = 0 then .rows (ls t).values else .groups (ls t).groups := by
  unfold inps Vertical.toInput verticalInputs
  by_cases h : (ls t).groups.size = 0
  · have : (ls t).groups.isEmpty = true := by rw [Array.isEmpty_iff_size_eq_zero]; exact h
    simp only [this, h, ite_true]
  · have : (ls t).groups.isEmpty = false := by rw [Bool.eq_false_iff, ne_eq, Array.isEmpty_iff_size_eq_zero]; exact h
    simp only [this, h, ite_false, Bool.false_eq_true]

theorem outN_eq (ls : Fin 3 → Layer) (t : Fin 3) : outN ls t.val = ((if (ls t).groups.size = 0 then ((ls t).values.size + 63) / 64 else (ls t).groups.size) + 1) / 2 := by
  rw [outN, vNOut, dite_eq_left t.isLt]
  unfold Vertical.nOutOf Vertical.Input.len
  rw [inps_data]
  by_cases h : (ls t).groups.size = 0
  · simp only [h, ite_true]
  · simp only [h, ite_false]
    rfl

/-- **The numbers of the folded groups**: each tree has one at least, and they fit. -/
theorem outN_bounds {ls : Fin 3 → Layer} {t : Fin 3} (h4 : 4 ≤ (ls t).rows.size) (hv : 24 * (ls t).values.size < 2 ^ 61) (hg : 1536 * (ls t).groups.size < 2 ^ 61) : 0 < outN ls t.val ∧ outN ls t.val < 2 ^ 52 := by
  rw [outN_eq]
  by_cases h : (ls t).groups.size = 0
  · have : (ls t).rows = (ls t).values := rows_of_groups _ (Array.size_eq_zero_iff.mp h)
    rw [this] at h4
    rw [ite_eq_left h]
    omega
  · rw [ite_eq_right h]
    omega

section
variable [Kraken.Labels] {env : Env} {e : Sym} {n : Nat}

theorem and32_eval {k : Nat} (h : e.eval env = BitVec.ofNat 64 n) (hk : k ≤ 32) : (Sym.bin .and .W32 e (.lit (2 ^ k - 1))).eval env = BitVec.ofNat 64 (n % 2 ^ k) := by
  show BitVec.setWidth 64 (BitVec.setWidth 32 (e.eval env) &&& BitVec.setWidth 32 (BitVec.ofNat 64 (2 ^ k - 1))) = _
  rw [h]
  refine Round.ofNat_of_toNat ?_
  have hp : 2 ^ k ≤ 2 ^ 32 := Nat.pow_le_pow_right (by decide) hk
  have hp0 : 0 < 2 ^ k := Nat.two_pow_pos k
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (show 2 ^ k - 1 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show 2 ^ k - 1 < 2 ^ 32 by omega), Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (show 2 ^ 32 ∣ 2 ^ 64 by decide), Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 hk),
    Nat.mod_eq_of_lt (show n % 2 ^ k < 2 ^ 64 by have := Nat.mod_lt n hp0; omega)]

theorem halfUp_eval (h : e.eval env = BitVec.ofNat 64 n) (hn : n < 2 ^ 63) : (halfUp e).eval env = BitVec.ofNat 64 ((n + 1) / 2) := by
  have h1 : (Sym.bin .and .W32 e (.lit 1)).eval env = BitVec.ofNat 64 (n % 2 ^ 1) := and32_eval (k := 1) h (by decide)
  have e0 : (halfUp e).eval env = BinOp.apply .add .W64 (BinOp.apply .shr .W64 (e.eval env) (BitVec.ofNat 64 1)) ((Sym.bin .and .W32 e (.lit 1)).eval env) := rfl
  rw [e0, h1, h, Lin.add_apply, Round.shr_apply _ (by decide)]
  refine Round.ofNat_of_toNat ?_
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  omega

theorem groupsUp_eval (h : e.eval env = BitVec.ofNat 64 n) (hn : n < 2 ^ 63) : (groupsUp e).eval env = BitVec.ofNat 64 ((n + 63) / 64) := by
  have h1 : (Sym.bin .and .W32 e (.lit 63)).eval env = BitVec.ofNat 64 (n % 2 ^ 6) := and32_eval (k := 6) h (by decide)
  have e0 : (groupsUp e).eval env = BinOp.apply .sub .W64 (BinOp.apply .sub .W64 (BinOp.apply .shr .W64 (e.eval env) (BitVec.ofNat 64 6)) (BitVec.ofNat 64 18446744073709551615))
      (if CmpOp.ult.apply .W64 ((Sym.bin .and .W32 e (.lit 63)).eval env) (BitVec.ofNat 64 1) then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) := rfl
  rw [e0, h1, h, Round.shr_apply _ (by decide), Round.sub_apply, Round.sub_apply, cmp_ult (by omega) (by decide) rfl]
  refine Round.ofNat_of_toNat ?_
  by_cases h0 : n % 2 ^ 6 < 1
  · rw [decide_eq_true h0, ite_eq_left rfl, BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega
  · rw [decide_eq_false h0, ite_eq_right (by decide), BitVec.toNat_sub, BitVec.toNat_sub, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
    omega

/-- The code's test for `0` of a number. -/
theorem zero_nat (h : e.eval env = BitVec.ofNat 64 n) (hn : n < 2 ^ 64) : (zero e).eval env = decide (n = 0) := by
  have h1 := zero_eval (a := e) (env := env) rfl
  rw [h1, h]
  refine decide_eq_decide.mpr ⟨fun h ↦ ?_, fun h ↦ by rw [h]; rfl⟩
  have := congrArg BitVec.toNat h
  rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn] at this

end

/-- The six ghosts of a tree. -/
@[expose] def treeG (b : TreeBufs) (s : Layer) : List (BitVec 64) := [b.vp, BitVec.ofNat 64 s.values.size, b.gp, BitVec.ofNat 64 s.groups.size, b.op, BitVec.ofNat 64 s.ones.length]

/-- The ghosts of the start, from 18 on. -/
@[expose] def headG (L : Fin 3 → TreeBufs) (ls : Fin 3 → Layer) : List (BitVec 64) :=
  [0, 0] ++ (treeG (L 0) (ls 0) ++ treeG (L 1) (ls 1) ++ treeG (L 2) (ls 2)) ++ [BitVec.ofNat 64 (ls 0).logicalRows]

/-- **A tree's words at the start**, with their values as bit-vectors. -/
theorem tree_words {d : MachineData} {m0 : MachineData} {t : Nat} {b : TreeBufs} {s : Layer} {T : Array E} {i : Nat} (h : TreeStateAt d.dmem (gf m0 (1808 + 104 * t)) b s T i) :
    AllOf (fun p : Nat × BitVec 64 ↦ FW m0 d (1808 + 104 * t + p.1) p.2.toNat) ([8, 16, 32, 40, 80, 88].zip (treeG b s)) ∧ FW m0 d (1808 + 104 * t + 96) s.logicalRows := by
  have key : ∀ {o v : Nat}, UsizeAt d.dmem (off (gf m0 (1808 + 104 * t)) o) v → FW m0 d (1808 + 104 * t + o) v := fun {o v} h ↦ by
    have := ProverAsm.Bus.X64.LayoutTables.Pair.wordAt_of_usizeAt h
    rwa [show off (gf m0 (1808 + 104 * t)) o = gf m0 (1808 + 104 * t + o) from (gf_add m0 _ o).symm] at this
  have num : ∀ {o v : Nat}, UsizeAt d.dmem (off (gf m0 (1808 + 104 * t)) o) v → FW m0 d (1808 + 104 * t + o) (BitVec.ofNat 64 v).toNat := fun {o v} h ↦ by
    have hv : v < 2 ^ 64 := h.1
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
    exact key h
  obtain ⟨⟨⟨-, -, -, v1, -⟩, -⟩, -, ⟨-, ⟨-, -, -, g1, -⟩, -⟩, ⟨-, ⟨-, -, -, o1, -⟩, -⟩, r1⟩ := h.layer
  obtain ⟨-, b1, -, b2, -, -, b3⟩ := h.bufs
  rw [Array.length_toList] at v1
  have add : ∀ a b : Nat, off (gf m0 (1808 + 104 * t)) (a + b) = off (off (gf m0 (1808 + 104 * t)) a) b := fun a b ↦ by simp only [off, BitVec.ofNat_add, BitVec.add_assoc]
  exact ⟨⟨key b1, num v1, key b2, num (o := 24 + 16) (by rw [add]; exact g1), key b3, num (o := 72 + 16) (by rw [add]; exact o1), trivial⟩, key r1⟩

/-- **The input's words of a tree**, from the walk's. -/
theorem in_words [Kraken.Labels] {env : Env} {d m0 : MachineData} {t : Nat} {b : TreeBufs} {s : Layer} (he : AllOf (fun p : Nat × BitVec 64 ↦ (hg t p.1).eval env = p.2) ([0, 1, 2, 3, 4, 5].zip (treeG b s)))
    (hv : 24 * s.values.size < 2 ^ 61) (hg' : 1536 * s.groups.size < 2 ^ 61) (hn : s.ones.length < 2 ^ 64) (h : AllOf (fun x : Nat × Sym ↦ WordAt d.dmem (gf m0 x.1) 8 (x.2.eval env).toNat) (inW t)) : InWords m0 b s t d := by
  obtain ⟨e0, e1, e2, e3, e4, e5, -⟩ := he
  obtain ⟨w0, w1, w2, w3, w4, -⟩ := h
  dsimp only at e0 e1 e2 e3 e4 e5 w0 w1 w2 w3 w4
  have hz := zero_nat e3 (by omega)
  have nat : ∀ {v : Nat}, v < 2 ^ 64 → (BitVec.ofNat 64 v).toNat = v := fun h ↦ by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
  have hnz : (SBool.not (zero (hg t 3))).eval env = !decide (s.groups.size = 0) := by rw [← hz]; rfl
  refine ⟨?_, ?_, ?_, by rw [← e4]; exact w3, by rw [← nat hn, ← e5]; exact w4⟩
  · have e : (Sym.bin .merge .W8 (.lit 0) (.ite (.not (zero (hg t 3))) (.lit 1) (.lit 0))).eval env = BinOp.apply .merge .W8 (BitVec.ofNat 64 0) (if (SBool.not (zero (hg t 3))).eval env then BitVec.ofNat 64 1 else BitVec.ofNat 64 0) := rfl
    rw [e, hnz] at w0
    by_cases h0 : s.groups.size = 0
    · rw [decide_eq_true h0] at w0
      rw [ite_eq_left h0]
      exact w0
    · rw [decide_eq_false h0] at w0
      rw [ite_eq_right h0]
      exact w0
  · have e : (Sym.ite (.not (zero (hg t 3))) (hg t 2) (hg t 0)).eval env = if (SBool.not (zero (hg t 3))).eval env then (hg t 2).eval env else (hg t 0).eval env := rfl
    rw [e, hnz, e2, e0] at w1
    by_cases h0 : s.groups.size = 0
    · rw [decide_eq_true h0] at w1
      rw [ite_eq_left h0]
      exact w1
    · rw [decide_eq_false h0] at w1
      rw [ite_eq_right h0]
      exact w1
  · have e : (if t = 0 then Sym.ite (zero (hg t 3)) (hg t 1) (hg t 3) else Sym.ite (.not (zero (hg t 3))) (hg t 3) (hg t 1)).eval env = BitVec.ofNat 64 (inLen s) := by
      unfold inLen
      split
      · show (if (zero (hg t 3)).eval env then (hg t 1).eval env else (hg t 3).eval env) = _
        rw [hz, e1, e3]
        by_cases h0 : s.groups.size = 0
        · rw [decide_eq_true h0, ite_eq_left h0]; rfl
        · rw [decide_eq_false h0, ite_eq_right h0]; rfl
      · show (if (SBool.not (zero (hg t 3))).eval env then (hg t 3).eval env else (hg t 1).eval env) = _
        rw [hnz, e1, e3]
        by_cases h0 : s.groups.size = 0
        · rw [decide_eq_true h0, ite_eq_left h0]; rfl
        · rw [decide_eq_false h0, ite_eq_right h0]; rfl
    have hl : inLen s < 2 ^ 64 := by unfold inLen; split <;> omega
    rw [e, nat hl] at w2
    exact w2

/-- The number of the folded groups, from the walk's register. -/
theorem out_eval [Kraken.Labels] {env : Env} {ls : Fin 3 → Layer} {t : Fin 3} {b : TreeBufs} {z z' : Bool} (he : AllOf (fun p : Nat × BitVec 64 ↦ (hg t.val p.1).eval env = p.2) ([0, 1, 2, 3, 4, 5].zip (treeG b (ls t))))
    (hv : 24 * (ls t).values.size < 2 ^ 61) (hg' : 1536 * (ls t).groups.size < 2 ^ 61) (hc : (testC z' t.val z).1.eval env = (testC z' t.val z).2) : (outS t.val z).eval env = BitVec.ofNat 64 (outN ls t.val) := by
  obtain ⟨-, e1, -, e3, -⟩ := he
  have hz := zero_nat e3 (by omega)
  have hz' : z = decide ((ls t).groups.size = 0) := by
    cases z'
    · exact hc.symm.trans hz
    · have hc : (!(zero (hg t.val 3)).eval env) = !z := hc
      rw [hz] at hc
      simpa using hc.symm
  rw [outN_eq]
  by_cases h0 : (ls t).groups.size = 0
  · rw [hz', decide_eq_true h0, ite_eq_left h0]
    exact halfUp_eval (groupsUp_eval e1 (by omega)) (by omega)
  · rw [hz', decide_eq_false h0, ite_eq_right h0]
    exact halfUp_eval e3 (by omega)

/-- **The sizes of a tree's arrays**, from its blocks. -/
theorem tree_sizes [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks W own : List (BitVec 64 × Nat)} {m0 m : MachineData} {lines : Nat → BitVec 64 × Nat} {f : Nat}
    (hk : KeptAt rt S σ T pool wp tb cell sc f blocks W m0 σ' lines own m) {d : DataMem} {p : BitVec 64} {b : TreeBufs} {s : Layer} {tt : Array E} {i : Nat} (h : TreeStateAt d p b s tt i) (hb : ∀ x ∈ b.blocks, x ∈ own) :
    s.values.size ≤ b.vcap ∧ 24 * s.values.size < 2 ^ 61 ∧ s.groups.size ≤ b.gcap ∧ 1536 * s.groups.size < 2 ^ 61 ∧ s.ones.length ≤ b.ocap ∧ 16 * s.ones.length < 2 ^ 61 := by
  have lv : ∀ x ∈ own, x.2 < 2 ^ 61 := fun x hx ↦ (hk.la.2.2 x (hk.own.live x hx)).2.2.2.1.trans (by decide)
  obtain ⟨⟨⟨c, hc, -, -, hcl, -⟩, -⟩, hcap, -⟩ := h.layer
  have h1 : s.values.size ≤ b.vcap := by rw [ProverAsm.Contract.Layout.usize_unique hcap hc]; simpa using hcl
  have one : ∀ {a : BitVec 64} {z c : Nat}, ((a, z * c) ∈ [(b.vp, 24 * b.vcap), (b.gp, 1536 * b.gcap), (b.sp, 1536 * b.scap)]) → z * c < 2 ^ 61 := fun {a z c} hm ↦ by
    by_cases h0 : 0 < z * c
    · exact lv (a, z * c) (hb _ (List.mem_append_left _ (List.mem_filter.mpr ⟨hm, decide_eq_true h0⟩)))
    · omega
  have v := one (a := b.vp) (z := 24) (c := b.vcap) (by simp)
  have g := one (a := b.gp) (z := 1536) (c := b.gcap) (by simp)
  have o : 16 * b.ocap < 2 ^ 61 := by
    by_cases h0 : b.ocap = 0
    · rw [h0]; decide
    · exact lv (b.op, 16 * b.ocap) (hb _ (List.mem_append_right _ (by rw [Buf.block, ite_eq_right h0]; exact List.mem_singleton_self _)))
  have h2 := h.groups.1
  have h3 := h.onesCap.2
  exact ⟨h1, by omega, h2, by omega, h3, by omega⟩

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {g : ProductsArgs} {m0 : MachineData} {k : Nat} {s0 st : MachineState} {lines : Nat → BitVec 64 × Nat}
  {Q : MachineState → Prop} {own hold : List (BitVec 64 × Nat)} {d0 : DataMem} {L : Fin 3 → TreeBufs} {ls : Fin 3 → Layer} {tt : Fin 3 → Array E} {i : Nat}

set_option maxHeartbeats 2000000 in
/-- **The three inputs** (6251 to 6325), at 1024 rows or more. -/
theorem head_run (H : Home rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0) (hp : Placed productsCode k)
    (P : Hold rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0 [(160, 168), (216, 232), (1216, 1336)] hold d0 lines (depth m0) own σ' st.data) (hpc : st.pc = Host.addrOf (k + 6251))
    (hL : ∀ t : Fin 3, TreeStateAt st.data.dmem (gf m0 (1808 + 104 * t.val)) (L t) (ls t) (tt t) i) (hb : ∀ t, ∀ x ∈ (L t).blocks, x ∈ own) (hi : 1024 ≤ 2 ^ i) (hi' : i < 64) (hs : Reaches s0 st)
    (cont : ∀ st', st'.pc = Host.addrOf (k + 6325) → Hold rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0 [(160, 168), (216, 232), (1216, 1336)] hold d0 lines (depth m0) own σ' st'.data →
      Nums st'.data (outN ls) (fun _ ↦ 0) 0 → (∀ t : Fin 3, InWords m0 (L t) (ls t) t.val st'.data) → FW m0 st'.data 160 (L 0).op.toNat → FW m0 st'.data 224 (ls 0).ones.length →
      FrSame m0 [(160, 168), (224, 232), (1216, 1336)] st.data.dmem st'.data.dmem → Reaches s0 st' → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have sz := fun t ↦ tree_sizes P.kept (hL t) (hb t)
  let vs := headG L ls
  have hrs : head.regions (ghosts m0 vs) = frameReg m0 :: [] := rfl
  have tw := fun t : Fin 3 ↦ tree_words (hL t)
  have hrow : (ls 0).logicalRows = 2 ^ i := (hL 0).ok.rows
  have hlt : 2 ^ i < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hi'
  have leaf : ∀ z0 z1 z2 st1, Got rt S σ T pool wp tb cell sc (taken g) (g.regions m0) m0 σ' lines own head (ghosts m0 vs) k st.data (leafH z0 z1 z2) st1 → Reaches s0 st1 →
      Hold rt S σ T pool wp tb cell sc (taken g) (Kit.written g m0) (g.regions m0) m0 [(160, 168), (216, 232), (1216, 1336)] hold d0 lines (depth m0) own σ' st1.data → Eventually (step1 Host.exe) Q st1 := fun z0 z1 z2 st1 G s1 P1 ↦ by
    obtain ⟨-, f1, -, r1, w1, -⟩ := G.live rfl
    obtain ⟨c2, c1, c0, -⟩ := G.conds
    obtain ⟨-, r2, r3, r4, r5, -⟩ := r1
    obtain ⟨wa, wb⟩ := w1
    obtain ⟨wb, wc⟩ := wb
    replace wc : AllOf (fun x : Nat × Sym ↦ WordAt st1.data.dmem (gf m0 x.1) 8 (x.2.eval (head.envAt k (ghosts m0 vs) st.data)).toNat) (inW 0 ++ inW 1 ++ inW 2) := wc
    have v0 : AllOf (fun p : Nat × BitVec 64 ↦ (hg 0 p.1).eval (head.envAt k (ghosts m0 vs) st.data) = p.2) ([0, 1, 2, 3, 4, 5].zip (treeG (L 0) (ls 0))) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
    have v1 : AllOf (fun p : Nat × BitVec 64 ↦ (hg 1 p.1).eval (head.envAt k (ghosts m0 vs) st.data) = p.2) ([0, 1, 2, 3, 4, 5].zip (treeG (L 1) (ls 1))) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
    have v2 : AllOf (fun p : Nat × BitVec 64 ↦ (hg 2 p.1).eval (head.envAt k (ghosts m0 vs) st.data) = p.2) ([0, 1, 2, 3, 4, 5].zip (treeG (L 2) (ls 2))) := ⟨rfl, rfl, rfl, rfl, rfl, rfl, trivial⟩
    have n1 : ∀ t, (ls t).ones.length < 2 ^ 64 := fun t ↦ by have := (sz t).2.2.2.2.2; omega
    have wm : ∀ t : Fin 3, AllOf (fun x : Nat × Sym ↦ WordAt st1.data.dmem (gf m0 x.1) 8 (x.2.eval (head.envAt k (ghosts m0 vs) st.data)).toNat) (inW t.val) := fun t ↦ allOf_intro fun x hx ↦
      mem_of_allOf wc (by
        fin_cases t
        · exact List.mem_append_left _ (List.mem_append_left _ hx)
        · exact List.mem_append_left _ (List.mem_append_right _ hx)
        · exact List.mem_append_right _ hx)
    refine cont st1 (G.stop _ rfl) P1 ⟨r3.trans (out_eval (t := 0) v0 (sz 0).2.1 (sz 0).2.2.2.1 c0), r4.trans (out_eval (t := 1) v1 (sz 1).2.1 (sz 1).2.2.2.1 c1), r5.trans (out_eval (t := 2) v2 (sz 2).2.1 (sz 2).2.2.2.1 c2), r2,
      fun u hu ↦ absurd hu (Nat.not_lt_zero _)⟩ (fun t ↦ ?_) wa ?_ f1 s1
    · fin_cases t
      · exact in_words v0 (sz 0).2.1 (sz 0).2.2.2.1 (n1 0) (wm 0)
      · exact in_words v1 (sz 1).2.1 (sz 1).2.2.2.1 (n1 1) (wm 1)
      · exact in_words v2 (sz 2).2.1 (sz 2).2.2.2.1 (n1 2) (wm 2)
    · have : WordAt st1.data.dmem (gf m0 224) 8 (BitVec.ofNat 64 (ls 0).ones.length).toNat := wb
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (n1 0)] at this
  have t0 := tw 0
  have t1 := (tw 1).1
  have t2 := (tw 2).1
  obtain ⟨⟨a0, a1, a2, a3, a4, a5, -⟩, hr0⟩ := t0
  obtain ⟨b0, b1, b2, b3, b4, b5, -⟩ := t1
  obtain ⟨c0, c1, c2, c3, c4, c5, -⟩ := t2
  refine P.walk H hp head_ok (bs := []) (bd := []) (fs := headW) (ms := []) ⟨rfl, (List.append_nil _).symm, rfl, rfl⟩ hrs
    (fun _ h ↦ by cases h) .nil hpc trivial ⟨?_, a0, a1, a2, a3, a4, a5, b0, b1, b2, b3, b4, b5, c0, c1, c2, c3, c4, c5, trivial⟩ (fun _ h ↦ by cases h) trivial trivial
    (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (c := (0, 0)) (.inl rfl) (fun w hw p hp' ↦ ?_) hs ⟨fun st1 G _ _ ↦ ?_, fun st1 G s1 h1 ↦ leaf _ _ _ st1 G s1 (h1 rfl).1, fun st1 G s1 h1 ↦ leaf _ _ _ st1 G s1 (h1 rfl).1,
      fun st1 G s1 h1 ↦ leaf _ _ _ st1 G s1 (h1 rfl).1, fun st1 G s1 h1 ↦ leaf _ _ _ st1 G s1 (h1 rfl).1, fun st1 G s1 h1 ↦ leaf _ _ _ st1 G s1 (h1 rfl).1, fun st1 G s1 h1 ↦ leaf _ _ _ st1 G s1 (h1 rfl).1,
      fun st1 G s1 h1 ↦ leaf _ _ _ st1 G s1 (h1 rfl).1, fun st1 G s1 h1 ↦ leaf _ _ _ st1 G s1 (h1 rfl).1, trivial⟩
  · show FW m0 st.data 1904 (BitVec.ofNat 64 (ls 0).logicalRows).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact hr0
  · simp only [wHead, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hp'
  · exfalso
    have e : (CmpOp.ult.apply .W64 (BitVec.ofNat 64 (ls 0).logicalRows) (BitVec.ofNat 64 1023) || CmpOp.eq.apply .W64 (BitVec.ofNat 64 (ls 0).logicalRows) (BitVec.ofNat 64 1023)) = true := G.conds.1
    rw [hrow] at e
    rcases Bool.or_eq_true_iff.mp e with e | e
    · have := of_decide_eq_true (cmp_ult (by omega) (by decide) e).symm
      omega
    · have := of_decide_eq_true (cmp_eq (by omega) (by decide) e).symm
      omega

end

end

#guard_axioms head_run

end ProverAsm.Bus.X64.Products.Vert
