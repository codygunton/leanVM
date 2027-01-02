module

public import ProverAsm.Whir.Rec.OpenFirst.PathKit
public import ProverAsm.Whir.Rec.OpenFirst.PathModel
import all ProverAsm.Whir.Rec.OpenFirst.PathWalks
import ProverAsm.Whir.Rec.OpenFirst.Fill
import ProverAsm.Whir.Rec.OpenFirst.FillRow
import ProverAsm.Whir.Rec.OpenFirst.Order.Whole
import ProverAsm.Whir.Rec.OpenFirst.Groups
import ProverAsm.Whir.Rec.OpenFirst.RowCopy
import ProverX64V3Clmul.Whir.Open.HeapWalk.Block
import ProverAsm.Heavy

/-!
# The openings of level 0: of two known siblings one is dropped (x86-64)

- `DropCx`: the known nodes' block. `DropAt`: what holds while the nodes' siblings are dropped in place.
- `drop_sibs`: from directive 4137 to 4223, where RAX is the number of the nodes that are kept.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding setAt setAt_ne
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverAsm.Whir.Rec.Kit ProverX64V3Clmul.Whir.Open ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverX64V3Clmul.KeccakGkr.RowsSums
open ProverAsm.Commit.X64.Rows (setAt)

set_option linter.unusedSectionVars false

@[expose] public section

/-- **The block of the known nodes**, `n` of them, at `sp`; `R` are the held blocks that stay. -/
structure DropCx (own R : List (BitVec 64 × Nat)) (sp : BitVec 64) (cS n : Nat) : Prop where
  mem : (sp, cS) ∈ own
  off : (sp, cS) ∉ R
  cap : 8 * n ≤ cS
  few : n ≤ 1000
  sub : ∀ b ∈ R, b ∈ own

/-- **The nodes' siblings are being dropped**: the numbers `G` are in the block. `v` are R8, R15 and RBX. -/
structure DropAt [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (ps : BitVec 64) (m0 : MachineData) (σ' : RtState)
    (lines : Nat → BitVec 64 × Nat) (own R : List (BitVec 64 × Nat)) (mA : MachineData) (sp : BitVec 64) (n : Nat) (v : Fin 2 → BitVec 64) (G : Nat → Nat) (m : MachineData) : Prop where
  mid : Mid rt S σ T pool wp tb cell sc blocks ps m0 σ' lines own mA [] ((ps, proverStateBytes) :: R) recFrame m
  kept : reg m .r10 = reg mA .r10 ∧ reg m .rsi = reg mA .rsi
  nums : Has n G sp m
  rbp : reg m .rbp = sp
  r8 : reg m .r8 = BitVec.ofNat 64 n
  r15 : reg m .r15 = v 0
  rbx : reg m .rbx = v 1

end

public section

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 mA : MachineData} {lines : Nat → BitVec 64 × Nat} {own R : List (BitVec 64 × Nat)} {k : Nat} {s0 st st' : MachineState} {sp : BitVec 64} {cS n w a : Nat} {v : Fin 2 → BitVec 64} {F G : Nat → Nat}
  {Z : MachineState → Prop}
variable (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hS : recFrame + 8 ≤ S) (hp : Placed recCode k) (C : DropCx own R sp cS n)
include H hAr hS hp C

local notation "At'" => DropAt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines own R mA sp n v
local notation "Go" => Eventually (step1 Host.exe)
local notation "Key" => (fun x : Nat ↦ x >>> 1)

omit H hAr hS hp C in
/-- The code's test that two nodes are siblings. -/
theorem sib_eval {E : Env} {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h40 : E.vars 40 = BitVec.ofNat 64 x) (h41 : E.vars 41 = BitVec.ofNat 64 y) :
    (SBool.cmp .ult .W64 (.bin .xor .W64 (.var 40) (.var 41)) (.lit 2)).eval E = decide (x >>> 1 = y >>> 1) := by
  have e : (NativeRustcX64.Sym.bin .xor .W64 (.var 40) (.var 41)).eval E = BitVec.ofNat 64 (x ^^^ y) := by
    show BinOp.apply .xor .W64 (E.vars 40) (E.vars 41) = _
    rw [h40, h41]
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_xor, toNat_of hx, toNat_of hy, toNat_of (Nat.xor_lt_two_pow hx hy)]
  rw [nv_lt e (b := .lit 2) (y := 2) rfl (Nat.xor_lt_two_pow hx hy) (by decide), decide_eq_decide]
  exact xor_two x y

/-- The registers that stay, at a leaf that writes nothing. -/
theorem drop_next {A : Cut2} {es : List (BitVec 64 × Nat)} {rest ws : List (BitVec 64)} {lf : Leaf} (h : At' G st.data) (hE : Extra S m0 st.data es) (hO : InOwn own es)
    (hA : Mid8At m0 es A (mg m0 mA es (sp :: BitVec.ofNat 64 n :: v 0 :: v 1 :: rest) ws)) (hl : lf.Holds (A.envAt k (mg m0 mA es (sp :: BitVec.ofNat 64 n :: v 0 :: v 1 :: rest) ws) st.data) k st')
    (hsp : lf.S.reg .rsp = some (.ptr 0 (8 : Nat))) (hw : writesWithin lf.S [] = true) (h14 : (lf.S.reg .r14, lf.S.reg .r10, lf.S.reg .rsi) = (some (.reg .r14), some (.reg .r10), some (.reg .rsi)))
    (hg : lf.S.reg .rbp = some (.var 18) ∧ lf.S.reg .r8 = some (.var 19) ∧ lf.S.reg .r15 = some (.var 20) ∧ lf.S.reg .rbx = some (.var 21)) : At' G st'.data := by
  obtain ⟨hm, hs⟩ := still_leaf H hAr h.mid hS hA hE hO C.sub C.mem hl hsp hw (congrArg Prod.fst h14)
  exact ⟨hm, ⟨(leaf_reg hl (v := .reg .r10) (congrArg (·.2.1) h14)).trans h.kept.1, (leaf_reg hl (v := .reg .rsi) (congrArg (·.2.2) h14)).trans h.kept.2⟩, h.nums.same fun i hi ↦ hs i (Nat.lt_of_lt_of_le hi C.cap), leaf_reg hl hg.1, leaf_reg hl hg.2.1, leaf_reg hl hg.2.2.1, leaf_reg hl hg.2.2.2⟩

/-- The regions of a step that reads node `a`: the end of the nodes that are kept, and node `a`. -/
@[expose] def _root_.ProverAsm.Whir.Rec.OpenFirst.dropEs (sp : BitVec 64) (w a : Nat) : List (BitVec 64 × Nat) := [(sp + BitVec.ofNat 64 (8 * (w - 1)), 8 * 2), (sp + BitVec.ofNat 64 (8 * a), 8 * 1)]

/-- **A step**: node `a` is read, and dropped or kept. -/
theorem drop_step {A : Cut2} {rest : List (BitVec 64)} (h : At' G st.data) (hD : Ded Key n F G w a) (hwa : w < a) (ha : a < n)
    (hA : Mid8At m0 (dropEs sp w a) A (mg m0 mA (dropEs sp w a) (sp :: BitVec.ofNat 64 n :: v 0 :: v 1 :: rest) [BitVec.ofNat 64 (G (w - 1)), BitVec.ofNat 64 (F a)])) :
    let E := A.envAt k (mg m0 mA (dropEs sp w a) (sp :: BitVec.ofNat 64 n :: v 0 :: v 1 :: rest) [BitVec.ofNat 64 (G (w - 1)), BitVec.ofNat 64 (F a)]) st.data
    (Extra S m0 st.data (dropEs sp w a) ∧ InOwn own (dropEs sp w a)) ∧
      (WordAt st.data.dmem (E.base 1 + BitVec.ofNat 64 0) 8 (BitVec.ofNat 64 (G (w - 1))).toNat ∧ WordAt st.data.dmem (E.base 2 + BitVec.ofNat 64 0) 8 (BitVec.ofNat 64 (F a)).toNat) ∧
      (SBool.cmp .ult .W64 (.bin .xor .W64 (.var 40) (.var 41)) (.lit 2)).eval E = decide (G (w - 1) >>> 1 = F a >>> 1) ∧
      (∀ {lf : Leaf}, lf.Holds E k st' → lf.S.reg .rsp = some (.ptr 0 (8 : Nat)) → writesWithin lf.S [] = true → (lf.S.reg .r14, lf.S.reg .r10, lf.S.reg .rsi) = (some (.reg .r14), some (.reg .r10), some (.reg .rsi)) →
        lf.S.reg .rbp = some (.var 18) ∧ lf.S.reg .r8 = some (.var 19) ∧ lf.S.reg .r15 = some (.var 20) ∧ lf.S.reg .rbx = some (.var 21) → G (w - 1) >>> 1 = F a >>> 1 → At' G st'.data ∧ Ded Key n F G w (a + 1)) ∧
      (∀ {lf : Leaf}, lf.Holds E k st' → lf.S.reg .rsp = some (.ptr 0 (8 : Nat)) → writesWithin lf.S [(1, 8, 16)] = true → (lf.S.reg .r14, lf.S.reg .r10, lf.S.reg .rsi) = (some (.reg .r14), some (.reg .r10), some (.reg .rsi)) → hasWord A lf.S 1 8 (.var 41) = true →
        lf.S.reg .rbp = some (.var 18) ∧ lf.S.reg .r8 = some (.var 19) ∧ lf.S.reg .r15 = some (.var 20) ∧ lf.S.reg .rbx = some (.var 21) → ¬ G (w - 1) >>> 1 = F a >>> 1 →
        At' (setAt G w (F a)) st'.data ∧ Ded Key n F (setAt G w (F a)) (w + 1) (a + 1)) := by
  intro E
  have w0 := hD.pos
  have hcap := C.cap
  obtain ⟨hE, hO⟩ := two_parts H h.mid.kept C.mem (o := w - 1) (c := 2) (o' := a) (c' := 1) (by omega) (by omega) (by decide) (by decide)
  have b1 : E.base 1 = sp + BitVec.ofNat 64 (8 * (w - 1)) := base8' (i := 0) hA rfl
  have b2 : E.base 2 = sp + BitVec.ofNat 64 (8 * a) := base8' (i := 1) hA rfl
  obtain ⟨w1, l1⟩ := num_word h.mid.kept C.mem C.cap h.nums (j := w - 1) (by omega) (o := w - 1) (i := 0) rfl
  obtain ⟨w2, l2⟩ := num_word h.mid.kept C.mem C.cap h.nums (j := a) ha (o := a) (i := 0) rfl
  rw [hD.rest a (Nat.le_refl _)] at w2 l2
  refine ⟨⟨hE, hO⟩, ⟨by rw [b1]; exact w1, by rw [b2]; exact w2⟩, sib_eval l1 l2 rfl rfl, fun {lf} hl hsp hw h14 hg he ↦ ⟨drop_next H hAr hS hp C h hE hO hA hl hsp hw h14 hg, hD.skip ha he⟩, fun {lf} hl hsp hw h14 hx hg he ↦ ⟨?_, hD.push ha he⟩⟩
  obtain ⟨hm, hs⟩ := place_leaf H hAr h.mid hS hA hE hO C.sub C.mem C.off (r := 0) (o := w - 1) (c := 2) (lo := 8) (hi := 16) rfl (by omega) (by decide) (by decide) hl hsp hw (congrArg Prod.fst h14)
  refine ⟨hm, ⟨(leaf_reg hl (v := .reg .r10) (congrArg (·.2.1) h14)).trans h.kept.1, (leaf_reg hl (v := .reg .rsi) (congrArg (·.2.2) h14)).trans h.kept.2⟩, has_put (o := w) (c := 1) h.nums (fun i hi hx ↦ hs i (by omega) (by omega)) (fun j hj ↦ ?_) fun j hj hx ↦ put_ne _ _ (by omega), leaf_reg hl hg.1, leaf_reg hl hg.2.1, leaf_reg hl hg.2.2.1, leaf_reg hl hg.2.2.2⟩
  obtain rfl : j = 0 := by omega
  have := (word8 hA hl (i := 0) (o := 8) hx rfl).2
  rw [show NativeRustcX64.Sym.eval E (.var 41) = BitVec.ofNat 64 (F a) from rfl, toNat_of l2, HeapWalk.shift_add, show 8 * (w - 1) + 8 = 8 * (w + 0) by omega] at this
  rw [this, Nat.add_zero, put_self]

omit H hAr hS hp C in
theorem pw_eval {E : Env} {i : NativeRustcX64.Sym} {x : Nat} (h : E.vars 18 = sp) (hi : i.eval E = BitVec.ofNat 64 x) : (NativeRustcX64.Sym.bin .add .W64 (.var 18) (.bin .mul .W64 i (.lit 8))).eval E = sp + BitVec.ofNat 64 (8 * x) :=
  pv_add (i := 0) (j := x * 8) (a := .var 18) (h.trans (p0 sp)) (nv_mul hi 8) (by omega)

omit H hAr hS hp C in
theorem isN {c : SBool} {E : Env} {p : Prop} [Decidable p] (h : c.eval E = decide p) (b : (SBool.not c).eval E = true) : ¬ p := isT (nv_not h) b
omit H hAr hS hp C in
theorem isNN {c : SBool} {E : Env} {p : Prop} [Decidable p] (h : c.eval E = decide p) (b : (SBool.not c).eval E = false) : p := not_not.mp (isF (nv_not h) b)

/-- **One node, where the number of those left is odd.** -/
theorem drop_odd (hpc : st.pc = Host.addrOf (k + 4176)) (h : At' G st.data) (hD : Ded Key n F G w a) (hwa : w < a) (ha : a < n) (hdx : reg st.data .rdx = BitVec.ofNat 64 a) (hcx : reg st.data .rcx = BitVec.ofNat 64 (a + 1)) (hax : reg st.data .rax = BitVec.ofNat 64 w) (hr : Reaches s0 st)
    (cont : ∀ st' w' G', At' G' st'.data → Ded Key n F G' w' (a + 1) → w' < a + 1 → reg st'.data .rax = BitVec.ofNat 64 w' → st'.pc = Host.addrOf (k + 4185) → reg st'.data .rdx = BitVec.ofNat 64 (a + 1) → reg st'.data .rcx = BitVec.ofNat 64 (a + 1) → Reaches s0 st' → Go Z st') : Go Z st := by
  have w0 := hD.pos; have hfew := C.few
  let es := dropEs sp w a
  let rest : List (BitVec 64) := [BitVec.ofNat 64 a, BitVec.ofNat 64 w, BitVec.ofNat 64 (a + 1)]
  let ws : List (BitVec 64) := [BitVec.ofNat 64 (G (w - 1)), BitVec.ofNat 64 (F a)]
  have hA : Mid8At m0 es p4176 (mg m0 mA es (sp :: BitVec.ofNat 64 n :: v 0 :: v 1 :: rest) ws) := rfl
  let E := p4176.envAt k (mg m0 mA es (sp :: BitVec.ofNat 64 n :: v 0 :: v 1 :: rest) ws) st.data
  have D := fun st' ↦ drop_step (st' := st') (rest := rest) H hAr hS hp C h hD hwa ha hA
  obtain ⟨⟨hE, hO⟩, ⟨w1, w2⟩, q, -, -⟩ := D st
  have b1 : E.base 1 = sp + BitVec.ofNat 64 (8 * (w - 1)) := base8' (i := 0) hA rfl
  have b2 : E.base 2 = sp + BitVec.ofNat 64 (8 * a) := base8' (i := 1) hA rfl
  have ax : (NativeRustcX64.Sym.bin .add .W64 (.var 23) (.lit 1)).eval E = BitVec.ofNat 64 (w + 1) := nv_add (a := .var 23) (x := w) rfl (b := .lit 1) (y := 1) rfl
  have al1 : (pw (.var 18) (.var 23)).eval E = E.base 1 + BitVec.ofInt 64 8 := (pw_eval (E := E) (sp := sp) rfl (x := w) rfl).trans (by rw [b1]; exact up8 _ w0)
  have al2 : (pw (.var 18) (.var 22)).eval E = E.base 2 + BitVec.ofInt 64 (0) := (pw_eval (E := E) (sp := sp) rfl (x := a) rfl).trans (by rw [b2]; exact at0 _)
  refine mid_walk8 H hAr h.mid hS hp q4176 hA hE hO hpc (us := []) (os := []) rfl rfl rfl rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨h.rbp, h.r8, h.r15, h.rbx, hdx, hax, hcx, trivial⟩ ⟨⟨rfl, w1⟩, ⟨rfl, w2⟩, trivial⟩
    ⟨al1, al2, trivial⟩ trivial ⟨trivial, trivial, trivial⟩ hr ⟨fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, trivial⟩
  · obtain ⟨h1, h2⟩ := (D st').2.2.2.1 hl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ (isT q hl.2.1.1)
    exact cont st' w G h1 h2 (by omega) (leaf_reg hl (v := .var 23) rfl) hl.2.2 (leaf_reg hl (v := .var 24) rfl) (leaf_reg hl (v := .var 24) rfl) hr'
  · obtain ⟨h1, h2⟩ := (D st').2.2.2.2 hl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ (isF q hl.2.1.1)
    exact cont st' (w + 1) _ h1 h2 (by omega) ((leaf_reg hl rfl).trans ax) hl.2.2 (leaf_reg hl (v := .var 24) rfl) (leaf_reg hl (v := .var 24) rfl) hr'

/-- **The first node of a pair.** -/
theorem drop_one (hpc : st.pc = Host.addrOf (k + 4198)) (h : At' G st.data) (hD : Ded Key n F G w a) (hwa : w < a) (ha : a < n) (hdx : reg st.data .rdx = BitVec.ofNat 64 a) (hax : reg st.data .rax = BitVec.ofNat 64 w) (hr : Reaches s0 st)
    (cont : ∀ st' w' G', At' G' st'.data → Ded Key n F G' w' (a + 1) → w' < a + 1 → reg st'.data .rax = BitVec.ofNat 64 w' → st'.pc = Host.addrOf (k + 4206) → reg st'.data .rdx = BitVec.ofNat 64 a → Reaches s0 st' → Go Z st') : Go Z st := by
  have w0 := hD.pos; have hfew := C.few
  let es := dropEs sp w a
  let rest : List (BitVec 64) := [BitVec.ofNat 64 a, BitVec.ofNat 64 w]
  let ws : List (BitVec 64) := [BitVec.ofNat 64 (G (w - 1)), BitVec.ofNat 64 (F a)]
  have hA : Mid8At m0 es p4198 (mg m0 mA es (sp :: BitVec.ofNat 64 n :: v 0 :: v 1 :: rest) ws) := rfl
  let E := p4198.envAt k (mg m0 mA es (sp :: BitVec.ofNat 64 n :: v 0 :: v 1 :: rest) ws) st.data
  have D := fun st' ↦ drop_step (st' := st') (rest := rest) H hAr hS hp C h hD hwa ha hA
  obtain ⟨⟨hE, hO⟩, ⟨w1, w2⟩, q, -, -⟩ := D st
  have b1 : E.base 1 = sp + BitVec.ofNat 64 (8 * (w - 1)) := base8' (i := 0) hA rfl
  have b2 : E.base 2 = sp + BitVec.ofNat 64 (8 * a) := base8' (i := 1) hA rfl
  have ax : (NativeRustcX64.Sym.bin .add .W64 (.var 23) (.lit 1)).eval E = BitVec.ofNat 64 (w + 1) := nv_add (a := .var 23) (x := w) rfl (b := .lit 1) (y := 1) rfl
  have al1 : (pw (.var 18) (.var 23)).eval E = E.base 1 + BitVec.ofInt 64 8 := (pw_eval (E := E) (sp := sp) rfl (x := w) rfl).trans (by rw [b1]; exact up8 _ w0)
  have al2 : (pw (.var 18) (.var 22)).eval E = E.base 2 + BitVec.ofInt 64 (0) := (pw_eval (E := E) (sp := sp) rfl (x := a) rfl).trans (by rw [b2]; exact at0 _)
  refine mid_walk8 H hAr h.mid hS hp q4198 hA hE hO hpc (us := []) (os := []) rfl rfl rfl rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨h.rbp, h.r8, h.r15, h.rbx, hdx, hax, trivial⟩ ⟨⟨rfl, w1⟩, ⟨rfl, w2⟩, trivial⟩
    ⟨al1, al2, trivial⟩ trivial ⟨trivial, trivial, trivial⟩ hr ⟨fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, trivial⟩
  · obtain ⟨h1, h2⟩ := (D st').2.2.2.1 hl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ (isT q hl.2.1.1)
    exact cont st' w G h1 h2 (by omega) (leaf_reg hl (v := .var 23) rfl) hl.2.2 (leaf_reg hl (v := .var 22) rfl) hr'
  · obtain ⟨h1, h2⟩ := (D st').2.2.2.2 hl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ (isF q hl.2.1.1)
    exact cont st' (w + 1) _ h1 h2 (by omega) ((leaf_reg hl rfl).trans ax) hl.2.2 (leaf_reg hl (v := .var 22) rfl) hr'

/-- **The second node of a pair.** -/
theorem drop_two {b : Nat} (hb : a = b + 1) (hpc : st.pc = Host.addrOf (k + 4206)) (h : At' G st.data) (hD : Ded Key n F G w a) (hwa : w < a) (ha : a < n) (hdx : reg st.data .rdx = BitVec.ofNat 64 b) (hax : reg st.data .rax = BitVec.ofNat 64 w) (hr : Reaches s0 st)
    (cont : ∀ st' w' G', At' G' st'.data → Ded Key n F G' w' (a + 1) → w' < a + 1 → reg st'.data .rax = BitVec.ofNat 64 w' → (a + 1 = n ∧ st'.pc = Host.addrOf (k + 4188) ∨ a + 1 ≠ n ∧ st'.pc = Host.addrOf (k + 4198)) → reg st'.data .rdx = BitVec.ofNat 64 (a + 1) → Reaches s0 st' → Go Z st') : Go Z st := by
  have w0 := hD.pos; have hfew := C.few
  let es := dropEs sp w a
  let rest : List (BitVec 64) := [BitVec.ofNat 64 b, BitVec.ofNat 64 w]
  let ws : List (BitVec 64) := [BitVec.ofNat 64 (G (w - 1)), BitVec.ofNat 64 (F a)]
  have hA : Mid8At m0 es p4206 (mg m0 mA es (sp :: BitVec.ofNat 64 n :: v 0 :: v 1 :: rest) ws) := rfl
  let E := p4206.envAt k (mg m0 mA es (sp :: BitVec.ofNat 64 n :: v 0 :: v 1 :: rest) ws) st.data
  have D := fun st' ↦ drop_step (st' := st') (rest := rest) H hAr hS hp C h hD hwa ha hA
  obtain ⟨⟨hE, hO⟩, ⟨w1, w2⟩, q, -, -⟩ := D st
  have b1 : E.base 1 = sp + BitVec.ofNat 64 (8 * (w - 1)) := base8' (i := 0) hA rfl
  have b2 : E.base 2 = sp + BitVec.ofNat 64 (8 * a) := base8' (i := 1) hA rfl
  have ax : (NativeRustcX64.Sym.bin .add .W64 (.var 23) (.lit 1)).eval E = BitVec.ofNat 64 (w + 1) := nv_add (a := .var 23) (x := w) rfl (b := .lit 1) (y := 1) rfl
  have dx : (NativeRustcX64.Sym.bin .add .W64 (.lit 2) (.var 22)).eval E = BitVec.ofNat 64 (a + 1) := (nv_add (a := .lit 2) (x := 2) (b := .var 22) (y := b) rfl rfl).trans (by congr 1; omega)
  have q2 := nv_eq (a := .var 19) (E := E) (x := n) rfl dx (by omega) (by omega)
  have al1 : (pw (.var 18) (.var 23)).eval E = E.base 1 + BitVec.ofInt 64 8 := (pw_eval (E := E) (sp := sp) rfl (x := w) rfl).trans (by rw [b1]; exact up8 _ w0)
  have al2 : (pw (.var 18) (.var 22)).eval E = E.base 2 + BitVec.ofInt 64 (-8) := (pw_eval (E := E) (sp := sp) rfl (x := b) rfl).trans (by rw [b2, hb]; exact dn8 _ _)
  refine mid_walk8 H hAr h.mid hS hp q4206 hA hE hO hpc (us := []) (os := []) rfl rfl rfl rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨h.rbp, h.r8, h.r15, h.rbx, hdx, hax, trivial⟩ ⟨⟨rfl, w1⟩, ⟨rfl, w2⟩, trivial⟩
    ⟨al1, al2, trivial⟩ trivial ⟨trivial, trivial, trivial, trivial, trivial⟩ hr ⟨fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, trivial⟩
  · obtain ⟨h1, h2⟩ := (D st').2.2.2.1 hl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ (isT q hl.2.1.2.1)
    exact cont st' w G h1 h2 (by omega) (leaf_reg hl (v := .var 23) rfl) (.inl ⟨(isT q2 hl.2.1.1).symm, hl.2.2⟩) ((leaf_reg hl rfl).trans dx) hr'
  · obtain ⟨h1, h2⟩ := (D st').2.2.2.1 hl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ (isT q hl.2.1.2.1)
    exact cont st' w G h1 h2 (by omega) (leaf_reg hl (v := .var 23) rfl) (.inr ⟨fun e ↦ isF q2 hl.2.1.1 e.symm, hl.2.2⟩) ((leaf_reg hl rfl).trans dx) hr'
  · obtain ⟨h1, h2⟩ := (D st').2.2.2.2 hl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ (isF q hl.2.1.2.1)
    exact cont st' (w + 1) _ h1 h2 (by omega) ((leaf_reg hl rfl).trans ax) (.inl ⟨(isT q2 hl.2.1.1).symm, hl.2.2⟩) ((leaf_reg hl rfl).trans dx) hr'
  · obtain ⟨h1, h2⟩ := (D st').2.2.2.2 hl rfl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩ (isF q hl.2.1.2.1)
    exact cont st' (w + 1) _ h1 h2 (by omega) ((leaf_reg hl rfl).trans ax) (.inr ⟨fun e ↦ isF q2 hl.2.1.1 e.symm, hl.2.2⟩) ((leaf_reg hl rfl).trans dx) hr'

/-- **The cut at 4223**: `w` nodes are kept. -/
abbrev _root_.ProverAsm.Whir.Rec.OpenFirst.DropEnd (P : (Nat → Nat) → MachineData → Prop) (k n : Nat) (F : Nat → Nat) (sp : BitVec 64) (s0 : MachineState) (Q : MachineState → Prop) : Prop :=
  ∀ st' w G, st'.pc = Host.addrOf (k + 4223) → P G st'.data → Ded (fun x ↦ x >>> 1) n F G w n → reg st'.data .rax = BitVec.ofNat 64 w → reg st'.data .rcx = sp + BitVec.ofNat 64 (8 * w) → Reaches s0 st' → Q st'

/-- All nodes are read. -/
theorem drop_end (cont : DropEnd (fun G m ↦ At' G m) k n F sp s0 (Go Z)) (hpc : st.pc = Host.addrOf (k + 4188)) (h : At' G st.data) (hD : Ded Key n F G w n) (hax : reg st.data .rax = BitVec.ofNat 64 w) (hr : Reaches s0 st) : Go Z st := by
  have h0 := hD.pos; have h1 := hD.le; have h2 := C.few
  let rs : List (BitVec 64) := [sp, BitVec.ofNat 64 n, v 0, v 1, 0, BitVec.ofNat 64 w]
  have hA : Mid8At m0 [] p4188 (mg m0 mA [] rs []) := rfl
  let E := p4188.envAt k (mg m0 mA [] rs []) st.data
  have v23 : (NativeRustcX64.Sym.var 23).eval E = BitVec.ofNat 64 w := rfl
  have q := nv_eq (a := .bin .and .W64 (.var 23) (.var 23)) (b := .lit 0) (y := 0) (nv_self v23) rfl (by omega) (by decide)
  have cx := pw_eval (E := E) (sp := sp) (i := .var 23) rfl v23
  refine mid_walk8 H hAr h.mid hS hp q4188 hA extra_nil .nil hpc (us := []) (os := []) rfl rfl rfl rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨h.rbp, h.r8, h.r15, h.rbx, hax, trivial⟩ trivial trivial trivial
    ⟨trivial, trivial, trivial⟩ hr ⟨fun st' hl _ ↦ absurd (isT q hl.2.1.1) (by omega), fun st' hl hr' ↦ ?_, trivial⟩
  have h' := drop_next H hAr hS hp C h extra_nil .nil hA hl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
  exact cont st' w G hl.2.2 h' hD (leaf_reg hl (v := .var 23) rfl) ((leaf_reg hl rfl).trans cx) hr'

/-- **Two nodes a turn.** -/
theorem drop_pairs (cont : DropEnd (fun G m ↦ At' G m) k n F sp s0 (Go Z)) : ∀ (c w a : Nat) (G : Nat → Nat) (st : MachineState), a + 2 * (c + 1) = n → w < a → st.pc = Host.addrOf (k + 4198) → At' G st.data → Ded Key n F G w a → reg st.data .rdx = BitVec.ofNat 64 a →
    reg st.data .rax = BitVec.ofNat 64 w → Reaches s0 st → Go Z st := by
  intro c
  induction c with
  | zero =>
    intro w a G st hn hwa hpc h hD hdx hax hr
    exact drop_one H hAr hS hp C hpc h hD hwa (by omega) hdx hax hr fun st1 w1 G1 h1 hD1 hw1 hax1 hpc1 hdx1 hr1 ↦
      drop_two H hAr hS hp C rfl hpc1 h1 hD1 hw1 (by omega) hdx1 hax1 hr1 fun st2 w2 G2 h2 hD2 hw2 hax2 hx hdx2 hr2 ↦ by
        rcases hx with ⟨e, hpc2⟩ | ⟨e, -⟩
        · rw [e] at hD2
          exact drop_end H hAr hS hp C cont hpc2 h2 hD2 hax2 hr2
        · omega
  | succ c ih =>
    intro w a G st hn hwa hpc h hD hdx hax hr
    exact drop_one H hAr hS hp C hpc h hD hwa (by omega) hdx hax hr fun st1 w1 G1 h1 hD1 hw1 hax1 hpc1 hdx1 hr1 ↦
      drop_two H hAr hS hp C rfl hpc1 h1 hD1 hw1 (by omega) hdx1 hax1 hr1 fun st2 w2 G2 h2 hD2 hw2 hax2 hx hdx2 hr2 ↦ by
        rcases hx with ⟨e, -⟩ | ⟨-, hpc2⟩
        · omega
        · exact ih w2 (a + 1 + 1) G2 st2 (by omega) hw2 hpc2 h2 hD2 hdx2 hax2 hr2

/-- The nodes that are left are a whole number of pairs, or RCX is past the last one. -/
theorem drop_even (cont : DropEnd (fun G m ↦ At' G m) k n F sp s0 (Go Z)) {c : Nat} (hpc : st.pc = Host.addrOf (k + 4185)) (h : At' G st.data) (hD : Ded Key n F G w a) (hwa : w < a) (he : (n - a) % 2 = 0) (hc : c = a ∨ c = a + 1 ∧ a < n) (hdx : reg st.data .rdx = BitVec.ofNat 64 a)
    (hax : reg st.data .rax = BitVec.ofNat 64 w) (hcx : reg st.data .rcx = BitVec.ofNat 64 c) (hr : Reaches s0 st) : Go Z st := by
  have h0 := hD.pos; have h1 := hD.lt; have h2 := C.few
  let rs : List (BitVec 64) := [sp, BitVec.ofNat 64 n, v 0, v 1, BitVec.ofNat 64 a, BitVec.ofNat 64 w, BitVec.ofNat 64 c]
  have hA : Mid8At m0 [] p4185 (mg m0 mA [] rs []) := rfl
  let E := p4185.envAt k (mg m0 mA [] rs []) st.data
  have q := nv_eq (a := .var 19) (b := .var 24) (E := E) (x := n) (y := c) rfl rfl (by omega) (by omega)
  refine mid_walk8 H hAr h.mid hS hp q4185 hA extra_nil .nil hpc (us := []) (os := []) rfl rfl rfl rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨h.rbp, h.r8, h.r15, h.rbx, hdx, hax, hcx, trivial⟩ trivial trivial trivial
    ⟨trivial, trivial, trivial⟩ hr ⟨fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, trivial⟩
  all_goals have h' := drop_next H hAr hS hp C h extra_nil .nil hA hl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
  · have hc' := isN q hl.2.1.1
    exact drop_pairs H hAr hS hp C cont ((n - a) / 2 - 1) w a G st' (by omega) hwa hl.2.2 h' hD (leaf_reg hl (v := .var 22) rfl) (leaf_reg hl (v := .var 23) rfl) hr'
  · have hc' := isNN q hl.2.1.1
    obtain rfl : a = n := by omega
    exact drop_end H hAr hS hp C cont hl.2.2 h' hD (leaf_reg hl (v := .var 23) rfl) hr'

/-- **The nodes after the first one that is dropped.** -/
theorem drop_rest (cont : DropEnd (fun G m ↦ At' G m) k n F sp s0 (Go Z)) (hpc : st.pc = Host.addrOf (k + 4170)) (h : At' G st.data) (hD : Ded Key n F G w a) (hwa : w < a) (ha : a < n) (hdx : reg st.data .rdx = BitVec.ofNat 64 a)
    (hax : reg st.data .rax = BitVec.ofNat 64 w) (hr : Reaches s0 st) : Go Z st := by
  have h0 := hD.pos; have h2 := C.few
  let rs : List (BitVec 64) := [sp, BitVec.ofNat 64 n, v 0, v 1, BitVec.ofNat 64 a, BitVec.ofNat 64 w]
  have hA : Mid8At m0 [] p4170 (mg m0 mA [] rs []) := rfl
  let E := p4170.envAt k (mg m0 mA [] rs []) st.data
  have cx : (NativeRustcX64.Sym.bin .add .W64 (.var 22) (.lit 1)).eval E = BitVec.ofNat 64 (a + 1) := nv_add (a := .var 22) (x := a) rfl (b := .lit 1) (y := 1) rfl
  have q : (SBool.cmp .eq .W8 (.bin .and .W8 (.bin .sub .W32 (.un .trunc .W32 (.var 19)) (.var 22)) (.lit 1)) (.lit 0)).eval E = decide ((n - a) % 2 = 0) := by
    rw [nv_odd (nv_sub32 (nv_trunc (a := .var 19) (E := E) (x := n) rfl) (b := .var 22) (n := a) rfl), decide_eq_decide]
    omega
  refine mid_walk8 H hAr h.mid hS hp q4170 hA extra_nil .nil hpc (us := []) (os := []) rfl rfl rfl rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨h.rbp, h.r8, h.r15, h.rbx, hdx, hax, trivial⟩ trivial trivial trivial
    ⟨trivial, trivial, trivial⟩ hr ⟨fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, trivial⟩
  all_goals have h' := drop_next H hAr hS hp C h extra_nil .nil hA hl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
  · exact drop_even H hAr hS hp C cont hl.2.2 h' hD hwa (isT q hl.2.1.1) (.inr ⟨rfl, ha⟩) (leaf_reg hl (v := .var 22) rfl) (leaf_reg hl (v := .var 23) rfl) ((leaf_reg hl rfl).trans cx) hr'
  · have hc := isF q hl.2.1.1
    exact drop_odd H hAr hS hp C hl.2.2 h' hD hwa ha (leaf_reg hl (v := .var 22) rfl) ((leaf_reg hl rfl).trans cx) (leaf_reg hl (v := .var 23) rfl) hr' fun st2 w2 G2 h2 hD2 hw2 hax2 hpc2 hdx2 hcx2 hr2 ↦
      drop_even H hAr hS hp C cont hpc2 h2 hD2 hw2 (by omega) (.inl rfl) hdx2 hax2 hcx2 hr2

/-- **The search for the first two siblings**: the first `j + 2` nodes have none. -/
theorem drop_scan (cont : DropEnd (fun G m ↦ At' G m) k n F sp s0 (Go Z)) (w360 : FrWord m0 360 (8 * n) mA) : ∀ (c j : Nat) (st : MachineState), j + 2 + c = n → st.pc = Host.addrOf (k + 4157) → At' F st.data → Ded Key n F F (j + 2) (j + 2) → reg st.data .rdx = BitVec.ofNat 64 j →
    reg st.data .rcx = BitVec.ofNat 64 (n - 2) → Reaches s0 st → Go Z st := by
  have hfew := C.few; have hcap := C.cap
  -- The loop's test.
  have test : ∀ (j : Nat) (st : MachineState), j + 2 ≤ n → st.pc = Host.addrOf (k + 4157) → At' F st.data → Ded Key n F F (j + 2) (j + 2) → reg st.data .rdx = BitVec.ofNat 64 j → reg st.data .rcx = BitVec.ofNat 64 (n - 2) → Reaches s0 st →
      (∀ st', j + 2 < n → st'.pc = Host.addrOf (k + 4160) → At' F st'.data → reg st'.data .rdx = BitVec.ofNat 64 j → reg st'.data .rcx = BitVec.ofNat 64 (n - 2) → Reaches s0 st' → Go Z st') → Go Z st := by
    intro j st hj hpc h hD hdx hcx hr go
    let rs : List (BitVec 64) := [sp, BitVec.ofNat 64 n, v 0, v 1, BitVec.ofNat 64 j, BitVec.ofNat 64 (n - 2)]
    have hA : Mid8At m0 [] p4157 (mg m0 mA [] rs []) := rfl
    let E := p4157.envAt k (mg m0 mA [] rs []) st.data
    have q := nv_eq (a := .var 23) (b := .var 22) (E := E) (x := n - 2) (y := j) rfl rfl (by omega) (by omega)
    have f360 : (NativeRustcX64.Sym.var (1000 + 360)).eval E = BitVec.ofNat 64 (8 * n) := gfv.trans (by rw [show fv m0 mA 360 = 8 * n from w360.2])
    refine mid_walk8 H hAr h.mid hS hp q4157 hA extra_nil .nil hpc (us := [360]) (os := []) rfl rfl rfl rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨h.rbp, h.r8, h.r15, h.rbx, hdx, hcx, trivial⟩ trivial trivial trivial
      ⟨trivial, trivial, trivial⟩ hr ⟨fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, trivial⟩
    all_goals have h' := drop_next H hAr hS hp C h extra_nil .nil hA hl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
    · have hc := isT q hl.2.1.1
      have e : j + 2 = n := by omega
      rw [e] at hD
      exact cont st' n F hl.2.2 h' hD (leaf_reg hl (v := .var 19) rfl) ((leaf_reg hl rfl).trans (pv_add (i := 0) (a := .var 18) (E := E) (p0 sp) f360 (by omega))) hr'
    · have hc := isF q hl.2.1.1
      exact go st' (by omega) hl.2.2 h' (leaf_reg hl (v := .var 22) rfl) (leaf_reg hl (v := .var 23) rfl) hr'
  intro c
  induction c with
  | zero => exact fun j st hj hpc h hD hdx hcx hr ↦ test j st (by omega) hpc h hD hdx hcx hr fun _ h _ _ _ _ _ ↦ by omega
  | succ c ih =>
  intro j st hj hpc h hD hdx hcx hr
  refine test j st (by omega) hpc h hD hdx hcx hr fun st1 hj1 hpc1 h1 hdx1 hcx1 hr1 ↦ ?_
  obtain ⟨hE, hO⟩ := one_part H h1.mid.kept C.mem (o := j + 1) (c := 2) (by omega) (by decide)
  let es : List (BitVec 64 × Nat) := [(sp + BitVec.ofNat 64 (8 * (j + 1)), 8 * 2)]
  let rest : List (BitVec 64) := [BitVec.ofNat 64 j, BitVec.ofNat 64 (n - 2)]
  let ws : List (BitVec 64) := [BitVec.ofNat 64 (F (j + 1)), BitVec.ofNat 64 (F (j + 2))]
  have hA : Mid8At m0 es p4160 (mg m0 mA es (sp :: BitVec.ofNat 64 n :: v 0 :: v 1 :: rest) ws) := rfl
  let E := p4160.envAt k (mg m0 mA es (sp :: BitVec.ofNat 64 n :: v 0 :: v 1 :: rest) ws) st1.data
  have b1 : E.base 1 = sp + BitVec.ofNat 64 (8 * (j + 1)) := base8' (i := 0) hA rfl
  obtain ⟨w1, l1⟩ := num_word h1.mid.kept C.mem C.cap h1.nums (j := j + 1) (by omega) (o := j + 1) (i := 0) rfl
  obtain ⟨w2, l2⟩ := num_word h1.mid.kept C.mem C.cap h1.nums (j := j + 2) (by omega) (o := j + 1) (i := 8) (by omega)
  have q := sib_eval (E := E) l1 l2 rfl rfl
  have v22 : (NativeRustcX64.Sym.var 22).eval E = BitVec.ofNat 64 j := rfl
  have d1 : (NativeRustcX64.Sym.bin .add .W64 (.var 22) (.lit 1)).eval E = BitVec.ofNat 64 (j + 1) := nv_add v22 (b := .lit 1) (y := 1) rfl
  have d3 : (NativeRustcX64.Sym.bin .add .W64 (.var 22) (.lit 3)).eval E = BitVec.ofNat 64 (j + 3) := nv_add v22 (b := .lit 3) (y := 3) rfl
  have a2 : (NativeRustcX64.Sym.bin .add .W64 (.lit 2) (.var 22)).eval E = BitVec.ofNat 64 (j + 2) := (nv_add (a := .lit 2) (x := 2) rfl v22).trans (by rw [Nat.add_comm])
  have q3 := nv_lt d3 (b := .var 19) (y := n) rfl (by omega) (by omega)
  have al1 : (pw (.var 18) (.var 22)).eval E = E.base 1 + BitVec.ofInt 64 (-8) := (pw_eval (E := E) (sp := sp) rfl (x := j) rfl).trans (by rw [b1]; exact dn8 _ _)
  refine mid_walk8 H hAr h1.mid hS hp q4160 hA hE hO hpc1 (us := []) (os := []) rfl rfl rfl rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨h1.rbp, h1.r8, h1.r15, h1.rbx, hdx1, hcx1, trivial⟩
    ⟨⟨rfl, b1.symm ▸ w1⟩, ⟨rfl, b1.symm ▸ w2⟩, trivial⟩ ⟨al1, trivial⟩ trivial ⟨trivial, trivial, trivial, trivial⟩ hr1 ⟨fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, trivial⟩
  all_goals have h' := drop_next H hAr hS hp C h1 hE hO hA hl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
  · have hc := isN q hl.2.1.1
    exact ih (j + 1) st' (by omega) hl.2.2 h' (hD.scan (by omega) hc) ((leaf_reg hl rfl).trans d1) (leaf_reg hl (v := .var 23) rfl) hr'
  · have hc := isNN q hl.2.1.2.1
    have hn := isN q3 hl.2.1.1
    have hD' := hD.skip (by omega) hc
    rw [show j + 2 + 1 = n by omega] at hD'
    exact cont st' (j + 2) F hl.2.2 h' hD' ((leaf_reg hl rfl).trans a2) ((leaf_reg hl rfl).trans (pw_eval (E := E) (sp := sp) rfl a2)) hr'
  · have hc := isNN q hl.2.1.2.1
    have hn := isNN q3 hl.2.1.1
    exact drop_rest H hAr hS hp C cont hl.2.2 h' (hD.skip (by omega) hc) (by omega) (by omega) ((leaf_reg hl rfl).trans d3) ((leaf_reg hl rfl).trans a2) hr'

end

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 mA : MachineData} {lines : Nat → BitVec 64 × Nat} {own R : List (BitVec 64 × Nat)} {k : Nat} {s0 st : MachineState} {sp pv tag : BitVec 64} {cS n : Nat} {F : Nat → Nat}
  {Z : MachineState → Prop}

/-- **Of two siblings one is dropped.** `pv` and `tag` are the words 7824 and 72. -/
theorem drop_sibs (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hS : recFrame + 8 ≤ S) (hp : Placed recCode k) (C : DropCx own R sp cS n) (hn : 0 < n)
    (hM : Mid rt S σ T pool wp tb cell sc blocks ps m0 σ' lines own mA [] ((ps, proverStateBytes) :: R) recFrame st.data) (hM10 : reg st.data .r10 = reg mA .r10 ∧ reg st.data .rsi = reg mA .rsi) (hF : Has n F sp st.data) (w360 : FrWord m0 360 (8 * n) mA) (w7824 : FrWord m0 7824 pv.toNat mA)
    (w72 : FrWord m0 72 tag.toNat mA) (hpc : st.pc = Host.addrOf (k + 4137)) (hbp : reg st.data .rbp = sp) (h8 : reg st.data .r8 = BitVec.ofNat 64 n) (hr : Reaches s0 st)
    (cont : DropEnd (fun G m ↦ DropAt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines own R mA sp n ![pv, tag] G m) k n F sp s0 (Eventually (step1 Host.exe) Z)) : Eventually (step1 Host.exe) Z st := by
  have hfew := C.few; have hcap := C.cap
  let rs : List (BitVec 64) := [sp, BitVec.ofNat 64 n]
  have hA : Mid8At m0 [] p4137 (mg m0 mA [] rs []) := rfl
  let E := p4137.envAt k (mg m0 mA [] rs []) st.data
  have q := nv_eq (a := .var 19) (b := .lit 1) (y := 1) (E := E) (x := n) rfl rfl (by omega) (by decide)
  have g : ∀ {o : Nat} {x : BitVec 64}, FrWord m0 o x.toNat mA → (NativeRustcX64.Sym.var (1000 + o)).eval E = x := fun {o x} h ↦ gfv.trans (by rw [show fv m0 mA o = x.toNat from h.2, BitVec.ofNat_toNat, BitVec.setWidth_eq])
  refine mid_walk8 H hAr hM hS hp q4137 hA extra_nil .nil hpc (us := [7824, 72]) (os := []) rfl rfl rfl rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨hbp, h8, trivial⟩ trivial trivial trivial
    ⟨trivial, trivial, trivial⟩ hr ⟨fun st' hl hr' ↦ ?_, fun st1 hl hr1 ↦ ?_, trivial⟩
  all_goals
    obtain ⟨hm, hs⟩ := still_leaf H hAr hM hS hA extra_nil .nil C.sub C.mem hl rfl rfl
    have h1 : DropAt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines own R mA sp n ![pv, tag] F _ :=
      ⟨hm, ⟨(leaf_reg hl (v := .reg .r10) rfl).trans hM10.1, (leaf_reg hl (v := .reg .rsi) rfl).trans hM10.2⟩, hF.same fun i hi ↦ hs i (Nat.lt_of_lt_of_le hi C.cap), leaf_reg hl (v := .var 18) rfl, leaf_reg hl (v := .var 19) rfl, (leaf_reg hl (v := .var (1000 + 7824)) rfl).trans (g w7824), (leaf_reg hl (v := .var (1000 + 72)) rfl).trans (g w72)⟩
  · have hc := isT q hl.2.1.1
    have hD : Ded (fun x ↦ x >>> 1) n F F 1 1 := .one hn
    rw [show Ded (fun x ↦ x >>> 1) n F F 1 1 = Ded (fun x ↦ x >>> 1) n F F 1 n by rw [hc]] at hD
    exact cont st' 1 F hl.2.2 h1 hD (leaf_reg hl (v := .lit 1) rfl) ((leaf_reg hl rfl).trans (pv_add (i := 0) (a := .var 18) (E := E) (p0 sp) (nv_lit 8) (by omega))) hr'
  have hc := isF q hl.2.1.1
  obtain ⟨hE, hO⟩ := one_part H h1.mid.kept C.mem (o := 0) (c := 2) (by omega) (by decide)
  let es : List (BitVec 64 × Nat) := [(sp + BitVec.ofNat 64 (8 * 0), 8 * 2)]
  let ws : List (BitVec 64) := [BitVec.ofNat 64 (F 0), BitVec.ofNat 64 (F 1)]
  have hA : Mid8At m0 es p4144 (mg m0 mA es (sp :: BitVec.ofNat 64 n :: ![pv, tag] 0 :: ![pv, tag] 1 :: []) ws) := rfl
  let E := p4144.envAt k (mg m0 mA es (sp :: BitVec.ofNat 64 n :: ![pv, tag] 0 :: ![pv, tag] 1 :: []) ws) st1.data
  have b1 : E.base 1 = sp + BitVec.ofNat 64 (8 * 0) := base8' (i := 0) hA rfl
  obtain ⟨w1, l1⟩ := num_word h1.mid.kept C.mem C.cap h1.nums (j := 0) (by omega) (o := 0) (i := 0) rfl
  obtain ⟨w2, l2⟩ := num_word h1.mid.kept C.mem C.cap h1.nums (j := 1) (by omega) (o := 0) (i := 8) (by omega)
  have q := sib_eval (E := E) l1 l2 rfl rfl
  have q2 := nv_eq (a := .var 19) (b := .lit 2) (y := 2) (E := E) (x := n) rfl rfl (by omega) (by decide)
  have cx : (NativeRustcX64.Sym.bin .add .W64 (.var 19) (.lit 18446744073709551614)).eval E = BitVec.ofNat 64 (n - 2) := by
    refine (nv_add (a := .var 19) (x := n) rfl (b := .lit 18446744073709551614) rfl).trans ?_
    rw [show n + 18446744073709551614 = (n - 2) + 2 ^ 64 by omega, BitVec.ofNat_add]
    simp
  have hD : Ded (fun x ↦ x >>> 1) n F F 1 1 := .one hn
  have al1 : (NativeRustcX64.Sym.var 18).eval E = E.base 1 + BitVec.ofInt 64 0 := by rw [b1]; exact (p0 sp).trans (at0 _)
  refine mid_walk8 H hAr h1.mid hS hp q4144 hA hE hO hl.2.2 (us := []) (os := []) rfl rfl rfl rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨h1.rbp, h1.r8, h1.r15, h1.rbx, trivial⟩
    ⟨⟨rfl, b1.symm ▸ w1⟩, ⟨rfl, b1.symm ▸ w2⟩, trivial⟩ ⟨al1, trivial⟩ trivial ⟨trivial, trivial, trivial, trivial⟩ hr1 ⟨fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, trivial⟩
  all_goals have h' := drop_next H hAr hS hp C h1 hE hO hA hl rfl rfl rfl ⟨rfl, rfl, rfl, rfl⟩
  · exact drop_scan H hAr hS hp C cont w360 (n - 2) 0 st' (by omega) hl.2.2 h' (hD.scan (by omega) (isN q hl.2.1.1)) (leaf_reg hl (v := .lit 0) rfl) ((leaf_reg hl rfl).trans cx) hr'
  · have hn2 := isN q2 hl.2.1.1
    exact drop_rest H hAr hS hp C cont hl.2.2 h' (hD.skip (by omega) (isNN q hl.2.1.2.1)) (by omega) (by omega) (leaf_reg hl (v := .lit 2) rfl) (leaf_reg hl (v := .lit 1) rfl) hr'
  · have hn2 := isNN q2 hl.2.1.1
    have hD' := hD.skip (by omega) (isNN q hl.2.1.2.1)
    rw [show 1 + 1 = n by omega] at hD'
    exact cont st' 1 F hl.2.2 h' hD' (leaf_reg hl (v := .lit 1) rfl) ((leaf_reg hl rfl).trans (pv_add (i := 0) (a := .var 18) (E := E) (p0 sp) (nv_lit 8) (by omega))) hr'

end

end

end ProverAsm.Whir.Rec.OpenFirst
