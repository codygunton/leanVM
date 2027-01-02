module

public import ProverAsm.Whir.Rec.OpenFirst.PathSib
public import ProverAsm.Whir.Rec.OpenFirst.PathPut
import all ProverAsm.Whir.Rec.OpenFirst.PathDrop
import all ProverAsm.Whir.Rec.OpenFirst.PathWalks
import ProverAsm.Commit.X64.Finish.Nodes
import ProverAsm.Whir.Rec.OpenFirst.Fill
import ProverAsm.Whir.Rec.OpenFirst.FillRow
import ProverAsm.Whir.Rec.OpenFirst.Groups
import ProverAsm.Whir.Rec.OpenFirst.LocalClimb
import ProverAsm.Whir.Rec.OpenFirst.RowCopy
import ProverX64V3Clmul.Whir.Open.HeapWalk.Block
import ProverAsm.Heavy

/-!
# The openings of level 0: the siblings of a level's known nodes become tokens (x86-64)

- `LevCx`: what stays over the nodes of a level. `nd` is the level's digests.
- `node_far` (4109 to 4049): the sibling is in the local tree. `node_new` (4074 to 4049): it is found in the tree or in the local tree, unless it is known.
- `level_sibs`: from 4053, the loop's head, to 4137.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding setAt setAt_ne digestBytes
open ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverAsm.Whir.Rec.Kit ProverX64V3Clmul.Whir.Open ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverX64V3Clmul.Whir.Open.GrowVecs (GrowVecsSpec)
open ProverX64V3Clmul.KeccakGkr.RowsSums
open LeanVM.Protocol.KeccakHash (digestBytes)
open LeanVM.Protocol

set_option linter.unusedSectionVars false

@[expose] public section

/-- The sibling of `x` in the local tree: group `j` is its group. -/
structure InLocal (P : PathN) (N : LevN) (mS : MachineData) (nd : Nat → Digest256) (y j : Nat) : Prop where
  lt : j < P.g
  eq : P.gs j = y / 2 ^ N.w
  idx : j * 2 ^ N.w + (N.lb + y % 2 ^ N.w) < P.fl
  at' : BytesAt mS.dmem (P.lp + BitVec.ofNat 64 (32 * (j * 2 ^ N.w + (N.lb + y % 2 ^ N.w)))) (digestBytes (nd y))

/-- **What stays over a level's nodes `ks`**: each node's sibling is in the tree, from the cut up, or in the local tree, below it. -/
structure LevCx (own1 : List (BitVec 64 × Nat)) (P : PathN) (N : LevN) (mS : MachineData) (ks : List Nat) (nd : Nat → Digest256) : Prop where
  K : N.K = ks.length
  pos : 0 < ks.length
  few : ks.length ≤ 1000
  cap : 8 * ks.length ≤ P.cS
  e : N.e = P.sp + BitVec.ofNat 64 (8 * ks.length)
  mono : ∀ i j, i < j → j < ks.length → ks.getD i 0 < ks.getD j 0
  lt : ∀ x ∈ ks, x < 2 ^ 40
  l : N.l < 64 ∧ P.c ≤ 8
  up : P.c ≤ N.l → ∃ cN, (P.np, cN) ∈ own1 ∧ 32 * P.nl ≤ cN ∧ P.nl ≤ 2 ^ 41 ∧ ∀ x ∈ ks, N.tb + (x ^^^ 1) < P.nl ∧ BytesAt mS.dmem (P.np + BitVec.ofNat 64 (32 * (N.tb + (x ^^^ 1)))) (digestBytes (nd (x ^^^ 1)))
  down : N.l < P.c → (N.w ≤ 8 ∧ N.ms = 2 ^ 64 - 2 ^ N.w ∧ 0 < P.g ∧ P.g ≤ 1000 ∧ P.fl ≤ 2 ^ 41) ∧ (∃ cL, (P.lp, cL) ∈ own1 ∧ 32 * P.fl ≤ cL) ∧ (∃ cG, (P.wp, cG) ∈ own1 ∧ 8 * P.g ≤ cG) ∧
    Has P.g P.gs P.wp mS ∧ (∀ i j, i < j → j < P.g → P.gs i < P.gs j) ∧ ∀ x ∈ ks, ∃ j, InLocal P N mS nd (x ^^^ 1) j

end

public section

/-- A shift left by a small number. -/
theorem nv_shlv [Host] {env : Env} {x y : NativeRustcX64.Sym} {m c : Nat} (hx : x.eval env = BitVec.ofNat 64 m) (hy : y.eval env = BitVec.ofNat 64 c) (hc : c < 64) :
    (NativeRustcX64.Sym.bin .shl .W64 x y).eval env = BitVec.ofNat 64 (m * 2 ^ c) := by
  refine Eq.trans ?_ (nv_shl hx (n := c) hc)
  show BinOp.apply .shl .W64 (x.eval env) (y.eval env) = BinOp.apply .shl .W64 (x.eval env) (BitVec.ofNat 64 c)
  rw [hy]

/-- The low `w` bits, by the code's mask. -/
theorem mask_eval [Host] {E : Env} {a b : NativeRustcX64.Sym} {x w : Nat} (ha : a.eval E = BitVec.ofNat 64 (2 ^ 64 - 2 ^ w)) (hb : b.eval E = BitVec.ofNat 64 x) (hw : w ≤ 8) (hx : x < 2 ^ 64) :
    (NativeRustcX64.Sym.bin .and .W64 (.un .not .W64 a) b).eval E = BitVec.ofNat 64 (x % 2 ^ w) := by
  show BinOp.apply .and .W64 (UnOp.apply .not .W64 (a.eval E)) (b.eval E) = _
  rw [ha, hb]
  have e : UnOp.apply .not .W64 (BitVec.ofNat 64 (2 ^ 64 - 2 ^ w)) = BitVec.ofNat 64 (2 ^ w - 1) := by interval_cases w <;> decide
  rw [e]
  have hp : 2 ^ w ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hw
  have h0 : 0 < 2 ^ w := Nat.two_pow_pos w
  have hm : x % 2 ^ w < 2 ^ w := Nat.mod_lt _ h0
  simp only [BinOp.apply, low_W64, ext_W64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, toNat_of (by omega), toNat_of hx, toNat_of (by omega), Nat.and_comm, Nat.and_two_pow_sub_one_eq_mod]

theorem xor_lt {x n : Nat} (h : x < 2 ^ n) (hn : 0 < n) : x ^^^ 1 < 2 ^ n := Nat.xor_lt_two_pow h (Nat.one_lt_two_pow (by omega))

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 mS : MachineData} {lines : Nat → BitVec 64 × Nat} {own1 : List (BitVec 64 × Nat)} {P : PathN} {N : LevN} {tp v : BitVec 64} {tc : Nat} {ts : List (BitVec 64 × List UInt8)} {ks : List Nat}
  {nd : Nat → Digest256} {k x b : Nat} {s0 st : MachineState} {Z : MachineState → Prop}
variable (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hp : Placed recCode k) (hSr0 : Sr + (recFrame + 16) ≤ S) (hmal : MallocSpec rt Sr) (hg : GrowVecsSpec rt Sr)
  (C : LevCx own1 P N mS ks nd)
include H hAr hp hSr0 hmal hg C

local notation "Sib'" => SibAt rt S σ T pool wp tb cell sc blocks ps m0 lines own1 P mS N ks
local notation "Go" => Eventually (step1 Host.exe)

/-- The end of a node's step, 4049: its sibling's digest is a token, unless the sibling is known. -/
abbrev NodeEnd (Q : RtState → BitVec 64 → Nat → List (BitVec 64 × List UInt8) → MachineData → Prop) (k : Nat) (P : PathN) (N : LevN) (m0 : MachineData) (v : BitVec 64) (new : List (List UInt8)) (ts : List (BitVec 64 × List UInt8)) (s0 : MachineState)
    (G : MachineState → Prop) : Prop :=
  ∀ st' σ2 tp' tc' ts', st'.pc = Host.addrOf (k + 4049) → Q σ2 tp' tc' ts' st'.data → SibRegs m0 P N v st'.data → ts'.map (·.2) = ts.map (·.2) ++ new → Reaches s0 st' → G st'

/-- From 4120 the digest `xs` of a node becomes a token. -/
theorem node_put {xs : List UInt8} {bp : BitVec 64} {bc y : Nat} (h : Sib' σ' tp tc ts st.data) (h0 : 0 < ts.length) (ht : ts.length ≤ 2 ^ 30) (hs : (bp, bc) ∈ own1) (hy : 32 * (y + 1) ≤ bc) (hxl : xs.length = 32)
    (hx : BytesAt mS.dmem (bp + BitVec.ofNat 64 (32 * y)) xs) (hpc : st.pc = Host.addrOf (k + 4120)) (hbp : reg st.data .rbp = P.sp) (h15 : reg st.data .r15 = v) (hbx : reg st.data .rbx = BitVec.ofNat 64 y)
    (h12 : reg st.data .r12 = bp) (hr : Reaches s0 st) (stop : ∀ st', StageStop (recStage k) s0 st' → Z st') (cont : NodeEnd (fun σ2 tp' tc' ts' m ↦ Sib' σ2 tp' tc' ts' m) k P N m0 v [xs] ts s0 (Go Z)) : Go Z st := by
  have hx1 : BytesAt st.data.dmem (bp + BitVec.ofNat 64 (32 * y)) xs := fun i hi ↦ by
    have hi' : i < 32 := hxl ▸ hi
    have hq : InRange bp bc (bp + BitVec.ofNat 64 (32 * y) + BitVec.ofNat 64 i) := by rw [HeapWalk.shift_add]; exact inRange_lt' (by omega)
    rw [← hx i hi]
    exact h.path.same (bp, bc) (List.mem_cons_of_mem _ hs) _ hq
  refine path_put H hAr hp hSr0 hmal hg h.path C.cap h0 ht hs hy hxl hx1 (h.lev (96, N.K) (by simp [LevN.words])) (h.lev (560, N.e.toNat) (by simp [LevN.words])) hpc hbp h15 hbx h12 hr stop
    fun st' σ2 tp' tc' b hpc' h' hf a1 a2 a3 a4 a5 a6 hr' ↦ ?_
  exact cont st' σ2 tp' tc' _ hpc' ⟨h', SibAt.lev_keep h.lev hf (by decide)⟩ ⟨a1, a3, a5, a2, a4, a6⟩ (by simp) hr'

/-- **The sibling in the local tree.** RCX is its group's place. -/
theorem node_far {y : Nat} (hyl : y < 2 ^ 41) (hl : N.l < P.c) (hj : ∃ j, InLocal P N mS nd y j) (h : Sib' σ' tp tc ts st.data) (h0 : 0 < ts.length) (ht : ts.length ≤ 2 ^ 30)
    (hpc : st.pc = Host.addrOf (k + 4109)) (hg' : GrRegs P N v y (y / 2 ^ N.w) st.data) (hb : b < P.g) (hu : ∀ j < P.g, P.gs j = y / 2 ^ N.w → j = b) (hcx : reg st.data .rcx = BitVec.ofNat 64 b)
    (hr : Reaches s0 st) (stop : ∀ st', StageStop (recStage k) s0 st' → Z st') (cont : NodeEnd (fun σ2 tp' tc' ts' m ↦ Sib' σ2 tp' tc' ts' m) k P N m0 v [digestBytes (nd y)] ts s0 (Go Z)) : Go Z st := by
  have hfr : recFrame = 7816 := rfl
  have hS : recFrame + 8 ≤ S := by omega
  obtain ⟨⟨d1, d2, d3, d4, d5⟩, ⟨cL, l1, l2⟩, ⟨cG, g1, g2⟩, hgs, mono, -⟩ := C.down hl
  obtain ⟨j, J⟩ := hj
  obtain rfl := hu j J.lt J.eq
  obtain ⟨-, -, m3, -⟩ := h.path.mem
  have m2 := m3 _ g1
  have hk := h.path.kept
  have hn : Has P.g P.gs P.wp st.data := hgs.same fun i hi ↦ h.path.same _ (List.mem_cons_of_mem _ g1) _ (inRange_lt (by show i < cG; omega))
  obtain ⟨hE, hO⟩ := one_part H hk m2 (o := j) (c := 1) (by omega) (by decide)
  obtain ⟨w1, lg⟩ := num_word hk m2 g2 hn (j := j) hb (o := j) (i := 0) rfl
  let es : List (BitVec 64 × Nat) := [(P.wp + BitVec.ofNat 64 (8 * j), 8 * 1)]
  let rs : List (BitVec 64) := [P.sp, 0, 0, v, 0, BitVec.ofNat 64 y, BitVec.ofNat 64 j, 0, BitVec.ofNat 64 (y / 2 ^ N.w), P.wp, BitVec.ofNat 64 N.w]
  let ws : List (BitVec 64) := [BitVec.ofNat 64 (P.gs j)]
  have hA : Mid8At m0 es p4109 (mg m0 st.data es rs ws) := rfl
  let E := p4109.envAt k (mg m0 st.data es rs ws) st.data
  have b1 : E.base 1 = P.wp + BitVec.ofNat 64 (8 * j) := base8' (i := 0) hA rfl
  have gv : ∀ {o x : Nat}, FrWord m0 o x st.data → (NativeRustcX64.Sym.var (1000 + o)).eval E = BitVec.ofNat 64 x := fun {o x} h ↦ gfv.trans (by rw [show fv m0 st.data o = x from h.2])
  have f176 := gv (h.lev (176, N.ms) (by simp [LevN.words]))
  have f128 := gv (h.lev (128, N.lb) (by simp [LevN.words]))
  have f120 := gv (h.path.word (P := P) 2 rfl)
  have f168 : (NativeRustcX64.Sym.var (1000 + 168)).eval E = P.lp := (gv (h.path.word (P := P) 3 rfl)).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  rw [d2] at f176
  have v24 : (NativeRustcX64.Sym.var 24).eval E = BitVec.ofNat 64 j := rfl
  have hle : y / 2 ^ N.w ≤ y := Nat.div_le_self _ _
  have q := nv_eq (a := .var 40) (b := .var 26) (E := E) (x := P.gs j) (y := y / 2 ^ N.w) rfl rfl lg (by omega)
  have ix := nv_add (nv_shlv v24 (y := .var 28) (c := N.w) rfl (by omega)) (nv_add f128 (mask_eval (b := .var 23) (x := y) f176 rfl d1 (by omega)))
  have hix := J.idx
  have q2 := nv_lt ix f120 (by omega) (by omega)
  have al1 : (pw (.var 27) (.var 24)).eval E = E.base 1 + BitVec.ofInt 64 0 := by
    rw [b1]
    exact (pv_add (i := 0) (a := .var 27) (E := E) (p0 P.wp) (nv_mul v24 8) (n := 8 * j) (by omega)).trans (at0 _)
  refine mid_walk8 H hAr (Mid.start (L := []) (R := []) hk) hS hp q4109 hA hE hO hpc (us := [176, 128, 120, 168]) (os := []) rfl rfl (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl
    ⟨hg'.1, hg'.2.1, hg'.2.2.1, hcx, hg'.2.2.2.1, hg'.2.2.2.2.1, hg'.2.2.2.2.2, trivial⟩ ⟨⟨rfl, b1.symm ▸ w1⟩, trivial⟩ ⟨al1, trivial⟩ trivial ⟨trivial, trivial, trivial, trivial⟩ hr
    ⟨fun st' hl _ ↦ absurd J.eq (isN q hl.2.1.1), fun st' hl _ ↦ absurd hix (isN q2 hl.2.1.1), fun st' hl hr' ↦ ?_, trivial⟩
  obtain ⟨h', -⟩ := SibAt.leaf H hAr hS h C.cap hA hE hO hl rfl rfl rfl
  exact node_put H hAr hp hSr0 hmal hg C h' h0 ht l1 (by omega) (ProverAsm.Commit.X64.Finish.length_digestBytes _) J.at' hl.2.2 (leaf_reg hl (v := .var 18) rfl) (leaf_reg hl (v := .var 21) rfl) ((leaf_reg hl rfl).trans ix)
    ((leaf_reg hl (v := .var (1000 + 168)) rfl).trans f168) hr' stop cont

/-- **The sibling of node `x`**, after the search among the known nodes, that ended at `b`. -/
theorem node_new (hx : x ∈ ks) (h : Sib' σ' tp tc ts st.data) (h0 : 0 < ts.length) (ht : ts.length ≤ 2 ^ 30) (hpc : st.pc = Host.addrOf (k + 4074)) (hg' : SibRegs m0 P N v st.data) (hb : b < ks.length)
    (hu : ∀ j < ks.length, ks.getD j 0 = x ^^^ 1 → j = b) (hbx : reg st.data .rbx = BitVec.ofNat 64 (x ^^^ 1)) (hcx : reg st.data .rcx = BitVec.ofNat 64 b) (hr : Reaches s0 st)
    (stop : ∀ st', StageStop (recStage k) s0 st' → Z st') (cont : NodeEnd (fun σ2 tp' tc' ts' m ↦ Sib' σ2 tp' tc' ts' m) k P N m0 v (if x ^^^ 1 ∈ ks then [] else [digestBytes (nd (x ^^^ 1))]) ts s0 (Go Z)) : Go Z st := by
  have hfr : recFrame = 7816 := rfl
  have hS : recFrame + 8 ≤ S := by omega
  have hyl : x ^^^ 1 < 2 ^ 41 := Nat.lt_trans (xor_lt (C.lt x hx) (by decide)) (by decide)
  have hfew := C.few
  have hl8 := C.l
  obtain ⟨-, m2, -, -⟩ := h.path.mem
  have hk := h.path.kept
  obtain ⟨hE, hO⟩ := one_part H hk m2 (o := b) (c := 1) (by have := C.cap; omega) (by decide)
  obtain ⟨w1, lg⟩ := num_word hk m2 C.cap h.path.nums (j := b) hb (o := b) (i := 0) rfl
  let es : List (BitVec 64 × Nat) := [(P.sp + BitVec.ofNat 64 (8 * b), 8 * 1)]
  let rs : List (BitVec 64) := [P.sp, BitVec.ofNat 64 N.K, BitVec.ofNat 64 P.c, v, N.e, BitVec.ofNat 64 (x ^^^ 1), BitVec.ofNat 64 b]
  let ws : List (BitVec 64) := [BitVec.ofNat 64 (ks.getD b 0)]
  have hA : Mid8At m0 es p4074 (mg m0 st.data es rs ws) := rfl
  let E := p4074.envAt k (mg m0 st.data es rs ws) st.data
  have b1 : E.base 1 = P.sp + BitVec.ofNat 64 (8 * b) := base8' (i := 0) hA rfl
  have gv : ∀ {o x : Nat}, FrWord m0 o x st.data → (NativeRustcX64.Sym.var (1000 + o)).eval E = BitVec.ofNat 64 x := fun {o x} h ↦ gfv.trans (by rw [show fv m0 st.data o = x from h.2])
  have f16 := gv (h.lev (16, N.l) (by simp [LevN.words]))
  have f40 := gv (h.lev (40, N.w) (by simp [LevN.words]))
  have f224 := gv (h.lev (224, N.tb) (by simp [LevN.words]))
  have f216 := gv (h.path.word (P := P) 7 rfl)
  have f248 := gv (h.path.word (P := P) 8 rfl)
  have f200 : (NativeRustcX64.Sym.var (1000 + 200)).eval E = P.wp := (gv (h.path.word (P := P) 5 rfl)).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have f208 : (NativeRustcX64.Sym.var (1000 + 208)).eval E = P.np := (gv (h.path.word (P := P) 6 rfl)).trans (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
  have v23 : (NativeRustcX64.Sym.var 23).eval E = BitVec.ofNat 64 (x ^^^ 1) := rfl
  have v20 : (NativeRustcX64.Sym.var 20).eval E = BitVec.ofNat 64 P.c := rfl
  have q := nv_eq (a := .var 40) (b := .var 23) (E := E) (x := ks.getD b 0) (y := x ^^^ 1) rfl rfl lg (by omega)
  have mem : x ^^^ 1 ∈ ks ↔ ks.getD b 0 = x ^^^ 1 := by
    constructor
    · intro hm
      obtain ⟨j, hj, e⟩ := List.getElem_of_mem hm
      have e' : ks.getD j 0 = x ^^^ 1 := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact e
      exact hu j hj e' ▸ e'
    · intro e
      rw [← e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb]
      exact List.getElem_mem hb
  have ql : ∀ {c : Bool}, (SBool.or (.cmp .ult .W64 (.var 20) (.var (1000 + 16))) (.cmp .eq .W64 (.var 20) (.var (1000 + 16)))).eval E = c → (c = true ↔ P.c ≤ N.l) := fun {c} hc ↦ by
    rw [← hc]
    show (SBool.eval E _ || SBool.eval E _) = true ↔ _
    rw [nv_lt v20 f16 (by omega) (by omega), nv_eq v20 f16 (by omega) (by omega)]
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    omega
  have al1 : (pw (.var 18) (.var 24)).eval E = E.base 1 + BitVec.ofInt 64 0 := by
    rw [b1]
    exact (pw_eval (E := E) (sp := P.sp) (x := b) rfl rfl).trans (at0 _)
  have ix := nv_add f224 v23
  refine mid_walk8 H hAr (Mid.start (L := []) (R := []) hk) hS hp q4074 hA hE hO hpc (us := [16, 40, 248, 200, 224, 216, 208]) (os := []) rfl rfl (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl
    ⟨hg'.rbp, hg'.r8, hg'.r10, hg'.r15, hg'.r9, hbx, hcx, trivial⟩ ⟨⟨rfl, b1.symm ▸ w1⟩, trivial⟩ ⟨al1, trivial⟩ trivial ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩ hr
    ⟨fun st' hl hr' ↦ ?_, fun st' hl _ ↦ ?_, fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, fun st' hl _ ↦ ?_, fun st' hl hr' ↦ ?_, trivial⟩
  · obtain ⟨h', -⟩ := SibAt.leaf H hAr hS h C.cap hA hE hO hl rfl rfl rfl
    have hc := isT q hl.2.1.1
    exact cont st' σ' tp tc ts hl.2.2 h' ⟨leaf_reg hl (v := .var 18) rfl, leaf_reg hl (v := .var 19) rfl, leaf_reg hl (v := .var 20) rfl, leaf_reg hl (v := .var 21) rfl, leaf_reg hl (v := .var 22) rfl, (leaf_reg hl (v := .reg .rsi) rfl).trans hg'.rsi⟩
      (by rw [ite_eq_left (mem.mpr hc), List.append_nil]) hr'
  · obtain ⟨cN, n1, n2, n3, n4⟩ := C.up ((ql hl.2.1.2.1).mp rfl)
    have := (n4 x hx).1
    exact absurd this (isN (nv_lt ix f216 (by omega) (by omega)) hl.2.1.1)
  · obtain ⟨h', -⟩ := SibAt.leaf H hAr hS h C.cap hA hE hO hl rfl rfl rfl
    have hc := isF q hl.2.1.2.2.1
    rw [ite_eq_right fun e ↦ hc (mem.mp e)] at cont
    obtain ⟨cN, n1, n2, n3, n4⟩ := C.up ((ql hl.2.1.2.1).mp rfl)
    have n5 := n4 x hx
    exact node_put H hAr hp hSr0 hmal hg C h' h0 ht n1 (by omega) (ProverAsm.Commit.X64.Finish.length_digestBytes _) n5.2 hl.2.2 (leaf_reg hl (v := .var 18) rfl) (leaf_reg hl (v := .var 21) rfl) ((leaf_reg hl rfl).trans ix)
      ((leaf_reg hl (v := .var (1000 + 208)) rfl).trans f208) hr' stop cont
  all_goals have hlc : N.l < P.c := Nat.lt_of_not_le fun e ↦ by first | exact absurd ((ql hl.2.1.2.1).mpr e) (by decide) | exact absurd ((ql hl.2.1.2.2.1).mpr e) (by decide)
  all_goals obtain ⟨⟨d1, d2, d3, d4, d5⟩, ⟨cL, l1, l2⟩, ⟨cG, g1, g2⟩, hgs, mono, loc⟩ := C.down hlc
  all_goals have q1 := nv_eq f248 (b := .lit 1) (y := 1) rfl (by omega) (by decide)
  · obtain ⟨h', -⟩ := SibAt.leaf H hAr hS h C.cap hA hE hO hl rfl rfl rfl
    have hc := isF q hl.2.1.2.2.1
    rw [ite_eq_right fun e ↦ hc (mem.mp e)] at cont
    have h1 := isT q1 hl.2.1.1
    have sh := nv_shrc v23 (by omega) f40 (by omega)
    exact node_far H hAr hp hSr0 hmal hg C hyl hlc (loc x hx) h' h0 ht hl.2.2
      ⟨leaf_reg hl (v := .var 18) rfl, leaf_reg hl (v := .var 21) rfl, leaf_reg hl (v := .var 23) rfl, (leaf_reg hl rfl).trans sh, (leaf_reg hl (v := .var (1000 + 200)) rfl).trans f200, (leaf_reg hl (v := .var (1000 + 40)) rfl).trans f40⟩
      (b := 0) d3 (fun j hj _ ↦ by omega) (leaf_reg hl (v := .lit 0) rfl) hr' stop cont
  · exact absurd (isT (nv_eq (nv_self f248) (b := .lit 0) (y := 0) rfl (by omega) (by decide)) hl.2.1.1) (by omega)
  · obtain ⟨h', -⟩ := SibAt.leaf H hAr hS h C.cap hA hE hO hl rfl rfl rfl
    have hc := isF q hl.2.1.2.2.2.1
    rw [ite_eq_right fun e ↦ hc (mem.mp e)] at cont
    have h1 := isF q1 hl.2.1.2.1
    have sh := nv_shrc v23 (by omega) f40 (by omega)
    have hle : (x ^^^ 1) / 2 ^ N.w ≤ x ^^^ 1 := Nat.div_le_self _ _
    exact find_group H hAr hS hp (by omega) C.cap g1 g2 hgs mono (gr := (x ^^^ 1) / 2 ^ N.w) (by omega)
      (fun st2 b2 hpc2 h2 hg2 hb2 hu2 hcx2 hr2 ↦ node_far H hAr hp hSr0 hmal hg C hyl hlc (loc x hx) h2 h0 ht hpc2 hg2 hb2 hu2 hcx2 hr2 stop cont) P.g 0 (by omega) (by omega) (fun j hj _ ↦ by omega) st' hl.2.2 h'
      ⟨leaf_reg hl (v := .var 18) rfl, leaf_reg hl (v := .var 21) rfl, leaf_reg hl (v := .var 23) rfl, (leaf_reg hl rfl).trans sh, (leaf_reg hl (v := .var (1000 + 200)) rfl).trans f200, (leaf_reg hl (v := .var (1000 + 40)) rfl).trans f40⟩
      (leaf_reg hl (v := .lit 0) rfl) ((leaf_reg hl (v := .var (1000 + 248)) rfl).trans f248) hr'

/-- **The siblings of a level's nodes**: from node `i` on. `T0` are the tokens before the level. -/
theorem sibs_from {T0 : List (List UInt8)} (h0 : 0 < T0.length) (ht : T0.length ≤ 2 ^ 29) (stop : ∀ st', StageStop (recStage k) s0 st' → Z st')
    (cont : ∀ st' σ2 tp' tc' ts', st'.pc = Host.addrOf (k + 4137) → Sib' σ2 tp' tc' ts' st'.data → SibRegs m0 P N N.e st'.data → ts'.map (·.2) = T0 ++ sibToks nd ks ks.length → Reaches s0 st' → Go Z st') :
    ∀ (n i : Nat), i + n + 1 = ks.length → ∀ st σ' tp tc ts, st.pc = Host.addrOf (k + 4053) → Sib' σ' tp tc ts st.data → SibRegs m0 P N (P.sp + BitVec.ofNat 64 (8 * i)) st.data → ts.map (·.2) = T0 ++ sibToks nd ks i → Reaches s0 st → Go Z st := by
  have hfr : recFrame = 7816 := rfl
  have hS : recFrame + 8 ≤ S := by omega
  have hfew := C.few
  have hcap := C.cap
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro i hi st σ' tp tc ts hpc h hg' hts hr
  have hil : i < ks.length := by omega
  have hxe : ks.getD i 0 = ks[i] := by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil]; rfl
  have hx : ks.getD i 0 ∈ ks := hxe ▸ List.getElem_mem hil
  have hsn := sibToks_succ nd ks hil
  rw [← hxe] at hsn
  have hlen : ts.length = T0.length + (sibToks nd ks i).length := by
    have := congrArg List.length hts
    rwa [List.length_map, List.length_append] at this
  have hsl : (sibToks nd ks i).length ≤ ks.length := by
    unfold sibToks
    rw [List.length_map]
    exact Nat.le_trans (List.length_filter_le _ _) (by rw [List.length_take]; omega)
  obtain ⟨-, m2, -, -⟩ := h.path.mem
  have hk := h.path.kept
  have hsp : P.sp.toNat + P.cS < 2 ^ 64 := (hk.la.2.2 _ (hk.own.live _ m2)).2.2.2.2.2
  obtain ⟨hE, hO⟩ := one_part H hk m2 (o := i) (c := 1) (by omega) (by decide)
  obtain ⟨w1, lg⟩ := num_word hk m2 C.cap h.path.nums (j := i) hil (o := i) (i := 0) rfl
  -- The end of a node's step.
  have next : NodeEnd (fun σ2 tp' tc' ts' m ↦ Sib' σ2 tp' tc' ts' m) k P N m0 (P.sp + BitVec.ofNat 64 (8 * i)) (if ks.getD i 0 ^^^ 1 ∈ ks then [] else [digestBytes (nd (ks.getD i 0 ^^^ 1))]) ts s0 (Go Z) :=
    fun st2 σ2 tp2 tc2 ts2 hpc2 h2 hg2 hts2 hr2 ↦ by
    have hts3 : ts2.map (·.2) = T0 ++ sibToks nd ks (i + 1) := by rw [hts2, hts, hsn, List.append_assoc]
    let rs : List (BitVec 64) := [P.sp, BitVec.ofNat 64 N.K, BitVec.ofNat 64 P.c, P.sp + BitVec.ofNat 64 (8 * i), N.e]
    have hA : Mid8At m0 [] p4049 (mg m0 st2.data [] rs []) := rfl
    let E := p4049.envAt k (mg m0 st2.data [] rs []) st2.data
    have v8 : (NativeRustcX64.Sym.bin .add .W64 (.lit 8) (.var 21)).eval E = P.sp + BitVec.ofNat 64 (8 * (i + 1)) := pv_add' (i := 8) (j := 8 * i) (a := .lit 8) (b := .var 21) (E := E) rfl rfl (by omega)
    have v22 : (NativeRustcX64.Sym.var 22).eval E = P.sp + BitVec.ofNat 64 (8 * ks.length) := C.e
    have at1 : ∀ n, n ≤ ks.length → (P.sp + BitVec.ofNat 64 (8 * n)).toNat = P.sp.toNat + 8 * n := fun n hn ↦ by rw [BitVec.toNat_add, toNat_of (by omega), Nat.mod_eq_of_lt (by omega)]
    have q : (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 8) (.var 21)) (.var 22)).eval E = decide (i + 1 = ks.length) := by
      have e1 : P.sp + BitVec.ofNat 64 (8 * (i + 1)) = BitVec.ofNat 64 (P.sp.toNat + 8 * (i + 1)) := BitVec.eq_of_toNat_eq (by rw [at1 _ hil, toNat_of (by omega)])
      have e2 : P.sp + BitVec.ofNat 64 (8 * ks.length) = BitVec.ofNat 64 (P.sp.toNat + 8 * ks.length) := BitVec.eq_of_toNat_eq (by rw [at1 _ (Nat.le_refl _), toNat_of (by omega)])
      rw [nv_eq (v8.trans e1) (v22.trans e2) (by omega) (by omega), decide_eq_decide]
      omega
    refine mid_walk8 H hAr (Mid.start (L := []) (R := []) h2.path.kept) hS hp q4049 hA extra_nil .nil hpc2 (us := []) (os := []) rfl rfl rfl rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨hg2.rbp, hg2.r8, hg2.r10, hg2.r15, hg2.r9, trivial⟩
      trivial trivial trivial ⟨trivial, trivial, trivial⟩ hr2 ⟨fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, trivial⟩
    all_goals
      obtain ⟨h', -⟩ := SibAt.leaf H hAr hS h2 C.cap hA extra_nil .nil hl rfl rfl rfl
      have g' : SibRegs m0 P N (P.sp + BitVec.ofNat 64 (8 * (i + 1))) st'.data := ⟨leaf_reg hl (v := .var 18) rfl, leaf_reg hl (v := .var 19) rfl, leaf_reg hl (v := .var 20) rfl, (leaf_reg hl rfl).trans v8, leaf_reg hl (v := .var 22) rfl, (leaf_reg hl (v := .reg .rsi) rfl).trans hg2.rsi⟩
    · have hc := isT q hl.2.1.1
      rw [hc] at g' hts3
      rw [← C.e] at g'
      exact cont st' σ2 tp2 tc2 ts2 hl.2.2 h' g' hts3 hr'
    · have hc := isF q hl.2.1.1
      exact ih (n - 1) (by omega) (i + 1) (by omega) st' σ2 tp2 tc2 ts2 hl.2.2 h' g' hts3 hr'
  let es : List (BitVec 64 × Nat) := [(P.sp + BitVec.ofNat 64 (8 * i), 8 * 1)]
  let rs : List (BitVec 64) := [P.sp, BitVec.ofNat 64 N.K, BitVec.ofNat 64 P.c, P.sp + BitVec.ofNat 64 (8 * i), N.e]
  let ws : List (BitVec 64) := [BitVec.ofNat 64 (ks.getD i 0)]
  have hA : Mid8At m0 es p4053 (mg m0 st.data es rs ws) := rfl
  let E := p4053.envAt k (mg m0 st.data es rs ws) st.data
  have b1 : E.base 1 = P.sp + BitVec.ofNat 64 (8 * i) := base8' (i := 0) hA rfl
  have hKe := C.K
  have v19 : (NativeRustcX64.Sym.var 19).eval E = BitVec.ofNat 64 N.K := rfl
  have q := nv_eq v19 (b := .lit 1) (y := 1) rfl (by omega) (by decide)
  have hxl := C.lt _ hx
  have hyl : ks.getD i 0 ^^^ 1 < 2 ^ 64 := Nat.lt_trans (xor_lt hxl (by decide)) (by decide)
  have vx : (NativeRustcX64.Sym.bin .xor .W64 (.var 40) (.lit 1)).eval E = BitVec.ofNat 64 (ks.getD i 0 ^^^ 1) := by
    show BinOp.apply .xor .W64 (BitVec.ofNat 64 (ks.getD i 0)) (BitVec.ofNat 64 1) = _
    simp only [BinOp.apply, low_W64, ext_W64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_xor, toNat_of lg, toNat_of (by decide), toNat_of hyl]
  have al1 : (NativeRustcX64.Sym.var 21).eval E = E.base 1 + BitVec.ofInt 64 0 := by
    rw [b1]
    exact at0 _
  refine mid_walk8 H hAr (Mid.start (L := []) (R := []) hk) hS hp q4053 hA hE hO hpc (us := []) (os := []) rfl rfl rfl rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl ⟨hg'.rbp, hg'.r8, hg'.r10, hg'.r15, hg'.r9, trivial⟩
    ⟨⟨rfl, b1.symm ▸ w1⟩, trivial⟩ ⟨al1, trivial⟩ trivial ⟨trivial, trivial, trivial⟩ hr ⟨fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, trivial⟩
  all_goals
    obtain ⟨h', -⟩ := SibAt.leaf H hAr hS h C.cap hA hE hO hl rfl rfl rfl
    have g' : SibRegs m0 P N (P.sp + BitVec.ofNat 64 (8 * i)) st'.data := ⟨leaf_reg hl (v := .var 18) rfl, leaf_reg hl (v := .var 19) rfl, leaf_reg hl (v := .var 20) rfl, leaf_reg hl (v := .var 21) rfl, leaf_reg hl (v := .var 22) rfl, (leaf_reg hl (v := .reg .rsi) rfl).trans hg'.rsi⟩
  · have hc := isN q hl.2.1.1
    exact find_node H hAr hS hp hKe (by omega) C.cap C.mono hyl
      (fun st2 b2 hpc2 h2 hg2 hb2 hu2 hbx2 hcx2 hr2 ↦ node_new H hAr hp hSr0 hmal hg C hx h2 (by omega) (by omega) hpc2 hg2 hb2 hu2 hbx2 hcx2 hr2 stop next) ks.length 0 (by omega) (by omega) (fun j hj _ ↦ by omega) st' hl.2.2 h' g'
      ((leaf_reg hl rfl).trans vx) (leaf_reg hl (v := .lit 0) rfl) ((leaf_reg hl (v := .var 19) rfl).trans (v19.trans (by rw [hKe]))) hr'
  · have hc := isNN q hl.2.1.1
    exact node_new H hAr hp hSr0 hmal hg C hx h' (b := 0) (by omega) (by omega) hl.2.2 g' C.pos (fun j hj _ ↦ by omega) ((leaf_reg hl rfl).trans vx) (leaf_reg hl (v := .lit 0) rfl) hr' stop next

end

end

#guard_axioms sibs_from

end ProverAsm.Whir.Rec.OpenFirst
