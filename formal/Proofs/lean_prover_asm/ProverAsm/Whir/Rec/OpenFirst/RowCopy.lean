module

public import ProverAsm.Whir.Rec.OpenFirst.Mid8
public import ProverAsm.Whir.Rec.Kit.Stage
public import ProverX64V3Clmul.Whir.Open.HeapWalk.Steps
import all ProverAsm.Whir.Rec.OpenFirst.RowWalks
import ProverAsm.Whir.Rec.OpenFirst.Fill
import ProverAsm.Whir.Rec.OpenFirst.FillRow
import ProverX64V3Clmul.Whir.Open.HeapWalk.Block
import ProverAsm.Heavy

/-!
# The openings of level 0: a row's lanes are copied (x86-64)

Directives 3894 to 3970, for one opened leaf: the `n` lanes of its row, the last `n` of its `w` words, go to a new block.

- `CopyCx`: what the copy reads, said of the state at its start. `CopyAt`: `j` words are copied.
- `copy_sixteen`, `copy_four`, `copy_ones`, `copy_tail`: the four loops. `copy_rest`: from 3933, behind the vector loops, to the end, directive 3807.
-/

namespace ProverAsm.Whir.Rec.OpenFirst

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut ProverAsm.Contract.Whir
open ProverAsm.Statement.Whir (proverStateBytes)
open ProverAsm.Whir.Rec.Kit ProverX64V3Clmul.Whir.Open ProverX64V3Clmul.Whir.Open.HeapWalk
open ProverX64V3Clmul.KeccakGkr.RowsSums

set_option linter.unusedSectionVars false

@[expose] public section

/-- **What the copy reads**, at its start: the rows `G` at `rp`, of which row `e` has its lanes from word `z` on, and the new block `b`. -/
structure CopyCx (ps : BitVec 64) (m0 mB : MachineData) (own R : List (BitVec 64 × Nat)) (rp b : BitVec 64) (rc : Nat) (G : Nat → Nat) (z n w e : Nat) : Prop where
  bG : (rp, rc) ∈ R ∧ 8 * (z + n) ≤ rc
  bN : (b, 8 * n) ∈ own ∧ (b, 8 * n) ∉ (ps, proverStateBytes) :: R
  hR : ∀ x ∈ R, x ∈ own
  hG : Has (z + n) G rp mB
  sizes : 1 ≤ n ∧ n ≤ 64 ∧ z + n ≤ 2 ^ 34
  row : z + n = w * (e + 1)
  f16 : fv m0 mB 16 = w
  f368 : fv m0 mB 368 = n
  f528 : BitVec.ofNat 64 (fv m0 mB 528) = rp + BitVec.ofNat 64 24
  f672 : fv m0 mB 672 = n % 4
  f2024 : fv m0 mB 2024 = 8 * (n / 16 * 16)
  f2032 : fv m0 mB 2032 = 8 * (n / 4 * 4)
  f2600 : fv m0 mB 2600 = n / 4 * 4
  f2608 : BitVec.ofNat 64 (fv m0 mB 2608) = 0 - BitVec.ofNat 64 n

/-- **A cut of the copy**: `j` words are copied. `v` are the registers that stay: R10, R11, R13, RBP, RBX. -/
structure CopyAt [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks : List (BitVec 64 × Nat)) (ps : BitVec 64) (m0 : MachineData) (σ' : RtState)
    (lines : Nat → BitVec 64 × Nat) (own R : List (BitVec 64 × Nat)) (mB : MachineData) (b : BitVec 64) (G : Nat → Nat) (z n e : Nat) (v : Fin 5 → BitVec 64) (j : Nat) (m : MachineData) : Prop where
  mid : Mid rt S σ T pool wp tb cell sc blocks ps m0 σ' lines own mB [] ((ps, proverStateBytes) :: R) recFrame m
  rax : reg m .rax = b
  r10 : reg m .r10 = v 0
  r11 : reg m .r11 = v 1
  r13 : reg m .r13 = v 2
  rbp : reg m .rbp = v 3
  rbx : reg m .rbx = v 4
  r12 : reg m .r12 = BitVec.ofNat 64 e
  out : Has j (fun t ↦ G (z + t)) b m
  le : j ≤ n

/-- The regions of a turn: the words from `j` on, in the rows and in the block. -/
def copyEs (rp b : BitVec 64) (z j c : Nat) : List (BitVec 64 × Nat) := [(rp + BitVec.ofNat 64 (8 * (z + j)), 8 * c), (b + BitVec.ofNat 64 (8 * j), 8 * c)]

/-- The end of a copy: the continuation that each part takes. -/
abbrev CopyEnd [Host] (P : Nat → MachineData → Prop) (k n d : Nat) (s0 : MachineState) (Q : MachineState → Prop) : Prop :=
  ∀ st', st'.pc = Host.addrOf (k + 3807) → P n st'.data → reg st'.data .rdx = BitVec.ofNat 64 (8 * n) → reg st'.data .rdi = BitVec.ofNat 64 d → Reaches s0 st' → Q st'

end

public section

theorem byte12 : ∀ n < 65, CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (BitVec.ofNat 64 n) (BitVec.ofNat 64 12)) (BitVec.ofNat 64 0) = decide (n % 16 < 4) := by decide +kernel

theorem byte3 : ∀ n < 65, CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (UnOp.apply (.bytes 0 1) .W64 (BitVec.ofNat 64 n)) (BitVec.ofNat 64 3)) (BitVec.ofNat 64 0) = decide (n % 4 = 0) := by decide +kernel

theorem back_ring (p x y : BitVec 64) : p + (x + 24#64 + y * 8#64) + (0 - y) * 8#64 = p + x + 24#64 := by
  have : (0 - y) * 8#64 = 0 - y * 8#64 := by simp
  rw [this]
  generalize y * 8#64 = t
  bv_omega

/-- An index counted back from the row's end. -/
theorem back_alias (p x y : BitVec 64) {i j d : Nat} (hx : x = p + BitVec.ofNat 64 i) (hy : y = 0 - BitVec.ofNat 64 j) (h : i = d + 24 + 8 * j) : x + y * 8#64 = p + BitVec.ofNat 64 d + 24#64 := by
  have e : BitVec.ofNat 64 i = BitVec.ofNat 64 d + 24#64 + BitVec.ofNat 64 j * 8#64 := by
    rw [h, BitVec.ofNat_add, BitVec.ofNat_add, Nat.mul_comm, BitVec.ofNat_mul]
  rw [hx, hy, e]
  exact back_ring _ _ _

/-- The test for four words or more that are left, `d` of them. -/
theorem left4 : ∀ d < 65, 0 < d → (!CmpOp.apply .ult .W64 (0 - BitVec.ofNat 64 d) (BitVec.ofNat 64 18446744073709551612) && !CmpOp.apply .eq .W64 (0 - BitVec.ofNat 64 d) (BitVec.ofNat 64 18446744073709551612)) = decide (d < 4) := by
  decide +kernel

theorem back_sub {j n : Nat} (h : j ≤ n) : BitVec.ofNat 64 j - BitVec.ofNat 64 n = 0 - BitVec.ofNat 64 (n - j) := by
  conv_lhs => rw [show n = (n - j) + j by omega, BitVec.ofNat_add]
  generalize BitVec.ofNat 64 (n - j) = x
  generalize BitVec.ofNat 64 j = y
  bv_omega

/-- The test for four words or more that are left, as the code makes it. -/
theorem left4_eval [Kraken.Labels] {E : Env} {x y : NativeRustcX64.Sym} {J n : Nat} (hx : x.eval E = BitVec.ofNat 64 J) (hy : y.eval E = BitVec.ofNat 64 n) (hJ : J < n) (hn : n ≤ 64) :
    (SBool.and (.not (.cmp .ult .W64 (.bin .sub .W64 x y) (.lit 18446744073709551612))) (.not (.cmp .eq .W64 (.bin .sub .W64 x y) (.lit 18446744073709551612)))).eval E = decide (n - J < 4) := by
  have e1 : (NativeRustcX64.Sym.bin .sub .W64 x y).eval E = 0 - BitVec.ofNat 64 (n - J) := by
    show x.eval E - y.eval E = _
    rw [hx, hy]
    exact back_sub (Nat.le_of_lt hJ)
  rw [← left4 (n - J) (by omega) (by omega), ← e1]
  rfl

section
variable [Host] {rt : Runtime} {S : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {ps : BitVec 64}
  {m0 mB : MachineData} {lines : Nat → BitVec 64 × Nat} {own R : List (BitVec 64 × Nat)} {k : Nat} {s0 st st' : MachineState} {rp b : BitVec 64} {rc : Nat} {G : Nat → Nat}
  {z n w e j c : Nat} {v : Fin 5 → BitVec 64} {Z : MachineState → Prop}
variable (H : Home rt S σ T pool wp tb cell sc blocks ps m0) (hAr : Args σ T pool wp tb cell sc blocks ps m0 8) (hS : recFrame + 8 ≤ S) (hp : Placed recCode k) (C : CopyCx ps m0 mB own R rp b rc G z n w e)
include H hAr hS hp C

local notation "At'" => CopyAt rt S σ T pool wp tb cell sc blocks ps m0 σ' lines own R mB b G z n e v
local notation "Go" => Eventually (step1 Host.exe)

omit H hAr hS hp in
theorem CopyCx.held : ∀ x ∈ (ps, proverStateBytes) :: R, x = (ps, proverStateBytes) ∨ x ∈ own := fun x hx ↦ (List.mem_cons.mp hx).imp_right (C.hR x)

omit hAr hS hp in
/-- The regions of a turn are parts of the two blocks. -/
theorem copy_extra (h : At' j st.data) (hc : j + c ≤ n) (h0 : 0 < c) : Extra S m0 st.data (copyEs rp b z j c) ∧ InOwn own (copyEs rp b z j c) := by
  have hb := C.bG
  have hne : (rp, rc) ≠ (b, 8 * n) := fun e ↦ C.bN.2 (List.mem_cons_of_mem _ (e ▸ hb.1))
  have p1 := part_ok h.mid.kept (C.hR _ hb.1) (o := 8 * (z + j)) (n := 8 * c) (by show _ ≤ rc; omega) (by omega)
  have p2 := part_ok h.mid.kept C.bN.1 (o := 8 * j) (n := 8 * c) (by show _ ≤ 8 * n; omega) (by omega)
  refine ⟨extra_of H h.mid.kept (fun r hr ↦ ?_) (List.pairwise_cons.mpr ⟨fun r hr ↦ ?_, List.pairwise_singleton _ _⟩), fun r hr ↦ ?_⟩
  · simp only [copyEs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨by show 0 < 8 * c; omega, _, C.hR _ hb.1, 8 * (z + j), rfl, by show 8 * (z + j) + 8 * c ≤ rc; omega⟩
    · exact ⟨by show 0 < 8 * c; omega, _, C.bN.1, 8 * j, rfl, by show 8 * j + 8 * c ≤ 8 * n; omega⟩
  · obtain rfl := List.mem_singleton.mp hr
    exact parts_apart h.mid.kept (C.hR _ hb.1) C.bN.1 hne (by show _ ≤ rc; omega) (by show _ ≤ 8 * n; omega) (by omega) (by omega)
  · simp only [copyEs, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact ⟨_, C.hR _ hb.1, p1.2.2.2.2⟩
    · exact ⟨_, C.bN.1, p2.2.2.2.2⟩

/-- **A turn's leaf**: `c` more words are copied. -/
theorem copy_next {A : Cut2} {x : BitVec 64} {rest : List (BitVec 64)} {lf : Leaf} (h : At' j st.data) (hc : j + c ≤ n) (h0 : 0 < c)
    (hA : Mid8At m0 (copyEs rp b z j c) A (mg m0 mB (copyEs rp b z j c) (b :: x :: v 0 :: v 1 :: v 2 :: v 3 :: v 4 :: BitVec.ofNat 64 e :: rest) []))
    (hl : lf.Holds (A.envAt k (mg m0 mB (copyEs rp b z j c) (b :: x :: v 0 :: v 1 :: v 2 :: v 3 :: v 4 :: BitVec.ofNat 64 e :: rest) []) st.data) k st') (hsp : lf.S.reg .rsp = some (.ptr 0 (8 : Nat)))
    (hw : writesWithin lf.S [(2, 0, 8 * c)] = true) (hv : ∀ i < c, hasWord A lf.S 2 (8 * i) (.load 1 (8 * i) 8) = true)
    (hg : lf.S.reg .rax = some (.var 18) ∧ lf.S.reg .r10 = some (.var 20) ∧ lf.S.reg .r11 = some (.var 21) ∧ lf.S.reg .r13 = some (.var 22) ∧ lf.S.reg .rbp = some (.var 23) ∧ lf.S.reg .rbx = some (.var 24) ∧
      lf.S.reg .r12 = some (.var 25)) (h14 : lf.S.reg .r14 = some (.reg .r14) := by rfl) : At' (j + c) st'.data := by
  obtain ⟨hE, hO⟩ := copy_extra H C h hc h0
  have p2 := part_ok h.mid.kept C.bN.1 (o := 8 * j) (n := 8 * c) (by show _ ≤ 8 * n; omega) (by omega)
  obtain ⟨hm, hsame⟩ := mid_leaf8 (f' := recFrame) (o := 8) (lim := [(2, 0, 8 * c)]) H hAr h.mid hS hA hE hO C.held hl hsp (by omega) hw rfl
    ⟨.inr ⟨1, _, rfl, rfl, Nat.le_refl _, _, C.bN.1, C.bN.2, p2.2.2.2.2⟩, trivial⟩ h14
  refine ⟨hm, leaf_reg hl hg.1, leaf_reg hl hg.2.1, leaf_reg hl hg.2.2.1, leaf_reg hl hg.2.2.2.1, leaf_reg hl hg.2.2.2.2.1, leaf_reg hl hg.2.2.2.2.2.1, leaf_reg hl hg.2.2.2.2.2.2, has_grow h.out (fun i hi ↦ ?_) fun i hi ↦ ?_, hc⟩
  · have hq := part_ok h.mid.kept C.bN.1 (o := i) (n := 1) (by show _ ≤ 8 * n; omega) (by decide)
    refine hsame _ (h.mid.kept.own_stk H C.bN.1 (hq.2.2.2.2 _ (inRange_self (by decide)))) fun y hy i' r e1 e2 ↦ ?_
    obtain rfl := List.mem_singleton.mp hy
    obtain rfl : i' = 1 := by simpa using e1.symm
    cases e2
    show ¬ ((b + BitVec.ofNat 64 (8 * j)).toNat + 0 ≤ _ ∧ _)
    rw [p2.2.2.1, hq.2.2.1]
    show ¬ (b.toNat + 8 * j + 0 ≤ b.toNat + i ∧ _)
    omega
  · have h1 := (word8 hA hl (i := 1) (o := 8 * i) (hv i hi) rfl).2
    have h2 := h.mid.has (List.mem_cons_of_mem _ C.bG.1) C.bG.2 C.hG (z + (j + i)) (by omega)
    have h3 := congrArg BitVec.toNat (load_reg (A := A) (d := st.data) (ret := (Host.addrOf (k + A.ret)).toBitVec) (r := 1) (o := 8 * i) (sz := 8 * c) (b := rp + BitVec.ofNat 64 (8 * (z + j))) (by rw [show A.regions _ = _ from hA]; rfl))
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (word_lt _ _), HeapWalk.shift_add, show 8 * (z + j) + 8 * i = 8 * (z + (j + i)) by omega] at h3
    rw [HeapWalk.shift_add, show 8 * j + 8 * i = 8 * (j + i) by omega] at h1
    exact h1.trans (h3.trans h2)

omit H hAr hS hp C in
/-- A word of the frame, as a template has it. -/
theorem gfv {A : Cut2} {es : List (BitVec 64 × Nat)} {rs ws : List (BitVec 64)} {d : MachineData} {o : Nat} : (NativeRustcX64.Sym.var (1000 + o)).eval (A.envAt k (mg m0 mB es rs ws) d) = BitVec.ofNat 64 (fv m0 mB o) := by
  show mg m0 mB es rs ws (1000 + o) = _
  unfold mg
  rw [ite_eq_left (Nat.le_add_right 1000 o), Nat.add_sub_cancel_left]

/-- **Four words a turn, to the row's end**, where the vector loops were not taken: RSI is the index counted back from the end. -/
theorem copy_tail (cont : ∀ st', st'.pc = Host.addrOf (k + 3807) → At' n st'.data → reg st'.data .rdx = BitVec.ofNat 64 (8 * n) → reg st'.data .rdi = BitVec.ofNat 64 (fv m0 mB 128) → Reaches s0 st' → Go Z st') :
    ∀ (c j : Nat), j + 4 * c = n → 0 < c → ∀ st, st.pc = Host.addrOf (k + 3956) → At' j st.data → reg st.data .rcx = rp + BitVec.ofNat 64 (8 * (z + n) + 24) → reg st.data .rsi = 0 - BitVec.ofNat 64 (n - j) →
      reg st.data .rdx = BitVec.ofNat 64 (8 * j) → Reaches s0 st → Go Z st := by
  obtain ⟨z1, z2, z3⟩ := C.sizes
  intro c
  induction c with
  | zero => exact fun _ _ h0 ↦ absurd h0 (Nat.lt_irrefl 0)
  | succ c ih =>
  intro j hj _ st hpc h hcx hsi hdx hr
  obtain ⟨hE, hO⟩ := copy_extra H C h (c := 4) (by omega) (by decide)
  let es := copyEs rp b z j 4
  let rs : List (BitVec 64) := [b, rp + BitVec.ofNat 64 (8 * (z + n) + 24), v 0, v 1, v 2, v 3, v 4, BitVec.ofNat 64 e, 0, 0 - BitVec.ofNat 64 (n - j), BitVec.ofNat 64 (8 * j)]
  have hA : Mid8At m0 es u56 (mg m0 mB es rs []) := rfl
  let E := u56.envAt k (mg m0 mB es rs []) st.data
  have b1 : E.base 1 = rp + BitVec.ofNat 64 (8 * (z + j)) := base8' (i := 0) hA rfl
  have b2 : E.base 2 = b + BitVec.ofNat 64 (8 * j) := base8' (i := 1) hA rfl
  have q : (SBool.cmp .eq .W64 (.bin .add .W64 (.lit 4) (.var 27)) (.lit 0)).eval E = decide (n - j = 4) := by
    have e1 : (NativeRustcX64.Sym.bin .add .W64 (.lit 4) (.var 27)).eval E = 0 - BitVec.ofNat 64 (n - j - 4) := by
      show 4#64 + (0 - BitVec.ofNat 64 (n - j)) = _
      rw [show n - j = (n - j - 4) + 4 by omega, BitVec.ofNat_add, Nat.add_sub_cancel]
      bv_omega
    rw [neg_eq e1 (b := .lit 0) (y := 0) rfl (by omega) (by decide)]
    exact decide_eq_decide.mpr (by omega)
  have hv4 : ∀ i < 4, hasWord u56 y56.S0 2 (8 * i) (.load 1 (8 * i) 8) = true := by decide +kernel
  have hv4' : ∀ i < 4, hasWord u56 y56.S1 2 (8 * i) (.load 1 (8 * i) 8) = true := by decide +kernel
  have dx : (NativeRustcX64.Sym.bin .add .W64 (.lit 32) (.var 28)).eval E = BitVec.ofNat 64 (8 * (j + 4)) := (nv_add (a := .lit 32) (b := .var 28) (E := E) (x := 32) (y := 8 * j) rfl rfl).trans (by congr 1; omega)
  refine mid_walk8 H hAr h.mid hS hp y56 hA hE hO hpc (us := [128]) (os := []) rfl rfl (by decide) rfl (fun _ h ↦ absurd h List.not_mem_nil) rfl
    ⟨h.rax, h.r10, h.r11, h.r13, h.rbp, h.rbx, h.r12, hcx, hsi, hdx, trivial⟩ trivial ⟨?_, ?_, trivial⟩ trivial ⟨trivial, trivial, trivial⟩ hr ⟨fun st' hl hr' ↦ ?_, fun st' hl hr' ↦ ?_, trivial⟩
  · show _ = E.base 1 + BitVec.ofInt 64 24
    rw [b1]
    exact back_alias _ _ _ rfl rfl (by omega)
  · show _ = E.base 2 + BitVec.ofInt 64 0
    rw [b2]
    exact (BitVec.add_zero _).symm
  · have hc := isT (nv_not q) hl.2.1.1
    refine ih (j + 4) (by omega) (by omega) st' hl.2.2 (copy_next H hAr hS hp C h (by omega) (by decide) hA hl rfl rfl hv4 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) (leaf_reg hl (v := .var 19) rfl) ((leaf_reg hl rfl).trans ?_)
      ((leaf_reg hl rfl).trans dx) hr'
    show 4#64 + (0 - BitVec.ofNat 64 (n - j)) = _
    rw [show n - j = (n - (j + 4)) + 4 by omega, BitVec.ofNat_add]
    bv_omega
  · have hc := not_not.mp (isF (nv_not q) hl.2.1.1)
    have h1 := copy_next H hAr hS hp C h (by omega) (by decide) hA hl rfl rfl hv4' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have e4 : j + 4 = n := by omega
    rw [e4] at h1 dx
    exact cont st' hl.2.2 h1 ((leaf_reg hl rfl).trans dx) ((leaf_reg hl (v := .var (1000 + 128)) rfl).trans gfv) hr'

omit H hAr hS hp in
/-- RCX where the last loop starts. -/
theorem CopyCx.tail_ptr {E : Env} {x y t : NativeRustcX64.Sym} (hx : x.eval E = BitVec.ofNat 64 e) (hy : y.eval E = BitVec.ofNat 64 (fv m0 mB 16)) (ht : t.eval E = BitVec.ofNat 64 (fv m0 mB 528)) :
    (NativeRustcX64.Sym.bin .add .W64 t (.bin .mul .W64 (.bin .add .W64 (.bin .mul .W64 x (.lit 8)) (.lit 8)) y)).eval E = rp + BitVec.ofNat 64 (8 * (z + n) + 24) := by
  show t.eval E + (x.eval E * 8#64 + 8#64) * y.eval E = _
  rw [hx, hy, ht, C.f16, C.f528, C.row, show BitVec.ofNat 64 e * 8#64 + 8#64 = BitVec.ofNat 64 (e * 8 + 8) by rw [BitVec.ofNat_add, BitVec.ofNat_mul], ← BitVec.ofNat_mul, BitVec.ofNat_add, show (e * 8 + 8) * w = 8 * (w * (e + 1)) by ring]
  generalize BitVec.ofNat 64 (8 * (w * (e + 1))) = x
  bv_omega

omit H hAr hS hp in
/-- RSI where the last loop starts. -/
theorem CopyCx.tail_idx {E : Env} {x t : NativeRustcX64.Sym} {i : Nat} (hx : x.eval E = BitVec.ofNat 64 i) (ht : t.eval E = BitVec.ofNat 64 (fv m0 mB 2608)) (hi : i ≤ n) :
    (NativeRustcX64.Sym.bin .add .W64 t x).eval E = 0 - BitVec.ofNat 64 (n - i) := by
  refine Eq.trans ?_ (back_sub hi)
  show t.eval E + x.eval E = _
  rw [hx, ht, C.f2608]
  generalize BitVec.ofNat 64 i = x
  generalize BitVec.ofNat 64 n = y
  bv_omega

end

end

end ProverAsm.Whir.Rec.OpenFirst
