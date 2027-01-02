module

public import ProverAsm.Bus.X64.Products.Begin.Walks
import all ProverAsm.Bus.X64.Products.Begin.Walks
public import ProverAsm.Bus.X64.Products.Kit.Heap
import ProverAsm.Commit.X64.LeafHash.Basic
import ProverAsm.Runtime.Fragment
import ProverAsm.Runtime.X64.Reach
import ProverAsm.Bus.X64.LayoutTables.Kit
import ProverAsm.Heavy

/-!
# The copy of a list of runs, into a new buffer

`copy`: one proof for the three copies (`Clone`), from the return of `malloc` with a buffer to the end of the loops. `CloneWalks`: what the proof uses of the walks. `Mid`: the state between two turns, with `t`
runs copied. `refused`: `malloc` gave no buffer.
-/

namespace ProverAsm.Bus.X64.Products.Begin

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Prove.Cut
open ProverAsm.Bus.X64.Products.Kit ProverAsm.Bus.X64.Products.RowText
open ProverAsm.Bus.X64.LayoutTables (WordAt.byte)
open ProverX64V3Clmul.Bus.GkrProveProductsWith (code jumpTargets)

set_option Elab.async false

@[expose] public section

/-- Whether the state has these registers. -/
def Has (S : SState) (l : List (Reg64 × Sym)) : Bool := l.all fun p ↦ decide (S.reg p.1 = some p.2)

/-- The register of R12 and R15 that has the number of runs, and the other one. -/
def Clone.lenR (c : Clone) : Reg64 := if c.lenR12 then .r12 else .r15
@[inherit_doc Clone.lenR] def Clone.otherR (c : Clone) : Reg64 := if c.lenR12 then .r15 else .r12

/-- The registers that the copy leaves, as its templates have them. -/
def Clone.same (c : Clone) : List (Reg64 × Sym) := [(.rsp, .ptr 0 8), (.rbp, .var 18), (.rbx, .var 19), (.r13, .var 20), (c.otherR, .var 21), (c.lenR, .var 22)] ++ c.regs

/-- The word that the copy writes: the new buffer's address. -/
def Clone.lim (c : Clone) : List (Nat × Nat × Nat) := (c.slot.map fun o ↦ (0, o + 8, o + 16)).toList

abbrev addS (a b : Sym) : Sym := .bin .add .W64 a b
abbrev subS (a b : Sym) : Sym := .bin .sub .W64 a b

/-- The number of runs, less one; the code bounds it by `2 ^ 60`. -/
def lessOne : Sym := .ite (.cmp .ult .W64 (.bin .bzhi .W64 (.var 22) (.bin .merge .W8 (.var 23) (.lit 60))) (addS (.var 22) (.lit 18446744073709551615)))
  (.bin .bzhi .W64 (.var 22) (.bin .merge .W8 (.var 23) (.lit 60))) (addS (.var 22) (.lit 18446744073709551615))

/-- The low three bits of ghost 25 and one. -/
def lowBits : Sym := .bin .and .W32 (.un .trunc .W32 (addS (.var 25) (.lit 1))) (.lit 7)

/-- **What the proof uses of the walks of the copy `c`**: the leaves, and what their states have. -/
structure CloneWalks (c : Clone) where
  (bN bB sP sM pW wW mT tT oT : SState)
  back : run code jumpTargets cuts c.back.i c.back.S = some [⟨[(.cmp .eq .W64 (.bin .and .W64 (.var 23) (.var 23)) (.lit 0), true)], bN, .call "_RNvNtCsgFX3jaOk65H_5alloc7raw_vec12handle_error" 9107⟩,
    ⟨[(.cmp .eq .W64 (.bin .and .W64 (.var 23) (.var 23)) (.lit 0), false)], bB, .at c.test⟩]
  small : run code jumpTargets cuts c.small.i c.small.S = some [⟨[(.not (.cmp .ult .W64 (.var 25) (.lit 8)), true)], sP, .at (c.turn - 10)⟩,
    ⟨[(.not (.cmp .ult .W64 (.var 25) (.lit 8)), false)], sM, .at (c.turn + 12)⟩]
  part : run code jumpTargets cuts c.part.i c.part.S = some [⟨[], pW, .at c.turn⟩]
  wide : run code jumpTargets cuts c.wide.i c.wide.S = some [⟨[(.not (.cmp .eq .W64 (addS (.lit 18446744073709551608) (.var 27)) (.lit 0)), true)], wW, .at c.turn⟩,
    ⟨[(.not (.cmp .eq .W64 (addS (.lit 18446744073709551608) (.var 27)) (.lit 0)), false)], wW, .at (c.turn + 12)⟩]
  mid : run code jumpTargets cuts c.mid.i c.mid.S = some [⟨[], mT, .at (c.turn + 18)⟩]
  tail : run code jumpTargets cuts c.tail.i c.tail.S = some [⟨[(.cmp .eq .W64 (.var 25) (.var 24), true)], tT, .at (c.turn + 27)⟩, ⟨[(.cmp .eq .W64 (.var 25) (.var 24), false)], tT, .at (c.turn + 21)⟩]
  one : run code jumpTargets cuts c.one.i c.one.S = some [⟨[(.not (.cmp .eq .W64 (subS (.var 27) (.lit 1)) (.lit 0)), true)], oT, .at (c.turn + 18)⟩,
    ⟨[(.not (.cmp .eq .W64 (subS (.var 27) (.lit 1)) (.lit 0)), false)], oT, .at (c.turn + 27)⟩]
  bNr : Has bN [(.rsp, .ptr 0 0), (.rdi, .lit 8)] = true ∧ writesWithin bN ((0, 0, 8) :: c.lim) = true
  bBr : Has bB (c.same ++ [(.r14, .var 24), (.rdx, lessOne), (.rcx, .bin .shl .W64 (.var 22) (.lit 4))]) = true ∧ writesWithin bB c.lim = true ∧
    (c.slot.all fun o ↦ hasWord c.back bB 0 (o + 8) (.var 23)) = true
  sPr : Has sP (c.same ++ [(.r14, .var 24), (.rdx, addS (.var 25) (.lit 1)), (.rcx, .var 26), (.rsi, .ite (.not (.cmp .eq .W32 lowBits (.lit 0))) lowBits (.lit 8))]) = true ∧ writesWithin sP [] = true
  sMr : Has sM (c.same ++ [(.r14, .var 24), (.rdx, .lit 0), (.rcx, .var 26), (.rsi, .var 24), (.rax, .var 22)]) = true ∧ writesWithin sM [] = true
  pWr : Has pW (c.same ++ [(.r14, .var 24), (.rdx, subS (.var 25) (.var 27)), (.rcx, .var 26), (.r8, subS (.var 25) (.var 27)), (.rdi, .lit 64),
    (.rsi, addS (.var 24) (.bin .shl .W64 (subS (.var 25) (.var 27)) (.lit 4))), (.rax, subS (.var 22) (subS (.var 25) (.var 27))), (.r9, .var 23)] ++ if c.slot = none then [(.r10, .var 23)] else []) = true ∧
    writesWithin pW [] = true
  wWr : Has wW (c.same ++ [(.r14, .var 24), (.rdx, .var 25), (.rcx, .var 26), (.r8, addS (.lit 18446744073709551608) (.var 27)), (.rdi, subS (.var 28) (.lit 18446744073709551488)), (.rsi, .var 29), (.rax, .var 30),
    (.r9, .var 23)] ++ if c.slot = none then [(.r10, .var 23)] else []) = true ∧ writesWithin wW [(2, 0, 128)] = true ∧ ((List.range 16).all fun i ↦ hasWord c.wide wW 2 (8 * i) (.load 1 (8 * i) 8)) = true
  mTr : Has mT (c.same ++ [(.r14, addS (.var 26) (.var 24)), (.rsi, .var 27), (.rcx, addS (.bin .shl .W64 (.var 25) (.lit 4)) (.var 23)), (.rax, .var 28)]) = true ∧ writesWithin mT [] = true
  tTr : Has tT (c.same ++ [(.r14, .var 24), (.rsi, .var 25), (.rcx, .var 26), (.rax, .var 27)]) = true ∧ writesWithin tT [] = true
  oTr : Has oT (c.same ++ [(.r14, .var 24), (.rsi, .ptr 1 16), (.rcx, .ptr 2 16), (.rax, subS (.var 27) (.lit 1))]) = true ∧ writesWithin oT [(2, 0, 16)] = true ∧
    ((List.range 2).all fun i ↦ hasWord c.one oT 2 (8 * i) (.load 1 (8 * i) 8)) = true

end

def k0 : CloneWalks c0 := by
  refine ⟨wB0.S0, wB0.S1, wS0.S0, wS0.S1, wP0.S0, wW0.S0, wM0.S0, wT0.S0, wO0.S0, wB0, wS0, wP0, wW0, wM0, wT0, wO0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

def k1 : CloneWalks c1 := by
  refine ⟨wB1.S0, wB1.S1, wS1.S0, wS1.S1, wP1.S0, wW1.S0, wM1.S0, wT1.S0, wO1.S0, wB1, wS1, wP1, wW1, wM1, wT1, wO1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

def k2 : CloneWalks c2 := by
  refine ⟨wB2.S0, wB2.S1, wS2.S0, wS2.S1, wP2.S0, wW2.S0, wM2.S0, wT2.S0, wO2.S0, wB2, wS2, wP2, wW2, wM2, wT2, wO2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

/-! ## Arithmetic -/

section arith

theorem add64 (x y : BitVec 64) : BinOp.add.apply .W64 x y = x + y := by
  show BitVec.setWidth 64 (BitVec.setWidth 64 x + BitVec.setWidth 64 y) = _
  simp only [BitVec.setWidth_eq]

theorem sub64 (x y : BitVec 64) : BinOp.sub.apply .W64 x y = x - y := by
  show BitVec.setWidth 64 (BitVec.setWidth 64 x - BitVec.setWidth 64 y) = _
  simp only [BitVec.setWidth_eq]

theorem shl4 (x : BitVec 64) : BinOp.shl.apply .W64 x (BitVec.ofNat 64 4) = x <<< 4 := by
  show BitVec.setWidth 64 (BitVec.setWidth 64 x <<< 4) = _
  simp only [BitVec.setWidth_eq]

theorem shl4_ofNat (n : Nat) : BinOp.shl.apply .W64 (BitVec.ofNat 64 n) (BitVec.ofNat 64 4) = BitVec.ofNat 64 (16 * n) := by
  rw [shl4]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem sub_ofNat {a b : Nat} (h : b ≤ a) : BinOp.sub.apply .W64 (BitVec.ofNat 64 a) (BitVec.ofNat 64 b) = BitVec.ofNat 64 (a - b) := by
  rw [sub64]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem eq64 {x y : BitVec 64} {t : Bool} (h : CmpOp.eq.apply .W64 x y = t) : t = decide (x = y) := by
  rw [← h]
  show (BitVec.setWidth 64 _ == BitVec.setWidth 64 _) = _
  rw [BitVec.setWidth_eq, BitVec.setWidth_eq, Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff]

theorem ult64 (x y : BitVec 64) : CmpOp.ult.apply .W64 x y = decide (x.toNat < y.toNat) := by
  show (BitVec.setWidth 64 _).ult (BitVec.setWidth 64 _) = _
  rw [BitVec.setWidth_eq, BitVec.setWidth_eq, BitVec.ult_eq_decide]

theorem not_eq {b t : Bool} (h : (!b) = t) : b = !t := by cases b <;> cases t <;> trivial

theorem zero_iff {p : Prop} [Decidable p] {b : Bool} (h : (!b) = decide p) : p ↔ b = false := by
  cases b
  · exact ⟨fun _ ↦ rfl, fun _ ↦ of_decide_eq_true h.symm⟩
  · exact ⟨fun hp ↦ absurd hp (of_decide_eq_false h.symm), fun h ↦ nomatch h⟩

/-- The code's bound of a list's length, which does nothing below `2 ^ 60`. -/
theorem less_one {N : Nat} (h0 : 0 < N) (h : N < 2 ^ 60) (x b : BitVec 64) (hx : x = BinOp.bzhi.apply .W64 (BitVec.ofNat 64 N) (BinOp.merge.apply .W8 b (BitVec.ofNat 64 60))) :
    (if CmpOp.ult.apply .W64 x (BinOp.add.apply .W64 (BitVec.ofNat 64 N) (BitVec.ofNat 64 18446744073709551615)) then x
      else BinOp.add.apply .W64 (BitVec.ofNat 64 N) (BitVec.ofNat 64 18446744073709551615)) = BitVec.ofNat 64 (N - 1) := by
  have h1 : BinOp.add.apply .W64 (BitVec.ofNat 64 N) (BitVec.ofNat 64 18446744073709551615) = BitVec.ofNat 64 (N - 1) := by
    rw [add64]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    omega
  have h2 : x.toNat = N := by
    have hm : low .W8 (BinOp.merge.apply .W8 b (BitVec.ofNat 64 60)) = (60#8 : BitVec 8) := by
      show BitVec.setWidth 8 (BitVec.replaceLow b (BitVec.setWidth 8 (BitVec.ofNat 64 60))) = _
      unfold BitVec.replaceLow
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_setWidth]
      show (b.drop 8 ++ (60#8 : BitVec 8)).toNat % 2 ^ 8 = 60
      rw [BitVec.toNat_append, Nat.or_mod_two_pow, Nat.shiftLeft_eq, Nat.mul_mod_left]
      rfl
    rw [hx]
    show (BitVec.setWidth 64 ((BitVec.setWidth 64 (BitVec.ofNat 64 N)).setWidth (low .W8 (BinOp.merge.apply .W8 b (BitVec.ofNat 64 60))).toNat)).toNat = N
    rw [hm]
    show (BitVec.setWidth 64 ((BitVec.setWidth 64 (BitVec.ofNat 64 N)).setWidth 60)).toNat = N
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [h1, ult64, h2, BitVec.toNat_ofNat, ite_eq_right (by rw [decide_eq_true_eq]; omega)]

/-- The runs that the code leaves to its second loop, from the low bits of their number. -/
theorem low_bits {N : Nat} (h0 : 0 < N) :
    BinOp.and.apply .W32 (UnOp.trunc.apply .W32 (BinOp.add.apply .W64 (BitVec.ofNat 64 (N - 1)) (BitVec.ofNat 64 1))) (BitVec.ofNat 64 7) = BitVec.ofNat 64 (N % 8) := by
  have h1 : BinOp.add.apply .W64 (BitVec.ofNat 64 (N - 1)) (BitVec.ofNat 64 1) = BitVec.ofNat 64 N := by rw [add64, ← BitVec.ofNat_add, Nat.sub_add_cancel h0]
  rw [h1]
  show BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 N))) &&& BitVec.setWidth 32 (BitVec.ofNat 64 7)) = _
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ofNat]
  rw [show 7 % 2 ^ 64 % 2 ^ 32 = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  omega

end arith

theorem allOf_imp {α : Type} {P Q : α → Prop} (h : ∀ a, P a → Q a) : ∀ l : List α, AllOf P l → AllOf Q l
  | [], _ => trivial
  | a :: l, hl => ⟨h a hl.1, allOf_imp h l hl.2⟩

/-! ## The state between two turns -/

@[expose] public section

section mid
variable [Host] (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp tb cell : BitVec 64) (sc : Scratches) (blocks rw W : List (BitVec 64 × Nat)) (m0 : MachineData) (σ' : RtState)
  (lines' : Nat → BitVec 64 × Nat) (own : List (BitVec 64 × Nat))

/-- **`t` runs of `N` are copied** from `src` into the new block at `buf`, since the state `d0`: the frame is the same but for the new block's address, and so are the other held blocks and the regions that
the body writes; the five registers are as they were. -/
structure Mid (c : Clone) (N : Nat) (src buf : BitVec 64) (d0 : MachineData) (t : Nat) (m : MachineData) : Prop where
  kept : KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ' lines' ((buf, 16 * N) :: own) m
  regs : reg m .rbp = reg d0 .rbp ∧ reg m .rbx = reg d0 .rbx ∧ reg m .r13 = reg d0 .r13 ∧ reg m c.otherR = reg d0 c.otherR ∧ reg m c.lenR = reg d0 c.lenR
  addr : (c.slot = none → reg m .r9 = buf) ∧ ∀ o ∈ c.slot, WordAt m.dmem (gf m0 o) 8 buf.toNat
  frame : FrSame m0 (c.slot.map fun o ↦ (o, o + 8)).toList d0.dmem m.dmem
  other : OwnSame own d0.dmem m.dmem
  written : ∀ q, InRegions rw q → m.dmem.get? q = d0.dmem.get? q
  copied : ∀ i < 16 * t, m.dmem.get? (buf + BitVec.ofNat 64 i) = d0.dmem.get? (src + BitVec.ofNat 64 i)

end mid

end

/-- The ghosts of a copy's templates: the five registers, the new block, and a list. -/
def gh (m0 : MachineData) (c : Clone) (d0 : MachineData) (buf : BitVec 64) (vs : List (BitVec 64)) : Nat → BitVec 64 :=
  ghosts m0 (reg d0 .rbp :: reg d0 .rbx :: reg d0 .r13 :: reg d0 c.otherR :: reg d0 c.lenR :: buf :: vs)

/-- What a turn of `u` runs reads and writes, after `t` runs. -/
def seg (src buf : BitVec 64) (t u : Nat) : List (BitVec 64 × Nat) := if u = 0 then [] else [(src + BitVec.ofNat 64 (16 * t), 16 * u), (buf + BitVec.ofNat 64 (16 * t), 16 * u)]

/-- What a leaf of a walk of `u` runs must have. -/
def turnOk (c : Clone) (A : Cut2) (u : Nat) (Sy : SState) : Bool :=
  Has Sy c.same && (writesWithin Sy (if u = 0 then [] else [(2, 0, 16 * u)]) && (List.range (2 * u)).all fun i ↦ hasWord A Sy 2 (8 * i) (.load 1 (8 * i) 8))

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {k : Nat} {s0 st st' : MachineState} {R : MachineState → Prop}
  {c : Clone} {N t u : Nat} {src : BitVec 64 × Nat} {buf : BitVec 64} {d0 : MachineData} {A : Cut2} {vs : List (BitVec 64)}

local notation "Mid'" => Mid rt S σ T pool wp tb cell sc blocks rw W m0 σ' lines' own

omit [Host] in
theorem has_reg {Sy : SState} {l : List (Reg64 × Sym)} (h : Has Sy l = true) {p : Reg64 × Sym} (hp : p ∈ l) : Sy.reg p.1 = some p.2 := of_decide_eq_true (List.all_eq_true.mp h p hp)

omit [Host] in
theorem same_mem {p : Reg64 × Sym} (hp : p ∈ [(Reg64.rsp, Sym.ptr 0 8), (.rbp, .var 18), (.rbx, .var 19), (.r13, .var 20), (c.otherR, .var 21), (c.lenR, .var 22)]) : p ∈ c.same := List.mem_append_left _ hp

/-- The registers of `same` have their values. -/
theorem Mid.same (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (M : Mid' c N src.1 buf d0 t st.data) {rs : List (BitVec 64 × Nat)} (hrs : A.regions (gh m0 c d0 buf vs) = frameReg m0 :: rs) :
    ∀ p ∈ c.same, reg st.data p.1 = p.2.eval (A.envAt k (gh m0 c d0 buf vs) st.data) := by
  intro p hp
  rcases List.mem_append.mp hp with hp | hp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    obtain ⟨h1, h2, h3, h4, h5⟩ := M.regs
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (M.kept.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
  · unfold Clone.regs at hp
    split at hp
    · rename_i hs
      rw [List.mem_singleton.mp hp]
      exact M.addr.1 hs
    · cases hp

omit [Host] in
theorem seg_mem {r : BitVec 64 × Nat} (hr : r ∈ seg src.1 buf t u) :
    0 < u ∧ (r = (src.1 + BitVec.ofNat 64 (16 * t), 16 * u) ∨ r = (buf + BitVec.ofNat 64 (16 * t), 16 * u)) := by
  unfold seg at hr
  split at hr
  · cases hr
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    exact ⟨by omega, hr⟩

/-- The two parts of a turn lie in two held blocks. -/
theorem seg_ok (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (M : Mid' c N src.1 buf d0 t st.data) (hs : src ∈ own) (hsz : 16 * N ≤ src.2) (hu : t + u ≤ N) :
    (∀ r ∈ seg src.1 buf t u, Seen S m0 st.data.dmem r) ∧ (seg src.1 buf t u).Pairwise fun r r' ↦ Apart r.1 r.2 r'.1 r'.2 := by
  have s1 := own_seen H M.kept (List.mem_cons_of_mem _ hs)
  have s2 := own_seen H M.kept (b := (buf, 16 * N)) List.mem_cons_self
  have ne : src ≠ (buf, 16 * N) := fun e ↦ (List.nodup_cons.mp (own_nodup M.kept)).1 (e ▸ hs)
  refine ⟨fun r hr ↦ ?_, ?_⟩
  · obtain ⟨h0, rfl | rfl⟩ := seg_mem hr
    · exact s1.part (by omega) (by omega)
    · exact s2.part (o := 16 * t) (k := 16 * u) (by simp only; omega) (by omega)
  · unfold seg
    split
    · exact .nil
    · have h1 := s1.part (o := 16 * t) (k := 16 * u) (by omega) (by omega)
      have h2 := s2.part (o := 16 * t) (k := 16 * u) (by simp only; omega) (by omega)
      have h3 := own_apart M.kept (List.mem_cons_of_mem _ hs) List.mem_cons_self ne
      have w1 := s1.noWrap
      have w2 := s2.noWrap
      unfold NoWrap at w1 w2
      simp only at w2
      refine List.pairwise_pair.mpr ?_
      unfold Apart at h3 ⊢
      simp only at h3 ⊢
      rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)]
      omega

/-- **A leaf of a walk of `u` runs**: they are copied. -/
theorem Mid.leaf (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (M : Mid' c N src.1 buf d0 t st.data) (hs : src ∈ own) (hsz : 16 * N ≤ src.2) (hu : t + u ≤ N)
    (hrs : A.regions (gh m0 c d0 buf vs) = frameReg m0 :: seg src.1 buf t u) {lf : Leaf} (hl : lf.Holds (A.envAt k (gh m0 c d0 buf vs) st.data) k st') (hok : turnOk c A u lf.S = true)
    (hsl : ∀ o ∈ c.slot, o + 8 ≤ 3072) : Mid' c N src.1 buf d0 (t + u) st'.data := by
  obtain ⟨sg1, sg2⟩ := seg_ok H M hs hsz hu
  simp only [turnOk, Bool.and_eq_true] at hok
  obtain ⟨ok1, ok2, ok3⟩ := hok
  have b0 := own_live M.kept (b := (buf, 16 * N)) List.mem_cons_self
  have b1 := own_live M.kept (List.mem_cons_of_mem _ hs)
  have wb : buf.toNat + 16 * N < 2 ^ 64 := b0.2.2.2.2.2
  have hreg := fun p hp ↦ tmpl_reg hl (has_reg ok1 (p := p) hp)
  obtain ⟨hk1, hf1, hq1⟩ := tmpl_leaf H M.kept hrs sg1 sg2 hl (has_reg ok1 (same_mem List.mem_cons_self)) (o := 8) (f' := depth m0) (by omega) ok2 (fun p hp ↦ by
    split at hp
    · cases hp
    · rw [List.mem_singleton.mp hp]
      refine .inr ⟨Nat.succ_ne_zero 1, fun b n hb ↦ ?_⟩
      rename_i h0
      rw [hrs, seg, ite_eq_right h0] at hb
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
      refine ⟨le_rfl, fun q hq ↦ .inr ⟨_, List.mem_cons_self, ?_⟩⟩
      have hw := (sg1 (buf + BitVec.ofNat 64 (16 * t), 16 * u) (by rw [seg, ite_eq_right h0]; simp)).noWrap
      rw [inRange_iff hw] at hq
      rw [toNat_add_ofNat _ _ (by omega)] at hq
      exact (inRange_iff b0.2.1).mpr (by simp only; omega))
  -- A byte off the new block's part is the same.
  have keep : ∀ q, ¬ scratchRet m0 S q → (0 < u → ¬ (buf.toNat + 16 * t ≤ q.toNat ∧ q.toNat < buf.toNat + 16 * (t + u))) → st'.data.dmem.get? q = st.data.dmem.get? q := fun q h1 h2 ↦
    hq1 q h1 fun p hp _ b n hb ↦ by
      split at hp
      · cases hp
      · rename_i h0
        rw [List.mem_singleton.mp hp] at hb ⊢
        rw [hrs, seg, ite_eq_right h0] at hb
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
        have := h2 (by omega)
        simp only
        rw [toNat_add_ofNat _ _ (by omega)]
        omega
  have inb : ∀ q, buf.toNat + 16 * t ≤ q.toNat ∧ q.toNat < buf.toNat + 16 * (t + u) → InRange buf (16 * N) q := fun q hq ↦ (inRange_iff b0.2.1).mpr (by simp only; omega)
  have fr : frOf (if u = 0 then [] else [(2, 0, 16 * u)]) = [] := by split <;> rfl
  rw [fr] at hf1
  refine ⟨hk1, ⟨hreg _ (same_mem (.tail _ (.head _))), hreg _ (same_mem (.tail _ (.tail _ (.head _)))), hreg _ (same_mem (.tail _ (.tail _ (.tail _ (.head _))))),
    hreg (c.otherR, .var 21) (same_mem (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), hreg (c.lenR, .var 22) (same_mem (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) ⟩,
    ⟨fun h ↦ hreg (.r9, .var 23) (List.mem_append_right _ (by rw [Clone.regs, ite_eq_left h]; exact List.mem_cons_self)), fun o ho ↦ hf1.word rfl (hsl o ho) (M.addr.2 o ho)⟩,
    (M.frame.trans hf1).mono (by rw [List.append_nil]; cases c.slot <;> simp), fun b hb q hq ↦ ?_, fun q hq ↦ ?_, fun i hi ↦ ?_⟩
  · refine (keep q (M.kept.own_stk H (List.mem_cons_of_mem _ hb) hq) fun _ hx ↦ ?_).trans (M.other b hb q hq)
    exact (List.nodup_cons.mp (own_nodup M.kept)).1 (own_eq M.kept (List.mem_cons_of_mem _ hb) List.mem_cons_self hq (inb q hx) ▸ hb)
  · exact (keep q (fun hx ↦ H.stk_blocks hx (inl_reg hq)) fun _ hx ↦ M.kept.own_rw H List.mem_cons_self (inb q hx) hq).trans (M.written q hq)
  · by_cases ht : i < 16 * t
    · refine (keep _ (M.kept.own_stk H List.mem_cons_self (inRange_lt' (show i < 16 * N by omega))) fun _ ↦ ?_).trans (M.copied i ht)
      have e : (buf + BitVec.ofNat 64 i).toNat = buf.toNat + i := toNat_add_ofNat _ _ (by omega)
      simp only [e]
      omega
    · have h0 : ¬ u = 0 := by omega
      obtain ⟨w, j, hj, rfl⟩ : ∃ w j, j < 8 ∧ i = 16 * t + 8 * w + j := ⟨(i - 16 * t) / 8, (i - 16 * t) % 8, Nat.mod_lt _ (by decide), by omega⟩
      have w1 := leaf_word hl.1 (List.all_eq_true.mp ok3 w (List.mem_range.mpr (by omega))) (b := buf + BitVec.ofNat 64 (16 * t)) (n := 16 * u) (by rw [hrs, seg, ite_eq_right h0]; rfl)
      have hm := (sg1 (src.1 + BitVec.ofNat 64 (16 * t), 16 * u) (by rw [seg, ite_eq_right h0]; simp)).map
      have eb : (A.envAt k (gh m0 c d0 buf vs) st.data).base 1 = src.1 + BitVec.ofNat 64 (16 * t) := base_at (i := 0) hrs (by rw [seg, ite_eq_right h0]; rfl)
      have w2 : WordAt st.data.dmem (src.1 + BitVec.ofNat 64 (16 * t) + BitVec.ofNat 64 (8 * w)) 8 (Sym.eval (A.envAt k (gh m0 c d0 buf vs) st.data) (.load 1 (8 * w) 8)).toNat := by
        refine ⟨fun i hi ↦ ?_, ?_⟩
        · rw [BitVec.add_assoc, ← BitVec.ofNat_add]
          exact hm _ (by simp only; omega)
        · have := ProverAsm.Commit.X64.LeafHash.load_toNat_wordOf (A.envAt k (gh m0 c d0 buf vs) st.data) 1 (8 * w) (n := 8) le_rfl
          rw [eb] at this
          exact this.symm
      have e := (w1.byte hj).trans (w2.byte hj).symm
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add] at e
      refine e.trans ?_
      exact M.other src hs _ (inRange_lt' (by omega))

/-- **A walk from a template of the copy**, of `u` runs. -/
theorem Mid.walk (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (hp : Placed productsCode k) (M : Mid' c N src.1 buf d0 t st.data) (hs : src ∈ own) (hsz : 16 * N ≤ src.2) (hu : t + u ≤ N)
    (hsl : ∀ o ∈ c.slot, o + 8 ≤ 3072) (hrs : A.regions (gh m0 c d0 buf vs) = frameReg m0 :: seg src.1 buf t u) (hw : A.words = c.words) (h1 : A.labels = [] ∧ A.vregs = [] ∧ A.bounds = [])
    (hreg : ∀ p ∈ A.regs, p ∈ c.same ∨ reg st.data p.1 = p.2.eval (A.envAt k (gh m0 c d0 buf vs) st.data))
    (hal : ∀ p ∈ A.aliases, p.1.eval (A.envAt k (gh m0 c d0 buf vs) st.data) = (A.envAt k (gh m0 c d0 buf vs) st.data).base p.2.1 + BitVec.ofInt 64 p.2.2)
    {lv : List Leaf} (hrun : run code jumpTargets cuts A.i A.S = some lv) (hpc : st.pc = Host.addrOf (k + A.i)) (hret : AllOf (fun lf ↦ lf.stop.RetOk (A.envAt k (gh m0 c d0 buf vs) st.data) k) lv)
    (hr : Reaches s0 st)
    (cont : AllOf (fun lf ↦ turnOk c A u lf.S = true ∧ ∀ st1, lf.Holds (A.envAt k (gh m0 c d0 buf vs) st.data) k st1 → Reaches s0 st1 → Mid' c N src.1 buf d0 (t + u) st1.data → Eventually (step1 Host.exe) R st1) lv) :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨sg1, sg2⟩ := seg_ok H M hs hsz hu
  refine tmpl_walk H M.kept hp hrun hrs sg1 sg2 hpc (fun p hp' ↦ (hreg p hp').elim (M.same H hrs p) id) (fun w hw' ↦ ?_) (by rw [h1.1]; exact fun _ h ↦ by cases h) hal (by rw [h1.2.1]; exact fun _ h ↦ by cases h)
    (by rw [h1.2.2]; exact fun _ h ↦ by cases h) hret hr (allOf_imp (fun lf h st1 hl hs1 ↦ h.2 st1 hl hs1 (M.leaf H hs hsz hu hrs hl h.1 hsl)) lv cont)
  rw [hw] at hw'
  unfold Clone.words at hw'
  cases hc : c.slot with
  | none => rw [hc] at hw'; cases hw'
  | some o =>
    rw [hc] at hw'
    rw [List.mem_singleton.mp hw']
    exact frame_in H hrs (ByteWord.of (M.addr.2 o hc) rfl)

end

/-! ## The loops -/

section loops
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {k : Nat} {s0 : MachineState} {R : MachineState → Prop}
  {c : Clone} {N : Nat} {src : BitVec 64 × Nat} {buf : BitVec 64} {d0 : MachineData}

local notation "Mid'" => Mid rt S σ T pool wp tb cell sc blocks rw W m0 σ' lines' own

omit [Host] in
theorem turn0 {A : Cut2} {Sy : SState} {l : List (Reg64 × Sym)} (h : Has Sy (c.same ++ l) = true) (hw : writesWithin Sy [] = true) : turnOk c A 0 Sy = true := by
  unfold Has at h
  rw [List.all_append, Bool.and_eq_true] at h
  rw [turnOk, Bool.and_eq_true, Bool.and_eq_true]
  exact ⟨h.1, hw, rfl⟩

omit [Host] in
theorem turnU {A : Cut2} {u : Nat} {Sy : SState} {l : List (Reg64 × Sym)} (h0 : u ≠ 0) (h : Has Sy (c.same ++ l) = true) (hw : writesWithin Sy [(2, 0, 16 * u)] = true)
    (hm : ((List.range (2 * u)).all fun i ↦ hasWord A Sy 2 (8 * i) (.load 1 (8 * i) 8)) = true) : turnOk c A u Sy = true := by
  unfold Has at h
  rw [List.all_append, Bool.and_eq_true] at h
  rw [turnOk, Bool.and_eq_true, Bool.and_eq_true, ite_eq_right h0]
  exact ⟨h.1, hw, hm⟩

omit [Host] in
/-- The registers of a template of the copy. -/
theorem regs_mem {X : Reg64 × Sym → Prop} {i : Nat} {ex : List (Reg64 × Sym)} {ws : List Write} {rs : List (Nat × Nat)} {al : List (Sym × Nat × Int)} {ro : List Nat} {ret : Nat}
    (h : ∀ p ∈ ex, p ∈ c.same ∨ X p) : ∀ p ∈ (c.tmpl i ex ws rs al ro ret).regs, p ∈ c.same ∨ X p := fun p hp ↦
  (List.mem_append.mp hp).elim (fun hp ↦ .inl (same_mem hp)) (h p)

omit [Host] in
theorem ex_mem {X : Reg64 × Sym → Prop} {ex : List (Reg64 × Sym)} (h : ∀ p ∈ ex, X p) : ∀ p ∈ ex ++ c.regs, p ∈ c.same ∨ X p := fun p hp ↦
  (List.mem_append.mp hp).elim (fun hp ↦ .inr (h p hp)) fun hp ↦ .inl (List.mem_append_right _ hp)

omit [Host] in
theorem src_ne (h1 : src.1.toNat + src.2 < 2 ^ 64) (hsz : 16 * N ≤ src.2) {a b : Nat} (ha : a < b) (hb : b ≤ N) : src.1 + BitVec.ofNat 64 (16 * a) ≠ src.1 + BitVec.ofNat 64 (16 * b) := fun e ↦ by
  have := congrArg BitVec.toNat e
  rw [toNat_add_ofNat _ _ (by omega), toNat_add_ofNat _ _ (by omega)] at this
  omega

/-- **The loop over the runs left**, from `t` runs copied. -/
theorem copy_tail (K : CloneWalks c) (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (hp : Placed productsCode k) (hs : src ∈ own) (hsz : 16 * N ≤ src.2) (hsl : ∀ o ∈ c.slot, o + 8 ≤ 3072)
    (cont : ∀ st', st'.pc = Host.addrOf (k + (c.turn + 27)) → Mid' c N src.1 buf d0 N st'.data → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    ∀ n t (st : MachineState), N = t + (n + 1) → Mid' c N src.1 buf d0 t st.data → st.pc = Host.addrOf (k + (c.turn + 18)) → reg st.data .r14 = src.1 + BitVec.ofNat 64 (16 * N) →
      reg st.data .rsi = src.1 + BitVec.ofNat 64 (16 * t) → reg st.data .rcx = buf + BitVec.ofNat 64 (16 * t) → reg st.data .rax = BitVec.ofNat 64 (N - t) → Reaches s0 st → Eventually (step1 Host.exe) R st := by
  intro n
  induction n with
  | zero => ?_
  | succ n ih => ?_
  all_goals
    intro t st hN M hpc r1 r2 r3 r4 hr
    have b1 := (own_live M.kept (List.mem_cons_of_mem _ hs)).2.2.2.2.2
    have bN : N < 2 ^ 60 := by omega
    refine M.walk H hp (A := c.tail) (u := 0) (vs := [src.1 + BitVec.ofNat 64 (16 * N), src.1 + BitVec.ofNat 64 (16 * t), buf + BitVec.ofNat 64 (16 * t), BitVec.ofNat 64 (N - t)]) hs hsz (by omega) hsl rfl rfl
      ⟨rfl, rfl, rfl⟩ (regs_mem (ex_mem fun p hp' ↦ ?_)) (fun _ h ↦ by cases h) K.tail hpc ⟨trivial, trivial, trivial⟩ hr
      ⟨⟨turn0 K.tTr.1 K.tTr.2, fun st1 hl _ _ ↦ ?_⟩, ⟨turn0 K.tTr.1 K.tTr.2, fun st1 hl hr1 M1 ↦ ?_⟩, trivial⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl
      · exact r1
      · exact r2
      · exact r3
      · exact r4
    · exact absurd (of_decide_eq_true (eq64 (show CmpOp.eq.apply .W64 (src.1 + BitVec.ofNat 64 (16 * t)) (src.1 + BitVec.ofNat 64 (16 * N)) = true from hl.2.1.1)).symm) (src_ne b1 hsz (by omega) le_rfl)
    have hg := fun p hp ↦ tmpl_reg hl (has_reg K.tTr.1 (p := p) (List.mem_append_right _ hp))
    have q1 := hg _ (.head _)
    have q2 := hg _ (.tail _ (.head _))
    have q3 := hg _ (.tail _ (.tail _ (.head _)))
    have q4 := hg _ (.tail _ (.tail _ (.tail _ (.head _))))
    have hal : ∀ p ∈ c.one.aliases, p.1.eval (c.one.envAt k (gh m0 c d0 buf [src.1 + BitVec.ofNat 64 (16 * N), src.1 + BitVec.ofNat 64 (16 * t), buf + BitVec.ofNat 64 (16 * t), BitVec.ofNat 64 (N - t)]) st1.data) =
      (c.one.envAt k (gh m0 c d0 buf [src.1 + BitVec.ofNat 64 (16 * N), src.1 + BitVec.ofNat 64 (16 * t), buf + BitVec.ofNat 64 (16 * t), BitVec.ofNat 64 (N - t)]) st1.data).base p.2.1 + BitVec.ofInt 64 p.2.2 := fun _ h ↦ by cases h
    have next : ∀ (st2 : MachineState) (cs : List (SBool × Bool)) (sp : Stop), Leaf.Holds (c.one.envAt k (gh m0 c d0 buf [src.1 + BitVec.ofNat 64 (16 * N), src.1 + BitVec.ofNat 64 (16 * t), buf + BitVec.ofNat 64 (16 * t),
        BitVec.ofNat 64 (N - t)]) st1.data) k ⟨cs, K.oT, sp⟩ st2 → reg st2.data .r14 = src.1 + BitVec.ofNat 64 (16 * N) ∧ reg st2.data .rsi = src.1 + BitVec.ofNat 64 (16 * (t + 1)) ∧
        reg st2.data .rcx = buf + BitVec.ofNat 64 (16 * (t + 1)) ∧ reg st2.data .rax = BitVec.ofNat 64 (N - (t + 1)) := fun st2 cs sp hl2 ↦ by
      have hg := fun p hp ↦ tmpl_reg hl2 (has_reg K.oTr.1 (p := p) (List.mem_append_right _ hp))
      refine ⟨hg _ (.head _), (hg _ (.tail _ (.head _))).trans ?_, (hg _ (.tail _ (.tail _ (.head _)))).trans ?_, (hg _ (.tail _ (.tail _ (.tail _ (.head _))))).trans ?_⟩
      · show src.1 + BitVec.ofNat 64 (16 * t) + BitVec.ofNat 64 16 = _
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        rfl
      · show buf + BitVec.ofNat 64 (16 * t) + BitVec.ofNat 64 16 = _
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        rfl
      · show BinOp.sub.apply .W64 (BitVec.ofNat 64 (N - t)) (BitVec.ofNat 64 1) = _
        rw [sub_ofNat (by omega)]
        congr 1
    have zero : ∀ b, (!CmpOp.eq.apply .W64 (BinOp.sub.apply .W64 (BitVec.ofNat 64 (N - t)) (BitVec.ofNat 64 1)) (BitVec.ofNat 64 0)) = b → (N - t - 1 = 0 ↔ b = false) := fun b hb ↦ by
      have h := eq64 (not_eq hb)
      rw [sub_ofNat (by omega)] at h
      have e : BitVec.ofNat 64 (N - t - 1) = BitVec.ofNat 64 0 ↔ N - t - 1 = 0 := by
        rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      exact e.symm.trans (zero_iff h)
    refine M1.walk H hp (A := c.one) (u := 1) (vs := [src.1 + BitVec.ofNat 64 (16 * N), src.1 + BitVec.ofNat 64 (16 * t), buf + BitVec.ofNat 64 (16 * t), BitVec.ofNat 64 (N - t)]) hs hsz (by omega) hsl rfl rfl
      ⟨rfl, rfl, rfl⟩ (regs_mem (ex_mem fun p hp' ↦ ?_)) hal K.one hl.2.2 ⟨trivial, trivial, trivial⟩ hr1
      ⟨⟨turnU (by decide) K.oTr.1 K.oTr.2.1 K.oTr.2.2, fun st2 hl2 hr2 M2 ↦ ?_⟩, ⟨turnU (by decide) K.oTr.1 K.oTr.2.1 K.oTr.2.2, fun st2 hl2 hr2 M2 ↦ ?_⟩, trivial⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl
      · exact q1
      · exact q2.trans (BitVec.add_zero _).symm
      · exact q3.trans (BitVec.add_zero _).symm
      · exact q4
  · exact absurd ((zero _ hl2.2.1.1).mp (by omega)) (by decide)
  · obtain rfl : t + 1 = N := by omega
    exact cont st2 hl2.2.2 M2 hr2
  · obtain ⟨e1, e2, e3, e4⟩ := next st2 _ _ hl2
    exact ih (t + 1) st2 (by omega) M2 hl2.2.2 e1 e2 e3 e4 hr2
  · exact absurd ((zero _ hl2.2.1.1).mpr rfl) (by omega)

/-- **The turns of eight runs**, of `M8` runs in all, from `8 * j` copied. -/
theorem copy_eights (K : CloneWalks c) (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (hp : Placed productsCode k) (hs : src ∈ own) (hsz : 16 * N ≤ src.2) (hsl : ∀ o ∈ c.slot, o + 8 ≤ 3072)
    {M8 : Nat} (hM : M8 ≤ N)
    (cont : ∀ st', st'.pc = Host.addrOf (k + (c.turn + 12)) → Mid' c N src.1 buf d0 M8 st'.data → reg st'.data .r14 = src.1 → reg st'.data .rdx = BitVec.ofNat 64 M8 → reg st'.data .rcx = BitVec.ofNat 64 (16 * N) →
      reg st'.data .rsi = src.1 + BitVec.ofNat 64 (16 * M8) → reg st'.data .rax = BitVec.ofNat 64 (N - M8) → Reaches s0 st' → Eventually (step1 Host.exe) R st') :
    ∀ n j (st : MachineState), M8 = 8 * j + 8 * (n + 1) → Mid' c N src.1 buf d0 (8 * j) st.data → st.pc = Host.addrOf (k + c.turn) → reg st.data .r14 = src.1 → reg st.data .rdx = BitVec.ofNat 64 M8 →
      reg st.data .rcx = BitVec.ofNat 64 (16 * N) → reg st.data .r8 = BitVec.ofNat 64 (M8 - 8 * j) → reg st.data .rdi = BitVec.ofNat 64 (64 + 128 * j) → reg st.data .rsi = src.1 + BitVec.ofNat 64 (16 * M8) →
      reg st.data .rax = BitVec.ofNat 64 (N - M8) → reg st.data .r9 = buf → (c.slot = none → reg st.data .r10 = buf) → Reaches s0 st → Eventually (step1 Host.exe) R st := by
  intro n
  induction n with
  | zero => ?_
  | succ n ih => ?_
  all_goals
    intro j st hN M hpc r1 r2 r3 r4 r5 r6 r7 r8 r9 hr
    have b1 := (own_live M.kept (List.mem_cons_of_mem _ hs)).2.2.2.2.2
    have bN : N < 2 ^ 60 := by omega
    have hadd : ∀ a : BitVec 64, BinOp.add.apply .W64 a (BitVec.ofNat 64 (64 + 128 * j)) = a + BitVec.ofNat 64 (16 * (8 * j)) + BitVec.ofInt 64 64 := fun a ↦ by
      rw [add64, BitVec.add_assoc, show BitVec.ofInt 64 64 = BitVec.ofNat 64 64 from rfl, ← BitVec.ofNat_add]
      congr 2
      omega
    have next : ∀ (st2 : MachineState) (cs : List (SBool × Bool)) (sp : Stop), Leaf.Holds (c.wide.envAt k (gh m0 c d0 buf [src.1, BitVec.ofNat 64 M8, BitVec.ofNat 64 (16 * N), BitVec.ofNat 64 (M8 - 8 * j),
        BitVec.ofNat 64 (64 + 128 * j), src.1 + BitVec.ofNat 64 (16 * M8), BitVec.ofNat 64 (N - M8), src.1 + BitVec.ofNat 64 (16 * (8 * j)), buf + BitVec.ofNat 64 (16 * (8 * j))]) st.data) k ⟨cs, K.wW, sp⟩ st2 →
        reg st2.data .r14 = src.1 ∧ reg st2.data .rdx = BitVec.ofNat 64 M8 ∧ reg st2.data .rcx = BitVec.ofNat 64 (16 * N) ∧ reg st2.data .r8 = BitVec.ofNat 64 (M8 - 8 * (j + 1)) ∧
        reg st2.data .rdi = BitVec.ofNat 64 (64 + 128 * (j + 1)) ∧ reg st2.data .rsi = src.1 + BitVec.ofNat 64 (16 * M8) ∧ reg st2.data .rax = BitVec.ofNat 64 (N - M8) ∧ reg st2.data .r9 = buf ∧
        (c.slot = none → reg st2.data .r10 = buf) := fun st2 cs sp hl2 ↦ by
      have hg := fun p hp ↦ tmpl_reg hl2 (has_reg K.wWr.1 (p := p) hp)
      have hh := fun p hp ↦ hg p (List.mem_append_left _ (List.mem_append_right _ hp))
      refine ⟨hh _ (.head _), hh _ (.tail _ (.head _)), hh _ (.tail _ (.tail _ (.head _))), (hh _ (.tail _ (.tail _ (.tail _ (.head _))))).trans ?_, (hh _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).trans ?_,
        hh _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), hh _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))),
        hh _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))), fun h ↦ hg (.r10, .var 23) (List.mem_append_right _ (by rw [ite_eq_left h]; exact List.mem_cons_self))⟩
      · show BinOp.add.apply .W64 (BitVec.ofNat 64 18446744073709551608) (BitVec.ofNat 64 (M8 - 8 * j)) = _
        rw [add64]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      · show BinOp.sub.apply .W64 (BitVec.ofNat 64 (64 + 128 * j)) (BitVec.ofNat 64 18446744073709551488) = _
        rw [sub64]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
    have zero : ∀ b, (!CmpOp.eq.apply .W64 (BinOp.add.apply .W64 (BitVec.ofNat 64 18446744073709551608) (BitVec.ofNat 64 (M8 - 8 * j))) (BitVec.ofNat 64 0)) = b → (M8 - 8 * j = 8 ↔ b = false) := fun b hb ↦ by
      have h := eq64 (not_eq hb)
      rw [add64] at h
      have e : BitVec.ofNat 64 18446744073709551608 + BitVec.ofNat 64 (M8 - 8 * j) = BitVec.ofNat 64 0 ↔ M8 - 8 * j = 8 := by
        rw [← BitVec.toNat_inj, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        omega
      exact e.symm.trans (zero_iff h)
    refine M.walk H hp (A := c.wide) (u := 8) (vs := [src.1, BitVec.ofNat 64 M8, BitVec.ofNat 64 (16 * N), BitVec.ofNat 64 (M8 - 8 * j), BitVec.ofNat 64 (64 + 128 * j), src.1 + BitVec.ofNat 64 (16 * M8),
        BitVec.ofNat 64 (N - M8), src.1 + BitVec.ofNat 64 (16 * (8 * j)), buf + BitVec.ofNat 64 (16 * (8 * j))]) hs hsz (by omega) hsl rfl rfl
      ⟨rfl, rfl, rfl⟩ (regs_mem fun p hp' ↦ .inr ?_) (fun p hp' ↦ ?_) K.wide hpc ⟨trivial, trivial, trivial⟩ hr
      ⟨⟨turnU (by decide) (by rw [← List.append_assoc]; exact K.wWr.1) K.wWr.2.1 K.wWr.2.2, fun st2 hl2 hr2 M2 ↦ ?_⟩,
        ⟨turnU (by decide) (by rw [← List.append_assoc]; exact K.wWr.1) K.wWr.2.1 K.wWr.2.2, fun st2 hl2 hr2 M2 ↦ ?_⟩, trivial⟩
    · rcases List.mem_append.mp hp' with hp' | hp'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
        rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact r1
        · exact r2
        · exact r3
        · exact r4
        · exact r5
        · exact r6
        · exact r7
        · exact r8
      · split at hp'
        · rename_i h
          rw [List.mem_singleton.mp hp']
          exact r9 h
        · cases hp'
    · simp only [Clone.wide, Clone.tmpl, List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl
      · exact hadd _
      · exact hadd _
  · exact absurd ((zero _ hl2.2.1.1).mp (by omega)) (by decide)
  · obtain ⟨e1, e2, e3, -, -, e6, e7, -, -⟩ := next st2 _ _ hl2
    exact cont st2 hl2.2.2 ((show 8 * j + 8 = M8 by omega) ▸ M2) e1 e2 e3 e6 e7 hr2
  · obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := next st2 _ _ hl2
    exact ih (j + 1) st2 (by omega) M2 hl2.2.2 e1 e2 e3 e4 e5 e6 e7 e8 e9 hr2
  · exact absurd ((zero _ hl2.2.1.1).mpr rfl) (by omega)

end loops

/-! ## The whole copy -/

section whole
variable [Host] {rt : Runtime} {S Sr : Nat} {σ σ' : RtState} {T : Nat} {pool wp tb cell : BitVec 64} {sc : Scratches} {blocks : List (BitVec 64 × Nat)} {rw W : List (BitVec 64 × Nat)}
  {m0 : MachineData} {lines' : Nat → BitVec 64 × Nat} {own : List (BitVec 64 × Nat)} {k : Nat} {s0 : MachineState} {R : MachineState → Prop}
  {c : Clone} {N : Nat} {src : BitVec 64 × Nat} {buf : BitVec 64} {d0 : MachineData}

omit [Host] in
theorem eq32 {n : Nat} (h : n < 2 ^ 32) : CmpOp.eq.apply .W32 (BitVec.ofNat 64 n) (BitVec.ofNat 64 0) = decide (n = 0) := by
  show (BitVec.setWidth 32 _ == BitVec.setWidth 32 _) = _
  rw [Bool.eq_iff_iff, beq_iff_eq, decide_eq_true_iff, ← BitVec.toNat_inj, BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

/-- **After the turns of eight**, `M8` runs copied, at least one left. -/
theorem copy_mid (K : CloneWalks c) (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (hp : Placed productsCode k) (hs : src ∈ own) (hsz : 16 * N ≤ src.2) (hsl : ∀ o ∈ c.slot, o + 8 ≤ 3072)
    (cont : ∀ st', st'.pc = Host.addrOf (k + (c.turn + 27)) → Mid rt S σ T pool wp tb cell sc blocks rw W m0 σ' lines' own c N src.1 buf d0 N st'.data → Reaches s0 st' → Eventually (step1 Host.exe) R st')
    {M8 : Nat} (hM : M8 < N) (st : MachineState) (hpc : st.pc = Host.addrOf (k + (c.turn + 12))) (M : Mid rt S σ T pool wp tb cell sc blocks rw W m0 σ' lines' own c N src.1 buf d0 M8 st.data)
    (r1 : reg st.data .r14 = src.1) (r2 : reg st.data .rdx = BitVec.ofNat 64 M8) (r3 : reg st.data .rcx = BitVec.ofNat 64 (16 * N)) (r4 : reg st.data .rsi = src.1 + BitVec.ofNat 64 (16 * M8))
    (r5 : reg st.data .rax = BitVec.ofNat 64 (N - M8)) (hr : Reaches s0 st) : Eventually (step1 Host.exe) R st := by
  refine M.walk H hp (A := c.mid) (u := 0) (vs := [src.1, BitVec.ofNat 64 M8, BitVec.ofNat 64 (16 * N), src.1 + BitVec.ofNat 64 (16 * M8), BitVec.ofNat 64 (N - M8)]) hs hsz (by omega) hsl rfl rfl
    ⟨rfl, rfl, rfl⟩ (regs_mem (ex_mem fun p hp' ↦ ?_)) (fun _ h ↦ by cases h) K.mid hpc ⟨trivial, trivial⟩ hr ⟨⟨turn0 K.mTr.1 K.mTr.2, fun st1 hl hr1 M1 ↦ ?_⟩, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl | rfl | rfl
    · exact r1
    · exact r2
    · exact r3
    · exact r4
    · exact r5
  · have hg := fun p hp ↦ tmpl_reg hl (has_reg K.mTr.1 (p := p) (List.mem_append_right _ hp))
    refine copy_tail K H hp hs hsz hsl cont (N - M8 - 1) M8 st1 (by omega) M1 hl.2.2 ((hg _ (.head _)).trans ?_) (hg _ (.tail _ (.head _))) ((hg _ (.tail _ (.tail _ (.head _)))).trans ?_)
      (hg _ (.tail _ (.tail _ (.tail _ (.head _))))) hr1
    · show BinOp.add.apply .W64 (BitVec.ofNat 64 (16 * N)) src.1 = _
      rw [add64, BitVec.add_comm]
    · show BinOp.add.apply .W64 (BinOp.shl.apply .W64 (BitVec.ofNat 64 M8) (BitVec.ofNat 64 4)) buf = _
      rw [shl4_ofNat, add64, BitVec.add_comm]

/-- **The copy**, from the return of `malloc` with the new block at `buf`. -/
theorem copy (K : CloneWalks c) (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (hp : Placed productsCode k) {st : MachineState}
    (h : KeptAt rt S σ T pool wp tb cell sc (depth m0) blocks W m0 σ' lines' ((buf, 16 * N) :: own) st.data) (hpc : st.pc = Host.addrOf (k + c.ret)) (hax : reg st.data .rax = buf) (h14 : reg st.data .r14 = src.1)
    (hlen : reg st.data c.lenR = BitVec.ofNat 64 N) (h0 : 0 < N) (hs : src ∈ own) (hsz : 16 * N ≤ src.2) (hsl : ∀ o ∈ c.slot, o + 8 ≤ 3072) (hr : Reaches s0 st)
    (cont : ∀ st', st'.pc = Host.addrOf (k + (c.turn + 27)) → Mid rt S σ T pool wp tb cell sc blocks rw W m0 σ' lines' own c N src.1 buf st.data N st'.data → Reaches s0 st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have b1 := (own_live h (List.mem_cons_of_mem _ hs)).2.2.2.2.2
  have bN : N < 2 ^ 60 := by omega
  have hb0 := (own_live h (b := (buf, 16 * N)) List.mem_cons_self).2.2.1
  have hrs : c.back.regions (gh m0 c st.data buf [src.1]) = frameReg m0 :: [] := rfl
  have fromMid := fun {M8 : Nat} ↦ copy_mid (σ' := σ') (lines' := lines') (buf := buf) (d0 := st.data) (M8 := M8) K H hp hs hsz hsl cont
  refine tmpl_walk H h hp K.back hrs (fun _ hr ↦ by cases hr) .nil hpc (fun p hp' ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
    ⟨rfl, trivial, trivial⟩ hr ⟨fun st1 hl _ ↦ ?_, fun st1 hl hr1 ↦ ?_, trivial⟩
  · rcases List.mem_append.mp hp' with hp' | hp'
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl
      · exact (h.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl
      · exact hax
      · exact h14
  · refine absurd (of_decide_eq_true (eq64 (show CmpOp.eq.apply .W64 (BinOp.and.apply .W64 buf buf) (BitVec.ofNat 64 0) = true from hl.2.1.1)).symm) ?_
    have : BinOp.and.apply .W64 buf buf = buf := by
      show BitVec.setWidth 64 (BitVec.setWidth 64 buf &&& BitVec.setWidth 64 buf) = _
      simp only [BitVec.setWidth_eq, BitVec.and_self]
    rw [this]
    exact hb0
  obtain ⟨k1, k2, k3⟩ := K.bBr
  have ok1 : Has K.bB c.same = true := by
    unfold Has at k1 ⊢
    rw [List.all_append, Bool.and_eq_true] at k1
    exact k1.1
  have hreg := fun p hp ↦ tmpl_reg hl (has_reg ok1 (p := p) hp)
  have hg := fun p hp ↦ tmpl_reg hl (has_reg k1 (p := p) (List.mem_append_right _ hp))
  have hlim : ∀ p ∈ c.lim, p.1 = 0 ∧ p.2.2 ≤ frameSize := fun p hp' ↦ by
    unfold Clone.lim at hp'
    cases hc : c.slot with
    | none => rw [hc] at hp'; cases hp'
    | some o =>
      rw [hc] at hp'
      rw [List.mem_singleton.mp hp']
      have := hsl o hc
      exact ⟨rfl, by simp only [frameSize]; omega⟩
  obtain ⟨hk1, hf1, hq1⟩ := tmpl_leaf H h hrs (fun _ hr ↦ by cases hr) .nil hl (has_reg ok1 (same_mem List.mem_cons_self)) (o := 8) (f' := depth m0) (by omega) k2 (fun p hp ↦ .inl (hlim p hp))
  have hq : ∀ q, ¬ scratchRet m0 S q → st1.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ hq1 q hq fun p hp' hne ↦ absurd (hlim p hp').1 hne
  have M0 : Mid rt S σ T pool wp tb cell sc blocks rw W m0 σ' lines' own c N src.1 buf st.data 0 st1.data := by
    refine ⟨hk1, ⟨hreg _ (same_mem (.tail _ (.head _))), hreg _ (same_mem (.tail _ (.tail _ (.head _)))), hreg _ (same_mem (.tail _ (.tail _ (.tail _ (.head _))))),
      hreg (c.otherR, .var 21) (same_mem (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))), hreg (c.lenR, .var 22) (same_mem (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))) ⟩,
      ⟨fun h ↦ hreg (.r9, .var 23) (List.mem_append_right _ (by rw [Clone.regs, ite_eq_left h]; exact List.mem_cons_self)), fun o ho ↦ ?_⟩, hf1.mono ?_,
      fun b hb q hq' ↦ hq q (h.own_stk H (List.mem_cons_of_mem _ hb) hq'), fun q hq' ↦ hq q fun hx ↦ H.stk_blocks hx (inl_reg hq'), fun i hi ↦ absurd hi (Nat.not_lt_zero _)⟩
    · rw [ho] at k3
      exact tmpl_word H hrs hl k3
    · unfold Clone.lim
      cases c.slot <;> simp [frOf]
  have r1 := hg _ (.head _)
  have r2 : reg st1.data .rdx = BitVec.ofNat 64 (N - 1) := (hg _ (.tail _ (.head _))).trans (by
    rw [← less_one h0 bN _ buf rfl, ← hlen]
    rfl)
  have r3 : reg st1.data .rcx = BitVec.ofNat 64 (16 * N) := (hg _ (.tail _ (.tail _ (.head _)))).trans (by
    show BinOp.shl.apply .W64 (reg st.data c.lenR) (BitVec.ofNat 64 4) = _
    rw [hlen, shl4_ofNat])
  refine M0.walk H hp (A := c.small) (u := 0) (vs := [src.1, BitVec.ofNat 64 (N - 1), BitVec.ofNat 64 (16 * N)]) hs hsz (by omega) hsl rfl rfl
    ⟨rfl, rfl, rfl⟩ (regs_mem (ex_mem fun p hp' ↦ ?_)) (fun _ h ↦ by cases h) K.small hl.2.2 ⟨trivial, trivial, trivial⟩ hr1
    ⟨⟨turn0 K.sPr.1 K.sPr.2, fun st2 hl2 hr2 M2 ↦ ?_⟩, ⟨turn0 K.sMr.1 K.sMr.2, fun st2 hl2 hr2 M2 ↦ ?_⟩, trivial⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
    rcases hp' with rfl | rfl | rfl
    · exact r1
    · exact r2
    · exact r3
  · have h8 : 9 ≤ N := by
      have := not_eq (show (!CmpOp.ult.apply .W64 (BitVec.ofNat 64 (N - 1)) (BitVec.ofNat 64 8)) = true from hl2.2.1.1)
      rw [ult64, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at this
      have := of_decide_eq_false this
      omega
    have hg := fun p hp ↦ tmpl_reg hl2 (has_reg K.sPr.1 (p := p) (List.mem_append_right _ hp))
    obtain ⟨l, el, l0, l1, l2⟩ : ∃ l, l = (if N % 8 = 0 then 8 else N % 8) ∧ 0 < l ∧ l ≤ 8 ∧ (N - l) % 8 = 0 := ⟨_, rfl, by split <;> omega, by split <;> omega, by split <;> omega⟩
    have e1 := hg _ (.head _)
    have e2 : reg st2.data .rdx = BitVec.ofNat 64 N := (hg _ (.tail _ (.head _))).trans (by
      show BinOp.add.apply .W64 (BitVec.ofNat 64 (N - 1)) (BitVec.ofNat 64 1) = _
      rw [add64, ← BitVec.ofNat_add, Nat.sub_add_cancel h0])
    have e3 := hg _ (.tail _ (.tail _ (.head _)))
    have e4 : reg st2.data .rsi = BitVec.ofNat 64 l := (hg _ (.tail _ (.tail _ (.tail _ (.head _))))).trans (by
      have := low_bits h0
      show (if (!CmpOp.eq.apply .W32 (BinOp.and.apply .W32 (UnOp.trunc.apply .W32 (BinOp.add.apply .W64 (BitVec.ofNat 64 (N - 1)) (BitVec.ofNat 64 1))) (BitVec.ofNat 64 7)) (BitVec.ofNat 64 0)) = true then
        BinOp.and.apply .W32 (UnOp.trunc.apply .W32 (BinOp.add.apply .W64 (BitVec.ofNat 64 (N - 1)) (BitVec.ofNat 64 1))) (BitVec.ofNat 64 7) else BitVec.ofNat 64 8) = _
      rw [this, eq32 (by omega), el]
      by_cases hz : N % 8 = 0 <;> simp [hz])
    refine M2.walk H hp (A := c.part) (u := 0) (vs := [src.1, BitVec.ofNat 64 N, BitVec.ofNat 64 (16 * N), BitVec.ofNat 64 l]) hs hsz (by omega) hsl rfl rfl
      ⟨rfl, rfl, rfl⟩ (regs_mem (ex_mem fun p hp' ↦ ?_)) (fun _ h ↦ by cases h) K.part hl2.2.2 ⟨trivial, trivial⟩ hr2
      ⟨⟨turn0 (by rw [← List.append_assoc]; exact K.pWr.1) K.pWr.2, fun st3 hl3 hr3 M3 ↦ ?_⟩, trivial⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      rcases hp' with rfl | rfl | rfl | rfl
      · exact e1
      · exact e2
      · exact e3
      · exact e4
    have hg := fun p hp ↦ tmpl_reg hl3 (has_reg K.pWr.1 (p := p) hp)
    have hh := fun p hp ↦ hg p (List.mem_append_left _ (List.mem_append_right _ hp))
    have es : BinOp.sub.apply .W64 (BitVec.ofNat 64 N) (BitVec.ofNat 64 l) = BitVec.ofNat 64 (N - l) := sub_ofNat (by omega)
    refine copy_eights (M8 := N - l) K H hp hs hsz hsl (by omega) (fun st' a1 a2 a3 a4 a5 a6 a7 a8 ↦ fromMid (by omega) st' a1 a2 a3 a4 a5 a6 a7 a8) ((N - l) / 8 - 1) 0 st3 (by omega) M3 hl3.2.2
      (hh _ (.head _)) ((hh _ (.tail _ (.head _))).trans es) (hh _ (.tail _ (.tail _ (.head _)))) ((hh _ (.tail _ (.tail _ (.tail _ (.head _))))).trans es) (hh _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))
      ((hh _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))).trans ?_) ((hh _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))).trans ?_)
      (hh _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
      (fun h ↦ hg (.r10, .var 23) (List.mem_append_right _ (by rw [ite_eq_left h]; exact List.mem_cons_self))) hr3
    · show BinOp.add.apply .W64 src.1 (BinOp.shl.apply .W64 (BinOp.sub.apply .W64 (BitVec.ofNat 64 N) (BitVec.ofNat 64 l)) (BitVec.ofNat 64 4)) = _
      rw [es, shl4_ofNat, add64]
    · show BinOp.sub.apply .W64 (reg st.data c.lenR) (BinOp.sub.apply .W64 (BitVec.ofNat 64 N) (BitVec.ofNat 64 l)) = _
      rw [es, hlen, sub_ofNat (by omega)]
  · have hg := fun p hp ↦ tmpl_reg hl2 (has_reg K.sMr.1 (p := p) (List.mem_append_right _ hp))
    refine fromMid (M8 := 0) h0 st2 hl2.2.2 M2 (hg _ (.head _)) (hg _ (.tail _ (.head _))) (hg _ (.tail _ (.tail _ (.head _)))) ((hg _ (.tail _ (.tail _ (.tail _ (.head _))))).trans (BitVec.add_zero _).symm)
      ((hg _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))).trans hlen) hr2

/-- A refused allocation of the code `F`. -/
theorem refused_of {F : List Directive} {i : Nat} {l f : Label} {fails : BitVec 64 → Prop} {st : MachineState} (hm : ((callsIn F 0 F.length).contains (i, some l)) = true) (hl : allocOf.lookup l = some (f, fails))
    (hx : RefusedExit st) (ha : AnsweredVia s0 f (Host.addrOf (k + (i + 1))) fails (fun _ _ ↦ True) st) : StageStop (stageOf F k 0 F.length) s0 st :=
  .lib (c := ⟨f, Host.addrOf (k + (i + 1)), fails, RefusedExit, fun _ _ ↦ True⟩) (List.mem_filterMap.mpr ⟨(i, l), List.mem_map.mpr ⟨(i, some l), List.contains_iff_mem.mp hm, rfl⟩, by simp only [hl, Option.map_some]⟩) hx ha

/-- **A refused allocation of the function**, at the failure's exit: the call at directive `i` of the allocation `l`. -/
theorem refused {i : Nat} {l f : Label} {fails : BitVec 64 → Prop} {st : MachineState} (hm : ((callsIn productsCode 0 productsCode.length).contains (i, some l)) = true) (hl : allocOf.lookup l = some (f, fails))
    (hx : RefusedExit st) (ha : AnsweredVia s0 f (Host.addrOf (k + (i + 1))) fails (fun _ _ ↦ True) st) : ProductsRefused k s0 st := refused_of hm hl hx ha

omit [Host] in
/-- The three calls of `malloc`. -/
theorem clone_sites : ∀ i ∈ [48, 125, 203], ((callsIn productsCode 0 productsCode.length).contains (i, some "malloc@GOTPCREL")) = true :=
  List.all_eq_true.mp (by set_option maxRecDepth 100000 in decide +kernel : ([48, 125, 203].all fun i ↦ (callsIn productsCode 0 productsCode.length).contains (i, some "malloc@GOTPCREL")) = true)

/-- **The copy of a list of `N` runs**, from the call of `malloc`: the allocation is refused, or the runs are in a new block. -/
theorem copied (K : CloneWalks c) (H : Home rt S σ T pool wp tb cell sc blocks rw W m0) (hp : Placed productsCode k) (hmal : MallocSpec rt Sr) (hSr : Sr + 3184 ≤ S) {st : MachineState}
    (h : KeptAt rt S σ T pool wp tb cell sc (depth m0 + 8) blocks W m0 σ' lines' own st.data) (hpc : st.pc = Kraken.label! "malloc") (hret : retOf st.data = Host.addrOf (k + c.ret))
    (hdi : reg st.data .rdi = BitVec.ofNat 64 (16 * N)) (h14 : reg st.data .r14 = src.1)
    (hlen : reg st.data c.lenR = BitVec.ofNat 64 N) (h0 : 0 < N) (hs : src ∈ own) (hsz : 16 * N ≤ src.2) (hsl : ∀ o ∈ c.slot, o + 8 ≤ 3072) (hi : ∃ i ∈ [48, 125, 203], c.ret = i + 1) (hr : Reaches s0 st)
    (stop : ∀ st', ProductsRefused k s0 st' → R st')
    (cont : ∀ st' σ'' buf, st'.pc = Host.addrOf (k + (c.turn + 27)) → MallocAligned (16 * N) buf → Mid rt S σ T pool wp tb cell sc blocks rw W m0 σ'' lines' own c N src.1 buf st.data N st'.data → Reaches s0 st' →
      Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  have b1 := (own_live h hs).2.2.2.1
  have cal : calleeSaved c.otherR = true ∧ calleeSaved c.lenR = true := by
    unfold Clone.otherR Clone.lenR
    cases c.lenR12 <;> exact ⟨rfl, rfl⟩
  refine malloc_step H hmal hSr h hpc (n := 16 * N) (by rw [hdi, BitVec.toNat_ofNat]; omega) (by omega) hr fun st1 σ'' own' hc hk ha ↦ ?_
  have h14' := (ha.regs .r14 rfl).trans h14
  rcases hc with ⟨hx, rfl, why⟩ | ⟨hx, hal, rfl⟩
  · have hrs : c.back.regions (gh m0 c st1.data 0 [src.1]) = frameReg m0 :: [] := rfl
    refine tmpl_walk H hk hp K.back hrs (fun _ hr ↦ by cases hr) .nil (ha.pc.trans hret) (fun p hp' ↦ ?_) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h) (fun _ h ↦ by cases h)
      (fun _ h ↦ by cases h) ⟨rfl, trivial, trivial⟩ (Reaches.refl _) ⟨fun st2 hl hr2 ↦ .done _ (stop _ ?_), fun st2 hl _ ↦ ?_, trivial⟩
    · rcases List.mem_append.mp hp' with hp' | hp'
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
        rcases hp' with rfl | rfl | rfl | rfl | rfl | rfl
        · exact (hk.rsp.trans H.gf0.symm).trans (frame_ptr H hrs 0).symm
        · rfl
        · rfl
        · rfl
        · rfl
        · rfl
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
        rcases hp' with rfl | rfl
        · exact hx
        · exact h14'
    · obtain ⟨i, hi, e⟩ := hi
      refine refused (clone_sites i hi) rfl (.inl ⟨hl.2.2.1, ?_, why⟩) ?_
      · rw [tmpl_reg hl (has_reg K.bNr.1 (p := (.rdi, .lit 8)) (.tail _ (.head _)))]
        exact (by decide : BitVec.ofNat 64 8 ≠ 0)
      · rw [← e, ← hret]
        exact ha.answered _ hx _ hr2
    · refine absurd (eq64 (show CmpOp.eq.apply .W64 (BinOp.and.apply .W64 (0 : BitVec 64) 0) (BitVec.ofNat 64 0) = false from hl.2.1.1)) (by decide)
  · refine copy K H hp hk (ha.pc.trans hret) rfl h14' ((ha.regs _ cal.2).trans hlen) h0 hs hsz hsl ha.reach fun st2 hpc2 M hr2 ↦ ?_
    obtain ⟨g1, g2, g3, g4, g5⟩ := M.regs
    exact cont st2 σ'' _ hpc2 hal ⟨M.kept, ⟨g1.trans (ha.regs .rbp rfl), g2.trans (ha.regs .rbx rfl), g3.trans (ha.regs .r13 rfl), g4.trans (ha.regs _ cal.1), g5.trans (ha.regs _ cal.2)⟩, M.addr,
      (ha.frame.trans M.frame).mono (by rw [List.nil_append]; cases c.slot <;> simp), ha.blocks.trans M.other, fun q hq ↦ (M.written q hq).trans (ha.written q hq id),
      fun i hi ↦ (M.copied i hi).trans (ha.blocks src hs _ (inRange_lt' (by omega)))⟩ hr2

end whole

#guard_axioms copied

end ProverAsm.Bus.X64.Products.Begin
