module

public import ProverX64V3Clmul.Whir.FoldMsg.Task.Checks
public import ProverX64V3Clmul.Whir.FoldMsg.Task.Contract
public import ProverX64V3Clmul.Whir.FoldMsg.Stage.State
public import ProverX64V3Clmul.Whir.AdjacentDots.Terms
public import ProverX64V3Clmul.Ntt.Transpose.CopyArith

/-!
# `fold_and_msg_lsb`'s chunk closure: what its proof keeps at each cut (x86-64)

- `cx`, `good`, `gA`, `regs1`: the run as a stretch of code, its ghosts, and a cut's regions;
- `Mem A F G r m s o buf d`: the stages before `s` are in the chunks, and so are the first `o h` bytes of stage `s` in chunk `h`; with `buf` the stage is in the frame. `Mem.step`: the
  same after writes off these bytes; `Mem.next`: the next stage;
- `PL`, `PC`, `PR`, `PA`, `PH`, `PI`, `PJ`, `PK`, `PF`: the facts at the cuts. `U`, `V`: the sums over the stages before `s`, and over stage `s`.
-/

namespace ProverX64V3Clmul.Whir.FoldMsg.Task

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime ProverAsm.FieldE LeanVM.Parameters
open ProverX64V3Clmul.Whir.AdjacentDots
open ProverX64V3Clmul.Whir.Slots
open ProverX64V3Clmul.KeccakGkr.RowsSums (Sums accW F192sAt f192Byte in_of noWrap_sub noH num_eq nv_lit nv_ite nv_lt)
open ProverX64V3Clmul.Ntt.Transpose (gapOf firstOf firstOf_le and_m64)

set_option Elab.async false

@[expose] public section

variable [Kraken.Labels]

/-- The run entered at `m` as a stretch of code. -/
def cx (A : TaskAt) (S : Nat) (m : MachineData) : Cx := ⟨m, S, 12752, A.R m, A.O⟩

/-- The run's objects by their ghosts. -/
def cst (A : TaskAt) (m : MachineData) : List (Nat × BitVec 64) :=
  [(18, rspOf m + 8#64), (19, A.fl), (20, gotAddr "memcpy"), (30, A.fp), (31, A.bp), (32, BitVec.ofNat 64 A.N), (33, A.rp), (36, if A.stream then 1 else 0)]

/-- **The run's ghosts.** -/
def gA (A : TaskAt) (m : MachineData) (j : Nat) : BitVec 64 := if j < 18 then fixedG m 12752 j else ((cst A m).lookup j).getD 0

/-- A folded table's chunk, and its elements. -/
def ob (A : TaskAt) (h : Bool) : BitVec 64 := if h then A.bc else A.fc
def FD (A : TaskAt) (F G : ℕ → F192) (r : F192) (h : Bool) : ℕ → F192 := foldF (if h then G else F) r A.s

/-- The elements of stage `s`, where they go, and the number of stages. -/
def cnt (A : TaskAt) (s : Nat) : Nat := min 256 (A.n - 256 * s)
def D (A : TaskAt) (h : Bool) (s : Nat) : BitVec 64 := ob A h + BitVec.ofNat 64 (6144 * s)
def tot (A : TaskAt) : Nat := (A.n + 255) / 256

/-- The bytes of stage `s` before the first line of chunk `h`. -/
def fst (A : TaskAt) (h : Bool) (s : Nat) : Nat := firstOf (D A h s).toNat (24 * cnt A s)

/-- The stage's elements in the frame. -/
def Bufs (A : TaskAt) (F G : ℕ → F192) (r : F192) (m : MachineData) (s : Nat) (d : DataMem) : Prop :=
  ∀ h, F192sAt d (gA A m 17 + BitVec.ofNat 64 (bufO h)) (cnt A s) fun i ↦ FD A F G r h (256 * s + i)

/-- **The stages before `s` are in the chunks**, and of stage `s` the first `o h` bytes in chunk `h`. -/
structure Mem (A : TaskAt) (F G : ℕ → F192) (r : F192) (m : MachineData) (s : Nat) (o : Bool → Nat) (buf : Bool) (d : DataMem) : Prop where
  done : ∀ h, F192sAt d (ob A h) (min A.n (256 * s)) (FD A F G r h)
  part : ∀ h, ∀ i < o h, d.get? (D A h s + BitVec.ofNat 64 i) = some (f192Byte (FD A F G r h (256 * s + i / 24)) (i % 24))
  bufs : buf = true → Bufs A F G r m s d

/-- What a copy to the chunk `h` has done when `x` bytes are there, of `n`: the first chunk is before the second. -/
def oo (n : Nat) (h : Bool) (x : Nat) (h' : Bool) : Nat := if h' = h then x else if h then n else 0

/-- The sums over the stages before `s`, and over stage `s`. -/
def U (A : TaskAt) (F G : ℕ → F192) (r : F192) (s : Nat) : Sums := dots (FD A F G r false) (FD A F G r true) (min (A.n / 2) (128 * s))
def V (A : TaskAt) (F G : ℕ → F192) (r : F192) (s : Nat) : Sums :=
  dots (fun i ↦ FD A F G r false (256 * s + i)) (fun i ↦ FD A F G r true (256 * s + i)) (cnt A s / 2)

/-- At every cut. -/
structure Pg (A : TaskAt) (F G : ℕ → F192) (r : F192) (S : Nat) (m : MachineData) (s : Nat) (o : Bool → Nat) (buf : Bool) (g : Nat → BitVec 64) (d : MachineData) : Prop where
  keep : Keep (cx A S m) d
  low : ∀ j < 55, g j = gA A m j
  mem : Mem A F G r m s o buf d.dmem

/-- The registers and words that move with the stage. -/
structure AtL (A : TaskAt) (s : Nat) (g : Nat → BitVec 64) : Prop where
  lt : s < tot A
  g60 : g 60 = BitVec.ofNat 64 (A.n - 256 * s)
  g61 : g 61 = D A true s + BitVec.ofNat 64 56
  g62 : g 62 = -D A true s
  g63 : g 63 = D A false s + BitVec.ofNat 64 56
  g64 : g 64 = -D A false s
  g65 : g 65 = BitVec.ofNat 64 (256 * s)
  g66 : g 66 = BitVec.ofNat 64 (tot A - s)
  g67 : g 67 = D A false s + BitVec.ofNat 64 32
  g68 : g 68 = D A true s + BitVec.ofNat 64 32
  g69 : g 69 = D A true s
  g70 : g 70 = D A false s

/-- **At stage `s`.** -/
structure PL (A : TaskAt) (F G : ℕ → F192) (r : F192) (S : Nat) (m : MachineData) (s : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Pg A F G r S m s (fun _ ↦ 0) false g d where
  at' : AtL A s g
  acc : Acc g 80 (U A F G r s)

/-- What the copies use later. -/
structure Fst (A : TaskAt) (s : Nat) (g : Nat → BitVec 64) : Prop where
  g71 : g 71 = BitVec.ofNat 64 (fst A false s)
  g72 : g 72 = BitVec.ofNat 64 (fst A true s)

/-- **Before the call.** -/
structure PC (A : TaskAt) (F G : ℕ → F192) (r : F192) (S : Nat) (m : MachineData) (h : Bool) (s : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends PL A F G r S m s g d where
  stream : A.stream = h
  g73 : g 73 = BitVec.ofNat 64 (cnt A s)
  g59 : g 59 = BitVec.ofNat 64 (A.s + 512 * s)
  g56 : g 56 = BitVec.ofNat 64 (A.s + 512 * s + 2 * cnt A s)
  plain : h = false → g 57 = D A false s ∧ g 58 = D A true s
  fst : h = true → Fst A s g

/-- **After it.** -/
structure PR (A : TaskAt) (F G : ℕ → F192) (r : F192) (S : Nat) (m : MachineData) (h : Bool) (s : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Pg A F G r S m s (fun _ ↦ if h then 0 else 24 * cnt A s) h g d where
  at' : AtL A s g
  acc : Acc g 80 (U A F G r s)
  out : Acc g 120 (V A F G r s)
  g73 : g 73 = BitVec.ofNat 64 (cnt A s)
  fst : h = true → Fst A s g

/-- **The stage is done.** -/
structure PA (A : TaskAt) (F G : ℕ → F192) (r : F192) (S : Nat) (m : MachineData) (s : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Pg A F G r S m s (fun _ ↦ 24 * cnt A s) false g d where
  at' : AtL A s g
  acc : Acc g 80 (U A F G r s)
  out : Acc g 120 (V A F G r s)

/-- A copy's numbers. -/
structure Cp (A : TaskAt) (F G : ℕ → F192) (r : F192) (h : Bool) (s : Nat) (g : Nat → BitVec 64) : Prop where
  at' : AtL A s g
  acc : Acc g 80 (U A F G r s)
  out : Acc g 120 (V A F G r s)
  fst : Fst A s g
  g74 : g 74 = BitVec.ofNat 64 (Task.fst A h s)
  g75 : g 75 = BitVec.ofNat 64 (24 * cnt A s)
  g76 : g 76 = BitVec.ofNat 64 (24 * cnt A s - Task.fst A h s)
  g77 : g 77 = BitVec.ofNat 64 (256 * s + cnt A s)
  g78 : g 78 = BitVec.ofNat 64 (768 * s)
  g79 : g 79 = D A h s

/-- **In a copy**, `x` bytes copied. -/
structure Py (A : TaskAt) (F G : ℕ → F192) (r : F192) (S : Nat) (m : MachineData) (h : Bool) (s x : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Pg A F G r S m s (oo (24 * cnt A s) h x) true g d where
  cp : Cp A F G r h s g

/-- The bytes of the rest's whole lines. -/
def lns (A : TaskAt) (h : Bool) (s : Nat) : Nat := (24 * cnt A s - fst A h s) - (24 * cnt A s - fst A h s) % 64

/-- **At the loop over the lines.** -/
structure PI (A : TaskAt) (F G : ℕ → F192) (r : F192) (S : Nat) (m : MachineData) (h : Bool) (s : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Py A F G r S m h s (fst A h s) g d where
  pos : 0 < lns A h s
  g102 : g 102 = D A h s + BitVec.ofNat 64 (fst A h s)
  g103 : g 103 = gA A m 17 + BitVec.ofNat 64 (bufO h + 32 + fst A h s)
  g104 : g 104 = D A h s + BitVec.ofNat 64 (32 + fst A h s)
  g105 : g 105 = BitVec.ofNat 64 (lns A h s)

/-- **After it.** -/
structure PJ (A : TaskAt) (F G : ℕ → F192) (r : F192) (S : Nat) (m : MachineData) (h : Bool) (s : Nat) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Py A F G r S m h s (fst A h s + lns A h s) g d where
  g105 : g 105 = BitVec.ofNat 64 (lns A h s)

/-- **All stages are done.** -/
structure PF (A : TaskAt) (F G : ℕ → F192) (r : F192) (S : Nat) (m : MachineData) (g : Nat → BitVec 64) (d : MachineData) : Prop
    extends Pg A F G r S m (tot A) (fun _ ↦ 0) false g d where
  acc : Acc g 80 (dots (FD A F G r false) (FD A F G r true) (A.n / 2))

/-- At a cut of the run. -/
def AtT [Host] (k : Nat) (x : Cx) (B : Cut2) (P : (Nat → BitVec 64) → MachineData → Prop) (st : MachineState) : Prop :=
  ∃ g, At2 k x.m0 12752 x.Out noH B P g st

/-- The read-only regions of every cut. -/
def rosB : List (Nat × Nat) := [(4, 48), (18, 8), (19, 1), (20, 8)]

end

public section

variable [Kraken.Labels] {A : TaskAt} {F G : ℕ → F192} {r : F192} {S : Nat} {m : MachineData} {s : Nat} {h : Bool}

/-! ## The places -/

theorem nums (hp : TaskPre A F G r S m) : 48 * A.n ≤ 2 ^ 64 ∧ 24 * A.N ≤ 2 ^ 64 ∧ 0 < A.n ∧ A.s + 2 * A.n ≤ A.N := by
  have h1 := hp.noWrap.2.2.2.1
  have h2 := hp.le
  have h3 := hp.pos
  unfold NoWrap at h1
  omega

omit [Kraken.Labels] in
theorem cnt_le (hs : s < tot A) : 256 * s + cnt A s ≤ A.n ∧ 0 < cnt A s ∧ cnt A s ≤ 256 ∧ min A.n (256 * s) = 256 * s ∧ min A.n (256 * (s + 1)) = 256 * s + cnt A s := by
  unfold tot at hs
  unfold cnt
  omega

/-- The environment's words. -/
theorem envW (hp : TaskPre A F G r S m) : ∀ j < 6, WordAt m.dmem (A.env + BitVec.ofNat 64 (8 * j)) 8 ([A.fp.toNat, A.N, A.rp.toNat, A.bp.toNat, A.N, A.fl.toNat].getD j 0) := fun j hj ↦ by
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := hp.env
  interval_cases j
  · rw [show A.env + BitVec.ofNat 64 (8 * 0) = A.env from BitVec.add_zero _]; exact e0
  · exact e1
  · exact e2
  · exact e3
  · exact e4
  · exact e5

/-- **The run is a stretch of code.** -/
theorem good (hp : TaskPre A F G r S m) (hS : taskStack ≤ S) : Good (cx A S m) where
  stk := hp.stack
  al := hp.rule.align
  room := show 12752 ≤ S by have : 13672 ≤ S := hS; omega
  df := hp.rule.df
  reads q hq := by
    refine ⟨?_, hp.readOff q hq, fun ho ↦ (hp.offR q ho).1 hq⟩
    rcases hq with hq | hq | hq | hq | hq | (hq | hq | hq) | hq | hq
    · exact Stage.mapped_words (n := 6) (envW hp) hq
    · exact Stage.mapped_words (n := 3) hp.scalar hq
    · have h1 : (q - A.fl).toNat < 1 := hq
      have : q = A.fl := by bv_omega
      show (m.dmem.get? q).isSome
      rw [this, hp.flag]; rfl
    · exact Stage.mapped_els hp.f hq
    · exact Stage.mapped_els hp.b hq
    · exact Stage.mapped_words (n := 4) hp.consts.tab4 hq
    · exact Stage.mapped_words (n := 2) hp.consts.tab2 hq
    · exact BarFix.mapped hp.consts.one.1 hq
    · exact BarFix.mapped hp.got.1 hq
    · exact BarFix.mapped hp.len.1 hq
  owns q hq := ⟨hp.mapped q hq, (hp.offR q hq).2⟩

theorem gA_fixed : Fixed m 12752 (gA A m) := by
  have e : ∀ j < 18, gA A m j = fixedG m 12752 j := fun j hj ↦ ite_eq_left hj
  refine ⟨fun q ↦ (e q.idx (by cases q <;> decide)).trans (fixedG_reg _ _ q), e 16 (by decide), ?_⟩
  rw [e 17 (by decide)]
  exact BitVec.sub_add_cancel _ _

theorem obj_of {a : BitVec 64} {n : Nat} (hw : NoWrap a n) (h0 : 0 < n) (hR : ∀ q, InRange a n q → A.R m q) : Obj (cx A S m) a n := ⟨hw, h0, fun _ hi ↦ hR _ (in_of hw hi)⟩

/-- The regions that every cut has. -/
theorem objB (hp : TaskPre A F G r S m) {g : Nat → BitVec 64} (hl : ∀ j < 55, g j = gA A m j) : ∀ p ∈ rosB, Obj (cx A S m) (g p.1) p.2 := fun p hq ↦ by
  obtain ⟨n1, -, n3, -, -, n6, n7⟩ := hp.noWrap
  simp only [rosB, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · show Obj _ (g 4) 48
    rw [hl 4 (by decide), show gA A m 4 = A.env from (gA_fixed.regs .rsi).trans hp.rsi]
    exact obj_of n1 (by decide) fun _ h ↦ .inl h
  · show Obj _ (g 18) 8
    rw [hl 18 (by decide)]
    exact obj_of (noWrap_sub (o := 8) n7 (by decide) (by decide)).1 (by decide) fun _ h ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))
  · show Obj _ (g 19) 1
    rw [hl 19 (by decide)]; exact obj_of n3 (by decide) fun _ h ↦ .inr (.inr (.inl h))
  · show Obj _ (g 20) 8
    rw [hl 20 (by decide)]; exact obj_of n6 (by decide) fun _ h ↦ .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))

/-- A cut's regions. -/
theorem regs1 (hp : TaskPre A F G r S m) {g : Nat → BitVec 64} (hl : ∀ j < 55, g j = gA A m j) {C : Cut2} (hC : Slots.regsC 12752 C rosB [] = true) : Regs (cx A S m) C g :=
  Regs.of (x := cx A S m) hC (objB hp hl) (fun _ hp ↦ by cases hp) fun _ hp ↦ by cases hp

/-- And at the end, the sums' place. -/
theorem regsF (hp : TaskPre A F G r S m) {g : Nat → BitVec 64} (hl : ∀ j < 55, g j = gA A m j) : Regs (cx A S m) cF g :=
  Regs.of (x := cx A S m) (ros := rosB) (wos := [(5, 96)]) (show Slots.regsC 12752 cF rosB [(5, 96)] = true by decide +kernel) (objB hp hl) (fun p hq ↦ by
    rw [List.mem_singleton.mp hq]
    show WObj _ (g 5) 96
    rw [hl 5 (by decide), show gA A m 5 = A.out from (gA_fixed.regs .rdi).trans hp.rdi]
    exact ⟨hp.noWrapO.2.2, by decide, fun i hi ↦ .inr (.inr (in_of hp.noWrapO.2.2 hi))⟩) fun p hq p' hq' hne ↦ absurd ((List.mem_singleton.mp hq).trans (List.mem_singleton.mp hq').symm) hne

/-- The frame's place. -/
theorem places (hp : TaskPre A F G r S m) (hS : taskStack ≤ S) : (gA A m 17).toNat + 12752 = (rspOf m).toNat ∧ S ≤ (rspOf m).toNat ∧ (rspOf m).toNat + 8 ≤ 2 ^ 64 ∧
    (∀ i < 12760, (gA A m 17 + BitVec.ofNat 64 i).toNat = (gA A m 17).toNat + i) ∧ ∀ q, A.O q → ¬ ((rspOf m).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m).toNat + 8) := by
  have hg := good hp hS
  refine ⟨hg.fb gA_fixed, hg.rsp.1, hg.rsp.2, fun i hi ↦ (hg.frameB gA_fixed hi).2, fun q hq hn ↦ (hp.offR q hq).2 ((hg.scrR q).2 hn)⟩

/-- The chunks' place. -/
theorem obs (hp : TaskPre A F G r S m) (h : Bool) : (ob A h).toNat + 24 * A.n ≤ 2 ^ 64 ∧ (ob A h).toNat % 8 = 0 ∧ (∀ i < 24 * A.n, (ob A h + BitVec.ofNat 64 i).toNat = (ob A h).toNat + i) ∧
    ∀ i < 24 * A.n, A.O (ob A h + BitVec.ofNat 64 i) := by
  have hw : NoWrap (ob A h) (24 * A.n) := by cases h <;> [exact hp.noWrapO.1; exact hp.noWrapO.2.1]
  have hw' : (ob A h).toNat + 24 * A.n ≤ 2 ^ 64 := hw
  refine ⟨hw, by cases h <;> [exact hp.align.1; exact hp.align.2], fun i hi ↦ KeccakGkr.toNat_add_of_lt (by omega), fun i hi ↦ ?_⟩
  cases h
  · exact .inl (in_of hw hi)
  · exact .inr (.inl (in_of hw hi))

omit [Kraken.Labels] in
theorem D_at (A : TaskAt) (h : Bool) (s i : Nat) : D A h s + BitVec.ofNat 64 i = ob A h + BitVec.ofNat 64 (6144 * s + i) := by
  rw [D, BitVec.add_assoc, ← BitVec.ofNat_add]

omit [Kraken.Labels] in
theorem D_next (A : TaskAt) (h : Bool) (s : Nat) : D A h (s + 1) = D A h s + BitVec.ofNat 64 6144 := by rw [D_at]; rfl

/-- A stage's place. -/
theorem Ds (hp : TaskPre A F G r S m) (hs : s < tot A) (h : Bool) : (D A h s).toNat = (ob A h).toNat + 6144 * s ∧ (D A h s).toNat % 8 = 0 ∧ (D A h s).toNat + 24 * cnt A s ≤ 2 ^ 64 ∧
    (∀ i < 24 * cnt A s, (D A h s + BitVec.ofNat 64 i).toNat = (D A h s).toNat + i) ∧ ∀ i < 24 * cnt A s, A.O (D A h s + BitVec.ofNat 64 i) := by
  obtain ⟨o1, o2, o3, o4⟩ := obs hp h
  obtain ⟨c1, c2, -⟩ := cnt_le hs
  have e := o3 (6144 * s) (by omega)
  refine ⟨e, by rw [D, e]; omega, by rw [D, e]; omega, fun i hi ↦ ?_, fun i hi ↦ ?_⟩
  · rw [D_at, o3 _ (by omega), D, e, Nat.add_assoc]
  · rw [D_at]; exact o4 _ (by omega)

theorem obs_ne (hp : TaskPre A F G r S m) {h h' : Bool} (hne : h ≠ h') {i j : Nat} (hi : i < 24 * A.n) (hj : j < 24 * A.n) : ob A h + BitVec.ofNat 64 i ≠ ob A h' + BitVec.ofNat 64 j := fun e ↦ by
  have key : ∀ i < 24 * A.n, ∀ j < 24 * A.n, ob A false + BitVec.ofNat 64 i ≠ ob A true + BitVec.ofNat 64 j := fun i hi j hj e ↦
    ((hp.apart _).1 (in_of hp.noWrapO.1 hi)).1 (by rw [show A.fc + BitVec.ofNat 64 i = ob A true + BitVec.ofNat 64 j from e]; exact in_of hp.noWrapO.2.1 hj)
  cases h <;> cases h' <;> first | exact hne rfl | exact key _ hi _ hj e | exact key _ hj _ hi e.symm

/-! ## The chunks' elements -/

/-- What a step may write: the stack below the byte `L` of the frame, and bytes of stage `s` from `o h` on. -/
@[expose] def May (A : TaskAt) (S : Nat) (m : MachineData) (s : Nat) (o : Bool → Nat) (L : Nat) (q : BitVec 64) : Prop :=
  ((rspOf m).toNat - S ≤ q.toNat ∧ q.toNat < (gA A m 17).toNat + L) ∨ ∃ h i, o h ≤ i ∧ i < 24 * cnt A s ∧ q = D A h s + BitVec.ofNat 64 i

/-- **The same after such writes**, with the new bytes. -/
theorem Mem.step (hp : TaskPre A F G r S m) (hS : taskStack ≤ S) (hs : s < tot A) {o o' : Bool → Nat} {buf buf' : Bool} {d d' : DataMem} {L : Nat} (hM : Mem A F G r m s o buf d)
    (hsm : SameOutside d d' (May A S m s o L)) (hL : L ≤ 12752) (ho : ∀ h, o h ≤ 24 * cnt A s)
    (hnew : ∀ h i, o h ≤ i → i < o' h → d'.get? (D A h s + BitVec.ofNat 64 i) = some (f192Byte (FD A F G r h (256 * s + i / 24)) (i % 24)))
    (hb : buf' = true → (buf = true ∧ L ≤ 416) ∨ Bufs A F G r m s d') : Mem A F G r m s o' buf' d' := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := places hp hS
  obtain ⟨c1, c2, c3, c4, c5⟩ := cnt_le hs
  have key : ∀ h i, i < 6144 * s + o h → d'.get? (ob A h + BitVec.ofNat 64 i) = d.get? (ob A h + BitVec.ofNat 64 i) := fun h i hi ↦ hsm _ fun hw ↦ by
    have := ho h
    obtain ⟨o1, -, o3, o4⟩ := obs hp h
    rcases hw with hw | ⟨h', i', h1, h2, h3⟩
    · exact p5 _ (o4 i (by omega)) ⟨hw.1, by omega⟩
    · rw [D_at] at h3
      by_cases e : h = h'
      · subst e
        have e1 := congrArg BitVec.toNat h3
        rw [o3 i (by omega), o3 _ (by omega)] at e1
        omega
      · exact obs_ne hp e (by omega) (by omega) h3
  refine ⟨fun h j hj i hi ↦ (key h _ (by omega)).trans (hM.done h j hj i hi), fun h i hi ↦ ?_, fun hb' ↦ (hb hb').elim (fun ⟨h1, h2⟩ h j hj i hi ↦ ?_) id⟩
  · by_cases h1 : i < o h
    · rw [D_at, key h _ (by omega), ← D_at]; exact hM.part h i h1
    · exact hnew h i (by omega) hi
  · refine (hsm _ fun hw ↦ ?_).trans (hM.bufs h1 h j hj i hi)
    have hbo : 416 ≤ bufO h ∧ bufO h + 6144 ≤ 12704 := by cases h <;> decide
    have hj' : j < cnt A s := hj
    have hS' : 13672 ≤ S := hS
    have e := p4 (bufO h + (24 * j + i)) (by omega)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at hw
    rcases hw with hw | ⟨h', i', -, h4, h3⟩
    · omega
    · have hO := (Ds hp hs h').2.2.2.2 i' h4
      rw [← h3] at hO
      exact p5 _ hO (by omega)

/-- And the rest of memory. -/
theorem keep_step (hp : TaskPre A F G r S m) (hS : taskStack ≤ S) (hs : s < tot A) {o : Bool → Nat} {d d' : MachineData} {L : Nat} (hK : Keep (cx A S m) d)
    (hsm : SameOutside d.dmem d'.dmem (May A S m s o L)) (hL : L ≤ 12752) (hdf : d'.df = false) : Keep (cx A S m) d' := by
  obtain ⟨p1, -⟩ := places hp hS
  refine ⟨hdf, fun q hq ↦ (hsm q fun hw ↦ hq ?_).trans (hK.2 q hq)⟩
  rcases hw with hw | ⟨h, i, -, h2, rfl⟩
  · exact .inl (((good hp hS).scr q).2 ⟨hw.1, show q.toNat < (rspOf m).toNat by omega⟩)
  · exact .inr ((Ds hp hs h).2.2.2.2 i h2)

/-- **The next stage.** -/
theorem Mem.next (hs : s < tot A) {buf : Bool} {d : DataMem} (hM : Mem A F G r m s (fun _ ↦ 24 * cnt A s) buf d) : Mem A F G r m (s + 1) (fun _ ↦ 0) false d := by
  obtain ⟨c1, c2, c3, c4, c5⟩ := cnt_le hs
  refine ⟨fun h j hj i hi ↦ ?_, fun _ i hi ↦ absurd hi (Nat.not_lt_zero _), fun hb ↦ by cases hb⟩
  rw [c5] at hj
  by_cases h1 : j < 256 * s
  · exact hM.done h j (by omega) i hi
  · have := hM.part h (24 * (j - 256 * s) + i) (by omega)
    rwa [D_at, show 6144 * s + (24 * (j - 256 * s) + i) = 24 * j + i by omega, show (24 * (j - 256 * s) + i) / 24 = j - 256 * s by omega,
      show (24 * (j - 256 * s) + i) % 24 = i by omega, show 256 * s + (j - 256 * s) = j by omega] at this

/-- The start. -/
theorem Mem.zero {d : DataMem} : Mem A F G r m 0 (fun _ ↦ 0) false d :=
  ⟨fun _ j hj ↦ absurd hj (by omega), fun _ i hi ↦ absurd hi (Nat.not_lt_zero _), fun hb ↦ by cases hb⟩

omit [Kraken.Labels] in
theorem oo_le {n x : Nat} (hx : x ≤ n) (h h' : Bool) : oo n h x h' ≤ n := by
  unfold oo
  split
  · exact hx
  · split <;> omega

omit [Kraken.Labels] in
theorem oo_none (n : Nat) : (fun _ ↦ 0 : Bool → Nat) = oo n false 0 := funext fun h ↦ by cases h <;> rfl
omit [Kraken.Labels] in
theorem oo_mid (n : Nat) : oo n false n = oo n true 0 := funext fun h ↦ by cases h <;> rfl
omit [Kraken.Labels] in
theorem oo_all (n : Nat) : oo n true n = fun _ ↦ n := funext fun h ↦ by cases h <;> rfl

/-! ## The sums -/

omit [Kraken.Labels] in
theorem U_next (hs : s < tot A) : U A F G r (s + 1) = sxor (U A F G r s) (V A F G r s) := by
  unfold tot at hs
  unfold U V cnt
  rw [show min (A.n / 2) (128 * s) = 128 * s by omega, show min (A.n / 2) (128 * (s + 1)) = 128 * s + min 256 (A.n - 256 * s) / 2 by omega, show 256 * s = 2 * (128 * s) by omega, dots_add]

omit [Kraken.Labels] in
theorem U_last : U A F G r (tot A) = dots (FD A F G r false) (FD A F G r true) (A.n / 2) := by
  unfold U tot
  rw [show min (A.n / 2) (128 * ((A.n + 255) / 256)) = A.n / 2 by omega]

omit [Kraken.Labels] in
/-- The fold of a stage is the fold of the chunk from its first element on. -/
theorem foldF_stage (X : ℕ → F192) (r : F192) (s j : ℕ) : foldF X r (A.s + 512 * s) j = foldF X r A.s (256 * s + j) := by
  unfold foldF
  rw [show A.s + 512 * s + 2 * j = A.s + 2 * (256 * s + j) by omega]

/-! ## The values -/

section
variable {env : Env}

theorem nv_shl32' {a : Sym} {x n : Nat} (ha : a.eval env = BitVec.ofNat 64 x) (hx : x < 2 ^ 20) (hn : n < 8) : (Sym.bin .shl .W32 a (.lit n)).eval env = BitVec.ofNat 64 (x * 2 ^ n) := by
  show BinOp.apply .shl .W32 (a.eval env) (BitVec.ofNat 64 n) = _
  simp only [BinOp.apply, low, ext, Width.bits, shiftCount_lit .W32 n (show n < 32 by omega), ha]
  apply BitVec.eq_of_toNat_eq
  have h1 : x * 2 ^ n ≤ 2 ^ 20 * 2 ^ 7 := Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) (by omega))
  simp only [BitVec.toNat_setWidth, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  rw [Nat.mod_eq_of_lt (show x < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show x < 2 ^ 32 by omega)]
  omega

/-- A number with `c` taken away, added as `2 ^ 64 - c`. -/
theorem nv_neg {a : Nat} {x c : Nat} (ha : env.vars a = BitVec.ofNat 64 x) (hc : c ≤ x) (hx : x < 2 ^ 64) : (negS c a).eval env = BitVec.ofNat 64 (x - c) := by
  show BinOp.apply .add .W64 (BitVec.ofNat 64 (2 ^ 64 - c)) (env.vars a) = _
  simp only [BinOp.apply, low_W64, ext_W64, ha]
  apply BitVec.eq_of_toNat_eq
  show (BitVec.ofNat 64 (2 ^ 64 - c) + BitVec.ofNat 64 x : BitVec 64).toNat = (BitVec.ofNat 64 (x - c) : BitVec 64).toNat
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem neg_ev {a : Sym} {B : BitVec 64} (ha : a.eval env = B) : (Sym.un .neg .W64 a).eval env = -B := by
  show UnOp.apply .neg .W64 (a.eval env) = _
  simp only [UnOp.apply, low_W64, ext_W64, ha]

theorem and_ev {a : Sym} {B : BitVec 64} (ha : a.eval env = B) : (lineS a).eval env = B &&& BitVec.ofNat 64 18446744073709551552 := by
  show BinOp.apply .and .W64 (a.eval env) _ = _
  simp only [BinOp.apply, low_W64, ext_W64, ha]; rfl

theorem add_ev {a b : Sym} {x y : BitVec 64} (ha : a.eval env = x) (hb : b.eval env = y) : (add a b).eval env = x + y := by
  show BinOp.apply .add .W64 (a.eval env) (b.eval env) = _
  simp only [BinOp.apply, low_W64, ext_W64, ha, hb]

theorem sub_ev {a b : Sym} {x y : BitVec 64} (ha : a.eval env = x) (hb : b.eval env = y) : (Sym.bin .sub .W64 a b).eval env = x - y := by
  show BinOp.apply .sub .W64 (a.eval env) (b.eval env) = _
  simp only [BinOp.apply, low_W64, ext_W64, ha, hb]

omit [Kraken.Labels] in
/-- The bytes up to the next line. -/
theorem gap_bv {d : BitVec 64} (ha : d.toNat % 8 = 0) : ((d + BitVec.ofNat 64 56) &&& BitVec.ofNat 64 18446744073709551552) - d = BitVec.ofNat 64 (gapOf d.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have hd := d.isLt
  rw [BitVec.toNat_sub, BitVec.toNat_and, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 18446744073709551552 < 2 ^ 64 by decide),
    and_m64 (Nat.mod_lt _ (by decide))]
  unfold gapOf
  rw [Nat.mod_eq_of_lt (show (64 - d.toNat % 64) % 64 < 2 ^ 64 by omega)]
  omega

/-- The bytes before the first line, from the stage's bytes and those up to the next line. -/
theorem fst_ev {a b : Sym} {d : BitVec 64} {n : Nat} (ha : a.eval env = BitVec.ofNat 64 n) (hb : b.eval env = BitVec.ofNat 64 (gapOf d.toNat)) (hn : n < 2 ^ 64) :
    (mns a b).eval env = BitVec.ofNat 64 (firstOf d.toNat n) := by
  have hg : gapOf d.toNat < 64 := by unfold gapOf; omega
  refine (nv_ite (nv_lt ha hb hn (by omega)) ha hb).trans (num_eq ?_)
  unfold firstOf
  split <;> omega

end

end

end ProverX64V3Clmul.Whir.FoldMsg.Task
