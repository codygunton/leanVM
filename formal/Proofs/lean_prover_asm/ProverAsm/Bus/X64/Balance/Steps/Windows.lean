module

public import ProverAsm.Bus.X64.Balance.Steps.Clone

/-!
# `prove_balance`'s groups: `filled` holds the model's group

The model's group of a shape (`group`) is `filledOf` of its blocks sorted by offset: the first block, then per window
of two the delta of the pair or the second block, whichever has fewer terms. The code builds it in `filled`'s
`Vec<LeafBlock>` at `2088(%rsp)` (capacity, buffer, length: ghosts 1260 to 1262): the clone of `group[0]` written at
1936, then one block per window (1993 to 1985).

`FilledIn`: `filled`'s buffer and its blocks' terms' buffers are blocks of `Lf`, the blocks `filled` owns, the buffer
holding the model's blocks.

- `e1936_1958`: one block, `filled` done (`Q1958`).
- `e1936_1993`: more, the first window next (`Q1993`), the pair read through region 7 at the group's buffer.
-/

namespace ProverAsm.Bus.X64.Balance.Steps

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Contract.Bus.Balance ProverAsm.Bus.X64 ProverAsm.Bus.X64.Balance ProverAsm.Bus.X64.Balance.Forms
open ProverAsm.Contract.Bus.Callees (TermAt TermsAt LeafBlockAt)
open ProverAsm.Model.Bus.Leaves (LeafBlock)
open ProverAsm.Contract.Sort (ElemsAt)
open ProverAsm.Bus.X64.LayoutOf.DyingNext (load_usize)

@[expose] public section

/-! ## The model's group -/

/-- **`filled`, as the model builds it**: the first block, then per window of two the pair's delta or its second
block, whichever has fewer terms. -/
def filledOf : List LeafBlock → List LeafBlock
  | [] => []
  | b :: bs => b :: ((b :: bs).zip bs).map fun p =>
      let d := p.1.delta p.2
      if d.terms.size < p.2.terms.size then d else p.2

/-- **The model's group** is `filledOf` of the shape's blocks sorted by offset. -/
theorem group_eq (blocks : List LeafBlock) (shape : Nat × Nat) :
    Model.Bus.Leaves.group blocks shape = filledOf ((blocks.filter fun b ↦ (b.kappa, b.rows) = shape).mergeSort
      fun a b ↦ decide (a.offset ≤ b.offset)) := by
  unfold Model.Bus.Leaves.group
  generalize List.mergeSort _ _ = l
  cases l <;> rfl

theorem filledOf_length (bs : List LeafBlock) : (filledOf bs).length = bs.length := by
  cases bs with
  | nil => rfl
  | cons b bs => simp [filledOf]

/-- `filled`'s first block is the group's first. -/
theorem filledOf_take_one {bs : List LeafBlock} (h : 0 < bs.length) :
    (filledOf bs).take 1 = [bs.getD 0 default] := by
  cases bs with
  | nil => exact absurd h (Nat.lt_irrefl 0)
  | cons b bs => rfl

/-! ## `filled`'s blocks -/

/-- **`filled`'s blocks** `Lf`: its buffer `fp` of capacity `fcap` one of them, holding `fs`; block `j`'s terms at
`tp`, their capacity `tc` its first word, their buffer one of `Lf` apart from `filled`'s unless `tc = 0`. -/
def FilledIn (Lf : List (BitVec 64 × Nat)) (d : DataMem) (fp : BitVec 64) (fcap : Nat) (fs : List LeafBlock) :
    Prop :=
  (fp, 88 * fcap) ∈ Lf ∧ fs.length ≤ fcap ∧
    ∀ j (h : j < fs.length), ∃ tp tc, LeafBlockAt d (off fp (88 * j)) tp fs[j] ∧ UsizeAt d (off fp (88 * j)) tc ∧
      fs[j].terms.size ≤ tc ∧ (tc = 0 ∨ (tp, 48 * tc) ∈ Lf ∧ Apart tp (48 * tc) fp (88 * fcap))

/-- `filled`'s blocks where memory agrees on their bytes. -/
theorem FilledIn.keep {Lf : List (BitVec 64 × Nat)} {d d' : DataMem} {fp : BitVec 64} {fcap : Nat}
    {fs : List LeafBlock} (h : FilledIn Lf d fp fcap fs) (hnw : ∀ x ∈ Lf, NoWrap x.1 x.2)
    (hk : ∀ q, InBlk Lf q → d'.get? q = d.get? q) : FilledIn Lf d' fp fcap fs := by
  obtain ⟨hm, hle, hb⟩ := h
  refine ⟨hm, hle, fun j hj => ?_⟩
  obtain ⟨tp, tc, hlb, hu, hn, htc⟩ := hb j hj
  have hfw := hnw _ hm
  unfold NoWrap at hfw
  dsimp only at hfw
  have hin : InL Lf (off fp (88 * j)) 88 :=
    ⟨_, hm, by dsimp only; rw [off_toNat (by omega)]; omega, by dsimp only; rw [off_toNat (by omega)]; omega⟩
  have ha := hin.agree (by unfold NoWrap; rw [off_toNat (by omega)]; omega) hk
  refine ⟨tp, tc, lb_agree hlb ha ?_, usize_move hu (ha.head (by omega)), hn, htc⟩
  rcases htc with h0 | htm
  · intro o ho
    omega
  · have htw := hnw _ htm.1
    exact (InL.agree ⟨_, htm.1, Nat.le_refl _, by dsimp only; omega⟩
      (by unfold NoWrap at htw ⊢; dsimp only at htw; omega) hk)

/-! ## The facts -/

/-- **`filled` done** (1958): the group's `Vec` (`GS'`) of capacity `cap` at `96(%rsp)` (1012), its buffer to free;
`filled` the model's group (`filledOf`) in the blocks `Lf`, its length at `2104(%rsp)` (1262). -/
def Q1958 : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w i Ln ns p ks cap xs bs tq Lf L1, L = Lf ++ L1 ∧ GS' L1 g d w i Ln ns p ks cap xs bs tq ∧
    g 1012 = BitVec.ofNat 64 cap ∧ FilledIn Lf d.dmem (g 1261) (g 1260).toNat (filledOf bs) ∧
    g 1262 = BitVec.ofNat 64 bs.length

/-- **Window `j`** (1993): `filled` the model's group's first `j + 1` blocks; region 7 (ghost 114) the pair at
`group[j]` in the group's buffer, its address also at `104(%rsp)` (1013); `n - j` at `608(%rsp)` (1076). -/
def Q1993 : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w i Ln ns p ks cap xs bs tq Lf L1 j, L = Lf ++ L1 ∧ GS' L1 g d w i Ln ns p ks cap xs bs tq ∧
    g 1012 = BitVec.ofNat 64 cap ∧ FilledIn Lf d.dmem (g 1261) (g 1260).toNat ((filledOf bs).take (j + 1)) ∧
    g 1262 = BitVec.ofNat 64 (j + 1) ∧ j + 1 < bs.length ∧ g 114 = off (g 1020) (8 * j) ∧ g 1013 = g 114 ∧
    g 1076 = BitVec.ofNat 64 (bs.length - j)

/-- **Window `j`'s pair read** (1995): as at 1993; regions 7 and 8 (ghosts 115, 116) at `group[j]` and `group[j + 1]`. -/
def Q1995 : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w i Ln ns p ks cap xs bs tq Lf L1 j, L = Lf ++ L1 ∧ GS' L1 g d w i Ln ns p ks cap xs bs tq ∧
    g 1012 = BitVec.ofNat 64 cap ∧ FilledIn Lf d.dmem (g 1261) (g 1260).toNat ((filledOf bs).take (j + 1)) ∧
    g 1262 = BitVec.ofNat 64 (j + 1) ∧ j + 1 < bs.length ∧ g 1013 = off (g 1020) (8 * j) ∧
    g 1076 = BitVec.ofNat 64 (bs.length - j) ∧ g 115 = BitVec.ofNat 64 (xs.getD j 0) ∧
    g 116 = BitVec.ofNat 64 (xs.getD (j + 1) 0)

/-- The ghosts window `j`'s facts read. -/
def winG : List Nat := gsG' ++ [1012, 1013, 1076, 1260, 1261, 1262]

/-- **The delta's terms** `ts`, a `Vec` of capacity `tc` at `tp`: their buffer the block `Ld` unless `tc = 0` (then
the dangling `8`). -/
def DeltaT (Ld : List (BitVec 64 × Nat)) (d : DataMem) (tp : BitVec 64) (tc : Nat)
    (ts : Array Model.Bus.Leaves.Term) : Prop :=
  ts.size ≤ tc ∧ 48 * tc < 2 ^ 64 ∧ ((tc = 0 ∧ Ld = [] ∧ tp = BitVec.ofNat 64 8) ∨
    (0 < tc ∧ Ld = [(tp, 48 * tc)] ∧ tp ≠ 0 ∧ tp.toNat % 8 = 0)) ∧
    ∀ t (h : t < ts.size), TermAt d (off tp (48 * t)) ts[t]

/-- The delta's terms where memory agrees on `Ld`'s bytes. -/
theorem DeltaT.keep {Ld : List (BitVec 64 × Nat)} {d d' : DataMem} {tp : BitVec 64} {tc : Nat}
    {ts : Array Model.Bus.Leaves.Term} (h : DeltaT Ld d tp tc ts) (hnw : ∀ x ∈ Ld, NoWrap x.1 x.2)
    (hk : ∀ q, InBlk Ld q → d'.get? q = d.get? q) : DeltaT Ld d' tp tc ts := by
  obtain ⟨hs, h48, hb, ht⟩ := h
  refine ⟨hs, h48, hb, termbuf_move ht fun o ho => hk _ ?_⟩
  rcases hb with ⟨h0, -⟩ | ⟨-, rfl, -⟩
  · omega
  · exact InL.byte ⟨_, List.mem_singleton_self _, Nat.le_refl _, by dsimp only; omega⟩
      (hnw _ (List.mem_singleton_self _)) (by omega)

/-- **Window `j`'s delta started** (2023): as at 1995, `group[j]`'s address at `240(%rsp)` (1029); region 7 (116) at
`group[j + 1]`; the delta's terms `group[j]`'s, a `Vec` at `280(%rsp)` (capacity 1034, buffer 1035), its length in
ghost 32, also its capacity; its buffer also in RBX (31). -/
def Q2023 : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w i Ln ns p ks cap xs bs tq Ld Lf L1 j, L = Ld ++ Lf ++ L1 ∧ GS' L1 g d w i Ln ns p ks cap xs bs tq ∧
    g 1012 = BitVec.ofNat 64 cap ∧ FilledIn Lf d.dmem (g 1261) (g 1260).toNat ((filledOf bs).take (j + 1)) ∧
    g 1262 = BitVec.ofNat 64 (j + 1) ∧ j + 1 < bs.length ∧ g 1013 = off (g 1020) (8 * j) ∧
    g 1076 = BitVec.ofNat 64 (bs.length - j) ∧ g 1029 = BitVec.ofNat 64 (xs.getD j 0) ∧
    g 116 = BitVec.ofNat 64 (xs.getD (j + 1) 0) ∧ DeltaT Ld d.dmem (g 1035) (g 1034).toNat (bs.getD j default).terms ∧
    g 32 = BitVec.ofNat 64 (bs.getD j default).terms.size ∧ g 31 = g 1035 ∧ g 1034 = g 32

/-- **`group[j]`'s terms' copy, `__rust_alloc(48 n, 8)`** (2007): as at 1995 but region 7 and 8, `group[j]`'s
address at `240(%rsp)` (1029); the alignment in RSI (31), the size in RDI (32); the terms' buffer in R12 (33), `n` in
R13 (34), `48 n` in R14 (35), `group[j + 1]`'s address in R15 (36). -/
def Q2007 : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w i Ln ns p ks cap xs bs tq Lf L1 j, L = Lf ++ L1 ∧ GS' L1 g d w i Ln ns p ks cap xs bs tq ∧
    g 1012 = BitVec.ofNat 64 cap ∧ FilledIn Lf d.dmem (g 1261) (g 1260).toNat ((filledOf bs).take (j + 1)) ∧
    g 1262 = BitVec.ofNat 64 (j + 1) ∧ j + 1 < bs.length ∧ g 1013 = off (g 1020) (8 * j) ∧
    g 1076 = BitVec.ofNat 64 (bs.length - j) ∧ g 1029 = BitVec.ofNat 64 (xs.getD j 0) ∧
    0 < (bs.getD j default).terms.size ∧ g 31 = BitVec.ofNat 64 8 ∧
    g 32 = BitVec.ofNat 64 (48 * (bs.getD j default).terms.size) ∧ g 33 = tq j ∧
    g 34 = BitVec.ofNat 64 (bs.getD j default).terms.size ∧
    g 35 = BitVec.ofNat 64 (48 * (bs.getD j default).terms.size) ∧ g 36 = BitVec.ofNat 64 (xs.getD (j + 1) 0)

/-- **After it** (2008): its result in RAX (31), the newest block unless null; the terms' buffer in R12 (32), `n` in
R13 (33), `48 n` in R14 (34), `group[j + 1]`'s address in R15 (35). -/
def Q2008 : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w i Ln ns p ks cap xs bs tq Lf L1 j, L = got (g 31) (48 * (bs.getD j default).terms.size) ++ Lf ++ L1 ∧
    GS' L1 g d w i Ln ns p ks cap xs bs tq ∧
    g 1012 = BitVec.ofNat 64 cap ∧ FilledIn Lf d.dmem (g 1261) (g 1260).toNat ((filledOf bs).take (j + 1)) ∧
    g 1262 = BitVec.ofNat 64 (j + 1) ∧ j + 1 < bs.length ∧ g 1013 = off (g 1020) (8 * j) ∧
    g 1076 = BitVec.ofNat 64 (bs.length - j) ∧ g 1029 = BitVec.ofNat 64 (xs.getD j 0) ∧
    0 < (bs.getD j default).terms.size ∧ (g 31).toNat % 8 = 0 ∧ g 32 = tq j ∧
    g 33 = BitVec.ofNat 64 (bs.getD j default).terms.size ∧
    g 34 = BitVec.ofNat 64 (48 * (bs.getD j default).terms.size) ∧ g 35 = BitVec.ofNat 64 (xs.getD (j + 1) 0)

/-- **`memcpy(new, terms, 48 n)`** (2016): the new buffer in RDI (34), the newest block, also the delta's terms'
buffer at `288(%rsp)` (1035) of capacity `n` (1034) and in RBX (31); `48 n` in RDX (32), the terms' buffer in RSI
(33), `n` in R13 (35), `group[j + 1]`'s address in R15 (36). -/
def Q2016 : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w i Ln ns p ks cap xs bs tq Lf L1 j, L = (g 34, 48 * (bs.getD j default).terms.size) :: Lf ++ L1 ∧
    GS' L1 g d w i Ln ns p ks cap xs bs tq ∧
    g 1012 = BitVec.ofNat 64 cap ∧ FilledIn Lf d.dmem (g 1261) (g 1260).toNat ((filledOf bs).take (j + 1)) ∧
    g 1262 = BitVec.ofNat 64 (j + 1) ∧ j + 1 < bs.length ∧ g 1013 = off (g 1020) (8 * j) ∧
    g 1076 = BitVec.ofNat 64 (bs.length - j) ∧ g 1029 = BitVec.ofNat 64 (xs.getD j 0) ∧
    0 < (bs.getD j default).terms.size ∧ g 34 ≠ 0 ∧ (g 34).toNat % 8 = 0 ∧ g 1035 = g 34 ∧
    g 1034 = BitVec.ofNat 64 (bs.getD j default).terms.size ∧ g 33 = tq j ∧
    g 32 = BitVec.ofNat 64 (48 * (bs.getD j default).terms.size) ∧
    g 35 = BitVec.ofNat 64 (bs.getD j default).terms.size ∧ g 36 = BitVec.ofNat 64 (xs.getD (j + 1) 0) ∧ g 31 = g 34

/-- **`group[j]`'s terms copied** (2017): the delta's terms `group[j]`'s, in the newest block, its buffer also in
RBX (31); `n` in R13 (32), also the capacity, `group[j + 1]`'s address in R15 (33). -/
def Q2017 : RtState → List (BitVec 64 × Nat) → (Nat → BitVec 64) → MachineData → Prop := fun _ L g d =>
  ∃ w i Ln ns p ks cap xs bs tq Ld Lf L1 j, L = Ld ++ Lf ++ L1 ∧ GS' L1 g d w i Ln ns p ks cap xs bs tq ∧
    g 1012 = BitVec.ofNat 64 cap ∧ FilledIn Lf d.dmem (g 1261) (g 1260).toNat ((filledOf bs).take (j + 1)) ∧
    g 1262 = BitVec.ofNat 64 (j + 1) ∧ j + 1 < bs.length ∧ g 1013 = off (g 1020) (8 * j) ∧
    g 1076 = BitVec.ofNat 64 (bs.length - j) ∧ g 1029 = BitVec.ofNat 64 (xs.getD j 0) ∧
    DeltaT Ld d.dmem (g 1035) (g 1034).toNat (bs.getD j default).terms ∧
    g 32 = BitVec.ofNat 64 (bs.getD j default).terms.size ∧ g 33 = BitVec.ofNat 64 (xs.getD (j + 1) 0) ∧
    g 31 = g 1035 ∧ g 1034 = g 32

/-- `memcpy(new, terms, 48 n)` at 2016, back at 2017. -/
def copyCallD : CallB :=
  { B := c2017, p := 7, res := [], σ := some [(32, .var 35), (33, .var 36)], ws := some [⟨0, 0, 8, .retAddr⟩],
    args := [(.rdi, .var 34), (.rsi, .var 33), (.rdx, .var 32)] }

/-! ## The clone written -/

/-- The writes of the edges out of 1936. -/
def clone1936W : List Write :=
  cloneW ++ [⟨0, 1408, 8, .var 1035⟩, ⟨0, 1400, 8, .var 1034⟩, ⟨0, 1416, 8, .var 1036⟩]


/-- The onto byte copied: `trunc (zext b)` of a loaded byte. -/
theorem onto_copy [Kraken.Labels] {env : Env} {r : Nat} {b : BitVec 64} {n : Nat} (hb : env.regions[r]? = some (b, n))
    {o : Bool} (h : BytesAt env.mem0 (off b 80) [if o then 1 else 0]) :
    (List.range 1).map (Sym.byteOf ((Sym.un .trunc .W8 (.un (.zext .W8) .W32 (.load r 80 1))).eval env)) =
      [if o then 1 else 0] := by
  show [Sym.byteOf (UnOp.apply .trunc .W8 (UnOp.apply (.zext .W8) .W32 (env.load r 80 1))) 0] = _
  rw [Env.load_of_bytesAt (bs := [if o then 1 else 0]) (n := 1) rfl (by rw [Env.base_eq hb]; exact h)]
  cases o <;> decide

section
variable [Kraken.Labels] {env : Env} {Sy : SState} {dm : MachineData}

/-- **The clone at region 8**, from `clone1936W`: `group[0]`'s fields, its terms at `tp` (`TermsCopy`, kept). -/
theorem clone_at (hm : Match env Sy dm) (hws : Sy.mem = clone1936W) {b8 : BitVec 64}
    (hb8 : env.regions[8]? = some (b8, 88)) {b7 : BitVec 64} {n7 : Nat} (hb7 : env.regions[7]? = some (b7, n7))
    {lb : LeafBlock} (hon : BytesAt env.mem0 (off b7 80) [if lb.onto then 1 else 0]) {tp : BitVec 64}
    (hn : 48 * lb.terms.size < 2 ^ 64) (htp0 : tp ≠ 0) (htp8 : tp.toNat % 8 = 0)
    (hcp : TermsCopy dm.dmem tp lb) (h32 : env.vars 32 = BitVec.ofNat 64 lb.terms.size) (h33 : env.vars 33 = tp)
    (h60 : env.vars 60 = BitVec.ofNat 64 lb.terms.size) (h61 : env.vars 61 = BitVec.ofNat 64 lb.side)
    (h62 : env.vars 62 = BitVec.ofNat 64 lb.offset) (h63 : env.vars 63 = BitVec.ofNat 64 lb.kappa)
    (h31 : env.vars 31 = BitVec.ofNat 64 lb.rows)
    (hc : ∀ k < 3, env.vars (1034 + k) = BitVec.ofNat 64 (limbW lb.constPart k)) {d0 : DataMem} {a0 tq : BitVec 64}
    (hsrc : LeafBlockAt d0 a0 tq lb) :
    LeafBlockAt dm.dmem b8 tp lb ∧ UsizeAt dm.dmem b8 lb.terms.size := by
  have hw : ∀ w ∈ clone1936W, Newest Sy.mem w = true := fun w hw => by
    rw [hws]; revert w; decide
  have e : ∀ o, off b8 o = b8 + BitVec.ofNat 64 o := fun _ => rfl
  have u : ∀ {o : Nat} {v : Sym}, o + 8 ≤ 88 → ⟨8, o, 8, v⟩ ∈ clone1936W → UsizeAt dm.dmem (off b8 o) (v.eval env).toNat :=
    fun ho hv => usize_w hm hb8 ho (hw _ hv)
  have hlt : ∀ {x : Nat}, x < 2 ^ 64 → (BitVec.ofNat 64 x).toNat = x := fun h => toNat_ofNat_lt h
  have hrs : lb.rows < 2 ^ 64 ∧ lb.side < 2 ^ 64 ∧ lb.offset < 2 ^ 64 ∧ lb.kappa < 2 ^ 64 :=
    ⟨hsrc.2.2.2.2.1.1, hsrc.2.1.1, hsrc.2.2.1.1, hsrc.2.2.2.1.1⟩
  have hcap := u (o := 0) (v := .var 32) (by decide) (by simp [clone1936W, cloneW])
  have hptr := u (o := 8) (v := .var 33) (by decide) (by simp [clone1936W, cloneW])
  have hlen := u (o := 16) (v := .var 60) (by decide) (by simp [clone1936W, cloneW])
  simp only [Sym.eval, h32, h33, h60, hlt (show lb.terms.size < 2 ^ 64 by omega)] at hcap hptr hlen
  rw [off, BitVec.add_zero] at hcap
  refine ⟨⟨⟨⟨lb.terms.size, hcap, hptr, hlen, Nat.le_refl _, by omega, htp0, htp8⟩, hcp⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩, hcap⟩
  · have := u (o := 24) (v := .var 61) (by decide) (by simp [clone1936W, cloneW])
    simpa only [Sym.eval, h61, hlt hrs.2.1] using this
  · have := u (o := 32) (v := .var 62) (by decide) (by simp [clone1936W, cloneW])
    simpa only [Sym.eval, h62, hlt hrs.2.2.1] using this
  · have := u (o := 40) (v := .var 63) (by decide) (by simp [clone1936W, cloneW])
    simpa only [Sym.eval, h63, hlt hrs.2.2.2] using this
  · have := u (o := 48) (v := .var 31) (by decide) (by simp [clone1936W, cloneW])
    simpa only [Sym.eval, h31, hlt hrs.1] using this
  · refine usize_e fun k hk => ?_
    rw [off_off]
    have hv : ⟨8, 56 + 8 * k, 8, .var (1034 + k)⟩ ∈ clone1936W := by
      interval_cases k <;> simp [clone1936W, cloneW]
    have := u (o := 56 + 8 * k) (v := .var (1034 + k)) (by omega) hv
    simpa only [Sym.eval, hc k hk, hlt (limbW_lt _ k)] using this
  · have := hm.bytesAt_write hb8 (o := 80) (n := 1) (v := .un .trunc .W8 (.un (.zext .W8) .W32 (.load 7 80 1)))
      (by decide) fun t ht => by
        have := List.all_eq_true.mp (hw ⟨8, 80, 1, .un .trunc .W8 (.un (.zext .W8) .W32 (.load 7 80 1))⟩
          (by simp [clone1936W, cloneW])) t (List.mem_range.mpr ht)
        simpa using this
    rw [onto_copy hb7 hon] at this
    exact this

end

section
variable [Host] {rt : Runtime} {S Sr : Nat} {σ0 : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {a : BalanceArgs} {m0 : MachineData} {k : Nat}

/-- **The clone written** (out of 1936): `filled`'s blocks the clone's terms' and its buffer, holding `group[0]`; the
group's facts kept. -/
theorem clone_written (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st st' : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1936 (BaseB rt S σ0 m0 a c1936 Q1936) g st)
    {σ : RtState} {L : List (BitVec 64 × Nat)} (hs' : StateB rt σ0 m0 a σ L st'.data)
    (hreg : RegOk σ0 S m0 c1936 entryB g L) (hq : Q1936 σ L g st.data) {Sy : SState}
    (hm : Match (c1936.envAt k g st.data) Sy st'.data) (hws : Sy.mem = clone1936W)
    (hw : writesWithin Sy (limOf Sy) = true) (hlim : LimOk c1936 entryB (limOf Sy) = true) :
    ∃ w i Ln ns p ks cap xs bs tq Lt L1, L = (Lt ++ [(g 112, 88)]) ++ L1 ∧
      GS L1 g st'.data w i Ln ns p ks cap xs bs tq ∧
      FilledIn (Lt ++ [(g 112, 88)]) st'.data.dmem (g 112) 1 [bs.getD 0 default] := by
  obtain ⟨w, i, Ln, ns, p, ks, cap, xs, bs, tq, Lt, L1, hL, hG, -, h100, hct, h31, h32, h60, h61, h62, h63, h34, h35,
    h36⟩ := hq
  have hrsA : c1936.rs = rsF ++ [(100, 88), (112, 88)] := rfl
  obtain ⟨e7, e8⟩ := region78 hrsA g
  have hB := hs'.2.2.1
  have hpr := hB.1
  rw [hL, List.pairwise_append] at hpr
  have hap1 := (List.pairwise_cons.mp hpr.2.1).1
  -- the leaf writes the frame and region 8's 88 bytes
  have hlim8 : (limOf Sy).all (fun r => r.1 == 0 || (r.1 == 8 && decide (r.2.2 ≤ 88))) = true := by
    rw [show limOf Sy = clone1936W.map (fun w => (w.r, w.off, w.off + w.n)) by unfold limOf; rw [hws]]
    decide
  have hk8 : ∀ q, InBlk L q → Apart (g 112) 88 q 1 → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq hap =>
    kept_out h hS hA hreg hB hm hw hlim hq fun r hr hr0 b sz hb hin => by
      have := List.all_eq_true.mp hlim8 r hr
      simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at this
      obtain ⟨h8, hle⟩ := this.resolve_left hr0
      rw [h8, e8, Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      unfold Apart at hap
      omega
  have hk1 : ∀ q, InBlk L1 q → st'.data.dmem.get? q = st.data.dmem.get? q := fun q hq => by
    obtain ⟨x, hx, h1, h2⟩ := hq
    refine hk8 q ⟨x, by rw [hL]; simp [hx], h1, h2⟩ ?_
    have := hap1 x hx
    unfold Apart at this ⊢
    dsimp only at this
    omega
  have hG' := hG.keep (g' := g) (fun _ _ => rfl) hk1
  obtain ⟨hlb, -, -, htw⟩ := GS.first hG.1
  have hb7 : (c1936.envAt k g st.data).base 7 = BitVec.ofNat 64 (xs.getD 0 0) := by rw [Env.base_eq e7, h100]
  have hn : 48 * (bs.getD 0 default).terms.size < 2 ^ 64 := by unfold NoWrap at htw; omega
  -- the clone's terms, kept
  obtain ⟨htp0, htp8, hcp⟩ : g 33 ≠ 0 ∧ (g 33).toNat % 8 = 0 ∧ TermsCopy st'.data.dmem (g 33) (bs.getD 0 default) := by
    rcases hct with ⟨hz, -, h8⟩ | ⟨-, hLt, hnz, hal, hcp⟩
    · exact ⟨by rw [h8]; decide, by rw [h8]; rfl, fun t ht => absurd ht (by omega)⟩
    · refine ⟨hnz, hal, termbuf_move hcp fun o ho => ?_⟩
      have hmem : (g 33, 48 * (bs.getD 0 default).terms.size) ∈ L := by rw [hL, hLt]; simp
      have hnw := (hB.2 _ hmem).2.1.2.1
      have hap := hpr.2.2 _ (by rw [hLt]; exact List.mem_cons_self) _ List.mem_cons_self
      unfold NoWrap at hnw
      unfold Apart at hap
      dsimp only at hnw hap
      refine hk8 _ (InL.byte ⟨_, hmem, Nat.le_refl _, Nat.le_refl _⟩ hnw ho) ?_
      unfold Apart
      rw [toNat_add_ofNat _ _ (by omega)]
      omega
  obtain ⟨hcl, hcap⟩ := clone_at hm hws e8 e7 (lb := bs.getD 0 default)
    (by rw [h100]; exact hlb.2.2.2.2.2.2) hn htp0 htp8 hcp h32 rfl h60 h61 h62 h63 h31
    (fun t ht => by interval_cases t; exacts [h34, h35, h36]) hlb
  refine ⟨w, i, Ln, ns, p, ks, cap, xs, bs, tq, Lt, L1, by rw [hL]; simp, hG',
    ⟨by simp, Nat.le_refl _, fun j hj => ?_⟩⟩
  obtain rfl : j = 0 := by simpa using hj
  refine ⟨g 33, (bs.getD 0 default).terms.size, by rw [Nat.mul_zero, off, BitVec.add_zero]; exact hcl,
    by rw [Nat.mul_zero, off, BitVec.add_zero]; exact hcap, Nat.le_refl _, ?_⟩
  rcases hct with ⟨hz, -, -⟩ | ⟨-, hLt, -⟩
  · exact .inl hz
  · have hap := hpr.2.2 _ (by rw [hLt]; exact List.mem_cons_self) _ List.mem_cons_self
    exact .inr ⟨by rw [hLt]; simp, by rw [Nat.mul_one]; exact hap⟩

/-- The ghosts an edge out of 1936 keeps: the group's and its `Vec`'s capacity. -/
def keep1936G : List Nat := gsG ++ [1012]

/-- **One block** (1936 to 1958): `filled` the clone, the model's group. -/
theorem e1936_1958 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1936 (BaseB rt S σ0 m0 a c1936 Q1936) g st)
    {lf : Leaf} (hok : leafOk c1936 (.edge c1958 7 (some [(1260, .lit 1), (1261, .ptr 8 0), (1262, .lit 1)])
      (some clone1936W)) lf = true)
    {st' : MachineState} (hl : lf.Holds (c1936.envAt k g st.data) k st') (h1 : g 1076 = BitVec.ofNat 64 1) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1958 (BaseB rt S σ0 m0 a c1958 Q1958)
      (gOf (sigmaOf c1936 c1958 lf.S) (c1936.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrsA : c1936.rs = rsF ++ [(100, 88), (112, 88)] := rfl
  have hrs : c1958.rs = rsF ++ [] := (List.append_nil _).symm
  have hpos : c1958.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1958.rs.length - 7)).all c1958.born.contains = true := by decide
  have hbd : c1958.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA rfl hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  obtain ⟨w, i, Ln, ns, p, ks, cap, xs, bs, tq, Lt, L1, hL, hG, hF⟩ :=
    clone_written h hS hA hs' hreg hq hl.1 (leafOk_edge_ws hok) hw hlim
  set g' := gOf (sigmaOf c1936 c1958 lf.S) (c1936.envAt k g st.data) with hg'
  have hkp : ∀ j ∈ keep1936G, g' j = g j := fun j hj => by
    rw [hg', gOf_sv hσ]
    exact sv_eval_of (fun q hq he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl <;> simp [keep1936G, gsG, gsG', gctxG, ← he] at hj) _
  have hx1 : xs.length = 1 := by
    obtain ⟨-, -, -, -, hle, h63, -⟩ := hG.1.1
    have := hG.2.2
    rw [h1] at this
    exact (ofNat_inj (by omega) (by omega) this).symm
  have hb1 : bs.length = 1 := by rw [hG.1.2.1, hx1]
  have hfo : filledOf bs = [bs.getD 0 default] := by
    rw [← filledOf_take_one (by omega), List.take_of_length_le (by rw [filledOf_length]; omega)]
  refine ⟨fun r b n h7 hb => (no_new rfl h7 hb).elim, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new rfl h7 hb).elim,
    (fun _ hq => by cases hq), (fun _ hq => by cases hq), w, i, Ln, ns, p, ks, cap, xs, bs, tq, Lt ++ [(g 112, 88)],
    L1, hL, hG.1.keep (fun j hj => hkp j (by simp [keep1936G, gsG]; exact .inl hj)) (fun _ _ => rfl),
    (hkp 1012 (by simp [keep1936G])).trans hG.2.1, ?_, ?_⟩
  · rw [hfo, show g' 1261 = g 112 by
      rw [hg', hσ]
      show (c1936.envAt k g st.data).base 8 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq (region78 hrsA g).2]
      exact BitVec.add_zero _, show g' 1260 = BitVec.ofNat 64 1 by rw [hg', hσ]; rfl]
    exact hF
  · rw [hb1, hg', hσ]
    rfl

/-- **More blocks** (1936 to 1993): `filled` the clone, the model's group's first block; the first window next, the
pair at the group's buffer (region 7). -/
theorem e1936_1993 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1936 (BaseB rt S σ0 m0 a c1936 Q1936) g st)
    {lf : Leaf} (hok : leafOk c1936 (.edge c1993 7 (some [(114, .var 1020), (1013, .var 1020), (1260, .lit 1),
      (1261, .ptr 8 0), (1262, .lit 1)]) (some clone1936W)) lf = true)
    {st' : MachineState} (hl : lf.Holds (c1936.envAt k g st.data) k st') (h1 : g 1076 ≠ BitVec.ofNat 64 1) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1993 (BaseB rt S σ0 m0 a c1993 Q1993)
      (gOf (sigmaOf c1936 c1993 lf.S) (c1936.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrsA : c1936.rs = rsF ++ [(100, 88), (112, 88)] := rfl
  have hrs : c1993.rs = rsF ++ [(114, 16)] := rfl
  have hpos : c1993.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1993.rs.length - 7)).all c1993.born.contains = true := by decide
  have hbd : c1993.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA rfl hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  obtain ⟨w, i, Ln, ns, p, ks, cap, xs, bs, tq, Lt, L1, hL, hG, hF⟩ :=
    clone_written h hS hA hs' hreg hq hl.1 (leafOk_edge_ws hok) hw hlim
  set g' := gOf (sigmaOf c1936 c1993 lf.S) (c1936.envAt k g st.data) with hg'
  have hkp : ∀ j ∈ keep1936G, g' j = g j := fun j hj => by
    rw [hg', gOf_sv hσ]
    exact sv_eval_of (fun q hq he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp [keep1936G, gsG, gsG', gctxG, ← he] at hj) _
  obtain ⟨L2, hL1, -, h0, hle, h63, -⟩ := hG.1.1
  have hx2 : 2 ≤ xs.length := by
    have hne : xs.length ≠ 1 := fun he => h1 (by rw [hG.2.2, he])
    omega
  have g114 : g' 114 = g 1020 := by rw [hg', hσ]; rfl
  refine ⟨fun r b n h7 hb => ?_, fun r r2 _ _ _ _ h7 h72 hne hb hb2 _ =>
      absurd ((only7 rfl h7 hb).trans (only7 rfl h72 hb2).symm) hne, (fun _ hq => by cases hq),
    (fun _ hq => by cases hq), w, i, Ln, ns, p, ks, cap, xs, bs, tq, Lt ++ [(g 112, 88)], L1, 0, hL,
    hG.1.keep (fun j hj => hkp j (by simp [keep1936G, gsG]; exact .inl hj)) (fun _ _ => rfl),
    (hkp 1012 (by simp [keep1936G])).trans hG.2.1, ?_, by rw [hg', hσ]; rfl, by rw [hG.1.2.1]; omega,
    by rw [g114, hkp 1020 (by simp [keep1936G, gsG, gsG']), Nat.mul_zero, off, BitVec.add_zero],
    by rw [hg', hσ]; rfl, by rw [hkp 1076 (by simp [keep1936G, gsG]), hG.2.2, hG.1.2.1]; rfl⟩
  · obtain rfl := only7 rfl h7 hb
    rw [region7 hrs, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    exact ⟨(g 1020, 8 * cap), by rw [hL, hL1]; simp, by rw [g114], by rw [g114]; dsimp only; omega⟩
  · rw [filledOf_take_one (by rw [hG.1.2.1]; omega), show g' 1261 = g 112 by
      rw [hg', hσ]
      show (c1936.envAt k g st.data).base 8 + BitVec.ofInt 64 0 = _
      rw [Env.base_eq (region78 hrsA g).2]
      exact BitVec.add_zero _, show g' 1260 = BitVec.ofNat 64 1 by rw [hg', hσ]; rfl]
    exact hF

/-- **Window `j`'s pair read** (1993 to 1995): `group[j]` and `group[j + 1]`, regions 7 and 8. -/
theorem e1993_1995 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1993 (BaseB rt S σ0 m0 a c1993 Q1993) g st)
    {lf : Leaf} (hok : leafOk c1993 (.edge c1995 7 (some [(115, .load 7 0 8), (116, .load 7 8 8)]) (some [])) lf = true)
    {st' : MachineState} (hl : lf.Holds (c1993.envAt k g st.data) k st') :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1995 (BaseB rt S σ0 m0 a c1995 Q1995)
      (gOf (sigmaOf c1993 c1995 lf.S) (c1993.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrsA : c1993.rs = rsF ++ [(114, 16)] := rfl
  have hrs : c1995.rs = rsF ++ [(115, 88), (116, 88)] := rfl
  have hpos : c1995.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c1995.rs.length - 7)).all c1995.born.contains = true := by decide
  have hbd : c1995.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA rfl hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, i, Ln, ns, p, ks, cap, xs, bs, tq, Lf, L1, j, hL, hG, h12, hF, h62, hj, h114, h13, h76⟩ := hq
  set g' := gOf (sigmaOf c1993 c1995 lf.S) (c1993.envAt k g st.data) with hg'
  have hkp : ∀ j ∈ winG, g' j = g j := fun j hj => by
    rw [hg', gOf_sv hσ]
    exact sv_eval_of (fun q hq he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> simp [winG, gsG', gctxG, ← he] at hj) _
  have hup1 : ∀ q, InBlk L1 q → InBlk L q := fun q ⟨x, hx, h1, h2⟩ => ⟨x, by rw [hL]; simp [hx], h1, h2⟩
  have hupf : ∀ q, InBlk Lf q → InBlk L q := fun q ⟨x, hx, h1, h2⟩ => ⟨x, by rw [hL]; simp [hx], h1, h2⟩
  have hnwf : ∀ x ∈ Lf, NoWrap x.1 x.2 := fun x hx => (hs'.2.2.1.2 x (by rw [hL]; simp [hx])).2.1.2.1
  obtain ⟨hV, hb⟩ := hG
  have hel : ElemsAt UsizeAt 8 st.data.dmem (g 1020) xs := by obtain ⟨-, -, -, -, -, -, -, he⟩ := hV; exact he
  have hxl : bs.length = xs.length := hb.1
  have hb7 : (c1993.envAt k g st.data).base 7 = off (g 1020) (8 * j) := by
    rw [Env.base_eq (region7 hrsA g), h114]
  have l0 : (c1993.envAt k g st.data).load 7 0 8 = BitVec.ofNat 64 (xs.getD j 0) := by
    refine load_usize ?_
    rw [hb7, off, BitVec.add_zero, getD_lt 0 (by omega)]
    exact hel j (by omega)
  have l8 : (c1993.envAt k g st.data).load 7 8 8 = BitVec.ofNat 64 (xs.getD (j + 1) 0) := by
    refine load_usize ?_
    rw [hb7, show off (g 1020) (8 * j) + 8#64 = off (off (g 1020) (8 * j)) 8 from rfl, off_off,
      show 8 * j + 8 = 8 * (j + 1) by ring, getD_lt 0 (by omega)]
    exact hel (j + 1) (by omega)
  have g115 : g' 115 = BitVec.ofNat 64 (xs.getD j 0) := by rw [hg', hσ]; exact l0
  have g116 : g' 116 = BitVec.ofNat 64 (xs.getD (j + 1) 0) := by rw [hg', hσ]; exact l8
  obtain ⟨-, hin0, -, -, -⟩ := hb.2 j (by omega)
  obtain ⟨-, hin1, -, -, -⟩ := hb.2 (j + 1) (by omega)
  obtain ⟨e7, e8⟩ := region78 hrs g'
  refine ⟨fun r b n h7 hb' => ?_, fun r r2 b n b2 n2 h7 h72 hne hb1 hb2 hro => ?_, (fun _ hq => by cases hq),
    (fun _ hq => by cases hq), w, i, Ln, ns, p, ks, cap, xs, bs, tq, Lf, L1, j, hL,
    GS'.keep ⟨hV, hb⟩ (fun j hj => hkp j (by simp [winG]; exact .inl hj)) fun q hq => hk q (hup1 q hq),
    (hkp 1012 (by simp [winG])).trans h12, ?_, (hkp 1262 (by simp [winG])).trans h62, hj,
    by rw [hkp 1013 (by simp [winG]), hkp 1020 (by simp [winG, gsG']), h13, h114], (hkp 1076 (by simp [winG])).trans h76,
    g115, g116⟩
  · rcases only78 rfl h7 hb' with rfl | rfl
    · rw [e7, g115, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      obtain ⟨x, hx, h1, h2⟩ := hin0
      exact ⟨x, by rw [hL]; simp [hx], h1, h2⟩
    · rw [e8, g116, Option.some.injEq, Prod.mk.injEq] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      obtain ⟨x, hx, h1, h2⟩ := hin1
      exact ⟨x, by rw [hL]; simp [hx], h1, h2⟩
  · exfalso
    rcases only78 rfl h7 hb1 with rfl | rfl <;> rcases only78 rfl h72 hb2 with rfl | rfl <;>
      simp [c1995, roF] at hro
  · rw [hkp 1261 (by simp [winG]), hkp 1260 (by simp [winG])]
    exact hF.keep hnwf fun q hq => hk q (hupf q hq)

/-- **`group[j]` without terms** (1995 to 2023): the delta's terms empty, the dangling `8`. -/
theorem e1995_2023 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1995 (BaseB rt S σ0 m0 a c1995 Q1995) g st)
    {lf : Leaf} (hok : leafOk c1995 (.edge c2023 7 (some [(31, .lit 8), (32, .load 7 16 8), (1029, .ptr 7 0),
      (1034, .lit 0), (1035, .lit 8)]) (some [⟨0, 288, 8, .lit 8⟩, ⟨0, 280, 8, .lit 0⟩, ⟨0, 240, 8, .ptr 7 0⟩])) lf = true)
    {st' : MachineState} (hl : lf.Holds (c1995.envAt k g st.data) k st')
    (hz : (c1995.envAt k g st.data).load 7 16 8 = 0) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c2023 (BaseB rt S σ0 m0 a c2023 Q2023)
      (gOf (sigmaOf c1995 c2023 lf.S) (c1995.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrsA : c1995.rs = rsF ++ [(115, 88), (116, 88)] := rfl
  have hrs : c2023.rs = rsF ++ [(116, 88)] := rfl
  have hpos : c2023.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c2023.rs.length - 7)).all c2023.born.contains = true := by decide
  have hbd : c2023.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA rfl hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, i, Ln, ns, p, ks, cap, xs, bs, tq, Lf, L1, j, hL, hG, h12, hF, h62, hj, h13, h76, h115, h116⟩ := hq
  set g' := gOf (sigmaOf c1995 c2023 lf.S) (c1995.envAt k g st.data) with hg'
  have hkp : ∀ j ∈ winG ++ [116], g' j = g j := fun j hj => by
    rw [hg', gOf_sv hσ]
    exact sv_eval_of (fun q hq he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> simp [winG, gsG', gctxG, ← he] at hj) _
  have hup1 : ∀ q, InBlk L1 q → InBlk L q := fun q ⟨x, hx, h1, h2⟩ => ⟨x, by rw [hL]; simp [hx], h1, h2⟩
  have hupf : ∀ q, InBlk Lf q → InBlk L q := fun q ⟨x, hx, h1, h2⟩ => ⟨x, by rw [hL]; simp [hx], h1, h2⟩
  have hnwf : ∀ x ∈ Lf, NoWrap x.1 x.2 := fun x hx => (hs'.2.2.1.2 x (by rw [hL]; simp [hx])).2.1.2.1
  have hxl : bs.length = xs.length := hG.2.1
  obtain ⟨hlb, -, -, -, -⟩ := hG.2.2 j (by omega)
  have hb7 : (c1995.envAt k g st.data).base 7 = BitVec.ofNat 64 (xs.getD j 0) := by
    rw [Env.base_eq (region78 hrsA g).1, h115]
  rw [← hb7] at hlb
  obtain ⟨-, l16, -⟩ := lb_loads (env := c1995.envAt k g st.data) hlb
  have hn0 : bs[j].terms.size = 0 := by
    rw [l16] at hz
    obtain ⟨⟨⟨c, -, -, hn, -⟩, -⟩, -⟩ := hlb
    exact ofNat_inj hn.1 (by decide) hz
  obtain ⟨-, hin1, -, -, -⟩ := hG.2.2 (j + 1) (by omega)
  have g116 : g' 116 = BitVec.ofNat 64 (xs.getD (j + 1) 0) := (hkp 116 (by simp)).trans h116
  refine ⟨fun r b n h7 hb' => ?_, fun r r2 _ _ _ _ h7 h72 hne hb1 hb2 _ =>
      absurd ((only7 rfl h7 hb1).trans (only7 rfl h72 hb2).symm) hne, (fun _ hq => by cases hq),
    (fun _ hq => by cases hq), w, i, Ln, ns, p, ks, cap, xs, bs, tq, [], Lf, L1, j, by rw [hL]; rfl,
    GS'.keep hG (fun j hj => hkp j (by simp [winG]; exact .inl hj)) fun q hq => hk q (hup1 q hq),
    (hkp 1012 (by simp [winG])).trans h12, ?_, (hkp 1262 (by simp [winG])).trans h62, hj,
    by rw [hkp 1013 (by simp [winG]), hkp 1020 (by simp [winG, gsG']), h13], (hkp 1076 (by simp [winG])).trans h76,
    by rw [hg', hσ]; show (c1995.envAt k g st.data).base 7 + BitVec.ofInt 64 0 = _; rw [hb7]; exact BitVec.add_zero _,
    g116, ?_,
    by rw [hg', hσ, getD_lt default (by omega : j < bs.length)]; show (c1995.envAt k g st.data).load 7 16 8 = _; rw [l16],
    by rw [hg', hσ]; rfl,
    by rw [hg', hσ]; show (0 : BitVec 64) = (c1995.envAt k g st.data).load 7 16 8; rw [l16, hn0]; rfl⟩
  · obtain rfl := only7 rfl h7 hb'
    rw [region7 hrs, g116, Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    obtain ⟨x, hx, h1, h2⟩ := hin1
    exact ⟨x, by rw [hL]; simp [hx], h1, h2⟩
  · rw [hkp 1261 (by simp [winG]), hkp 1260 (by simp [winG])]
    exact hF.keep hnwf fun q hq => hk q (hupf q hq)
  · rw [getD_lt default (by omega : j < bs.length), show g' 1034 = BitVec.ofNat 64 0 by rw [hg', hσ]; rfl,
      show g' 1035 = BitVec.ofNat 64 8 by rw [hg', hσ]; rfl]
    exact ⟨by rw [hn0]; rfl, by decide, .inl ⟨rfl, rfl, rfl⟩, fun t ht => absurd ht (by omega)⟩

/-- **`group[j]` with terms** (1995 to 2007): their copy's `__rust_alloc(48 n, 8)`. -/
theorem e1995_2007 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1995 (BaseB rt S σ0 m0 a c1995 Q1995) g st)
    {lf : Leaf} (hok : leafOk c1995 (.edge c2007 7 (some [(31, .lit 8), (32, nbytes (.load 7 16 8)), (33, .load 7 8 8),
      (34, .load 7 16 8), (35, nbytes (.load 7 16 8)), (36, .ptr 8 0), (1029, .ptr 7 0)])
      (some [⟨0, 240, 8, .ptr 7 0⟩])) lf = true)
    {st' : MachineState} (hl : lf.Holds (c1995.envAt k g st.data) k st')
    (hnz : (c1995.envAt k g st.data).load 7 16 8 ≠ 0) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c2007 (BaseB rt S σ0 m0 a c2007 Q2007)
      (gOf (sigmaOf c1995 c2007 lf.S) (c1995.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrsA : c1995.rs = rsF ++ [(115, 88), (116, 88)] := rfl
  have hrs : c2007.rs = rsF ++ [] := (List.append_nil _).symm
  have hpos : c2007.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c2007.rs.length - 7)).all c2007.born.contains = true := by decide
  have hbd : c2007.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA hrsA rfl hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, i, Ln, ns, p, ks, cap, xs, bs, tq, Lf, L1, j, hL, hG, h12, hF, h62, hj, h13, h76, h115, h116⟩ := hq
  set g' := gOf (sigmaOf c1995 c2007 lf.S) (c1995.envAt k g st.data) with hg'
  have hkp : ∀ j ∈ winG, g' j = g j := fun j hj => by
    rw [hg', gOf_sv hσ]
    exact sv_eval_of (fun q hq he => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [winG, gsG', gctxG, ← he] at hj) _
  have hup1 : ∀ q, InBlk L1 q → InBlk L q := fun q ⟨x, hx, h1, h2⟩ => ⟨x, by rw [hL]; simp [hx], h1, h2⟩
  have hupf : ∀ q, InBlk Lf q → InBlk L q := fun q ⟨x, hx, h1, h2⟩ => ⟨x, by rw [hL]; simp [hx], h1, h2⟩
  have hnwf : ∀ x ∈ Lf, NoWrap x.1 x.2 := fun x hx => (hs'.2.2.1.2 x (by rw [hL]; simp [hx])).2.1.2.1
  have hxl : bs.length = xs.length := hG.2.1
  have hjb : j < bs.length := by omega
  obtain ⟨hlb, -, -, -, htw⟩ := hG.2.2 j hjb
  have hb7 : (c1995.envAt k g st.data).base 7 = BitVec.ofNat 64 (xs.getD j 0) := by
    rw [Env.base_eq (region78 hrsA g).1, h115]
  have hb8 : (c1995.envAt k g st.data).base 8 = BitVec.ofNat 64 (xs.getD (j + 1) 0) := by
    rw [Env.base_eq (region78 hrsA g).2, h116]
  rw [← hb7] at hlb
  obtain ⟨l8, l16, -⟩ := lb_loads (env := c1995.envAt k g st.data) hlb
  have hn0 : 0 < bs[j].terms.size := by
    rw [l16] at hnz
    exact Nat.pos_of_ne_zero fun h0 => hnz (by rw [h0]; rfl)
  have h48 : 48 * bs[j].terms.size < 2 ^ 64 := by unfold NoWrap at htw; omega
  have gv : ∀ q, g' q = (sv [(31, .lit 8), (32, nbytes (.load 7 16 8)), (33, .load 7 8 8), (34, .load 7 16 8),
      (35, nbytes (.load 7 16 8)), (36, .ptr 8 0), (1029, .ptr 7 0)] q).eval (c1995.envAt k g st.data) :=
    fun q => by rw [hg', gOf_sv hσ]
  have e := getD_lt default hjb
  exact ⟨fun r b n h7 hb => (no_new rfl h7 hb).elim, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new rfl h7 hb).elim,
    (fun _ hq => by cases hq), (fun _ hq => by cases hq), w, i, Ln, ns, p, ks, cap, xs, bs, tq, Lf, L1, j, hL,
    GS'.keep hG (fun j hj => hkp j (by simp [winG]; exact .inl hj)) (fun q hq => hk q (hup1 q hq)),
    (hkp 1012 (by simp [winG])).trans h12,
    by rw [hkp 1261 (by simp [winG]), hkp 1260 (by simp [winG])]; exact hF.keep hnwf fun q hq => hk q (hupf q hq),
    (hkp 1262 (by simp [winG])).trans h62, hj,
    by rw [hkp 1013 (by simp [winG]), hkp 1020 (by simp [winG, gsG']), h13], (hkp 1076 (by simp [winG])).trans h76,
    by rw [gv]; show (c1995.envAt k g st.data).base 7 + BitVec.ofInt 64 0 = _; rw [hb7]; exact BitVec.add_zero _,
    by rw [e]; exact hn0, by rw [gv]; rfl, by rw [gv, e]; exact nbytes_eval l16 h48, by rw [gv]; exact l8,
    by rw [gv, e]; exact l16, by rw [gv, e]; exact nbytes_eval l16 h48,
    by rw [gv]; show (c1995.envAt k g st.data).base 8 + BitVec.ofInt 64 0 = _; rw [hb8]; exact BitVec.add_zero _⟩

/-- **`group[j]`'s terms' copy's `__rust_alloc(48 n, 8)`** (2007 to 2008). -/
theorem e2007_2008 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S)
    (hral : RustAllocSpec rt Sr) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c2007 (BaseB rt S σ0 m0 a c2007 Q2007) g st)
    {lf : Leaf} (hok : leafOk c2007 (.callTo
      { B := c2008, p := 7, res := [(.rax, 31)], σ := some [(32, .var 33), (33, .var 34), (34, .var 35), (35, .var 36)],
        ws := some [⟨0, 0, 8, .retAddr⟩], args := [(.rdi, .var 32), (.rsi, .var 31)] }) lf = true)
    {st1 : MachineState} (hl : lf.Holds (c2007.envAt k g st.data) k st1)
    (hstop : lf.stop = .call rustAllocLabel 2008) :
    Eventually (step1 Host.exe) (fun st2 => ∃ g', At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c2008
      (BaseB rt S σ0 m0 a c2008 Q2008) g' st2) st1 := by
  have hS : fsz ≤ S := by omega
  have hσ := leafOk_call_sigma rfl hok
  have hws := leafOk_call_ws rfl hok
  obtain ⟨-, -, -, -, -, -, w, i, Ln, ns, p, ks, cap, xs, bs, tq, Lf, L1, j, -, hG, -, -, -, hj, -, -, -, hn0, h31,
    h32, -⟩ := hA.p
  have htw := (hG.2.2 j (by have := hG.2.1; omega)).2.2.2.2
  rw [← getD_lt default (show j < bs.length by have := hG.2.1; omega)] at htw
  unfold NoWrap at htw
  have hrdi : (reg st1.data .rdi).toNat = (g 32).toNat := by
    rw [show reg st1.data .rdi = _ from hl.1.regs .rdi _ (leafOk_call_arg hok (r := .rdi) (v := .var 32) (by simp))]
    rfl
  have hrsi : (reg st1.data .rsi).toNat = 8 := by
    rw [show reg st1.data .rsi = _ from hl.1.regs .rsi _ (leafOk_call_arg hok (r := .rsi) (v := .var 31) (by simp))]
    show (g 31).toNat = _
    rw [h31]
    rfl
  have hpos : 0 < (g 32).toNat := by rw [h32, toNat_ofNat_lt (by omega)]; omega
  have hrs : c2008.rs = rsF ++ [] := (List.append_nil _).symm
  have hpsB : c2008.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c2008.rs.length - 7)).all c2008.born.contains = true := by decide
  have hbd : c2008.bounds = alignF ++ [] := (List.append_nil _).symm
  refine (alloc_stepB h hSr hA (List.append_nil _).symm rfl hok hl hstop rfl rfl hrs hpsB hborn hbd
    (Pc := fun σ m => RtPre rt Sr σ m ∧ 0 < (reg m .rdi).toNat ∧ PowTwo (reg m .rsi).toNat ∧ m.df = false)
    (Qc := fun σ m m' => (∃ σ', Allocated rt Sr σ σ' m m' (reg m' .rax) (reg m .rdi).toNat
      (fun p ↦ p.toNat % (reg m .rsi).toNat = 0)) ∧ m'.df = false)
    (fun σ => hral σ) (fun _ h1 h2 => ⟨h1, by rw [hrdi]; exact hpos, ⟨3, by rw [hrsi]⟩, h2⟩) (n := (g 32).toNat) hpos
    (al := fun p ↦ p.toNat % 8 = 0)
    (fun _ _ hq => by rw [hrdi, hrsi] at hq; exact hq) ?_).mono fun _ h => ⟨_, h⟩
  intro st2 σ σ1 L hs1 hreg hq hs2 hkeep hal
  have hk0 := blk_kept h hS hA hreg hs1.2.2.1 hl.1 (leafOk_call_within hok) (limOk_of (leafOk_call_low hok).1)
    (by unfold limOf; rw [hws]; rfl)
  have hσ' : sigmaOf c2007 c2008 lf.S (exOf [(.rax, 31)] []) = [(32, .var 33), (33, .var 34), (34, .var 35),
    (35, .var 36)] := hσ
  set g' := gC (sigmaOf c2007 c2008 lf.S (exOf [(.rax, 31)] [])) [(.rax, 31)] [] (c2007.envAt k g st.data)
    st2.data with hg'
  have hg : ∀ j, j ≠ 31 → g' j = (sv [(32, .var 33), (33, .var 34), (34, .var 35), (35, .var 36)] j).eval
      (c2007.envAt k g st.data) := fun j hj => by
    rw [hg', hσ', gC_sv]
    simp only [List.find?]
    split <;> simp_all
  have hkp : ∀ j, 36 < j → g' j = g j := fun j hj => (hg j (by omega)).trans (sv_eval_of (fun q hq => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl <;> dsimp only <;> omega) _)
  have g31 : g' 31 = reg st2.data .rax := gC_rax _ 31 _ _
  obtain ⟨w, i, Ln, ns, p, ks, cap, xs, bs, tq, Lf, L1, j, hL, hG, h12, hF, h62, hj, h13, h76, h29, hn0, -, h32, h33,
    h34, h35, h36⟩ := hq
  have htw := (hG.2.2 j (by have := hG.2.1; omega)).2.2.2.2
  rw [← getD_lt default (show j < bs.length by have := hG.2.1; omega)] at htw
  unfold NoWrap at htw
  have e32 : (g 32).toNat = 48 * (bs.getD j default).terms.size := by rw [h32, toNat_ofNat_lt (by omega)]
  have hup1 : ∀ q, InBlk L1 q → InBlk L q := fun q ⟨x, hx, h1, h2⟩ => ⟨x, by rw [hL]; simp [hx], h1, h2⟩
  have hupf : ∀ q, InBlk Lf q → InBlk L q := fun q ⟨x, hx, h1, h2⟩ => ⟨x, by rw [hL]; simp [hx], h1, h2⟩
  have hnwf : ∀ x ∈ Lf, NoWrap x.1 x.2 := fun x hx => (hs1.2.2.1.2 x (by rw [hL]; simp [hx])).2.1.2.1
  have hkk : ∀ q, InBlk L q → st2.data.dmem.get? q = st.data.dmem.get? q := fun q hq =>
    (hkeep q hq).trans (hk0 q hq)
  have hLe : got (reg st2.data .rax) (g 32).toNat ++ L =
      got (g' 31) (48 * (bs.getD j default).terms.size) ++ Lf ++ L1 := by
    rw [g31, e32, hL, List.append_assoc]
  have hF' : FilledIn Lf st2.data.dmem (g' 1261) (g' 1260).toNat ((filledOf bs).take (j + 1)) := by
    rw [hkp 1261 (by decide), hkp 1260 (by decide)]; exact hF.keep hnwf fun q hq => hkk q (hupf q hq)
  have h13' : g' 1013 = off (g' 1020) (8 * j) := by rw [hkp 1013 (by decide), hkp 1020 (by decide), h13]
  have a31 : (g' 31).toNat % 8 = 0 := by
    rw [g31]
    by_cases h0 : reg st2.data .rax = 0
    · rw [h0]; rfl
    · exact hal h0
  exact ⟨fun r b n h7 hb => (no_new rfl h7 hb).elim, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new rfl h7 hb).elim,
    (fun _ hq => by cases hq), (fun _ hq => by cases hq), w, i, Ln, ns, p, ks, cap, xs, bs, tq, Lf, L1, j, hLe,
    GS'.keep hG (fun j hj => hkp j (by simp [gsG', gctxG] at hj; omega)) (fun q hq => hkk q (hup1 q hq)),
    (hkp 1012 (by decide)).trans h12, hF', (hkp 1262 (by decide)).trans h62, hj, h13',
    (hkp 1076 (by decide)).trans h76, (hkp 1029 (by decide)).trans h29, hn0, a31, (hg 32 (by decide)).trans h33,
    (hg 33 (by decide)).trans h34, (hg 34 (by decide)).trans h35, (hg 35 (by decide)).trans h36⟩

/-- **The copy's buffer nonnull** (2008 to 2016): `memcpy`'s arguments; the delta's terms the new buffer, of capacity
`n`. -/
theorem e2008_2016 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c2008 (BaseB rt S σ0 m0 a c2008 Q2008) g st)
    {lf : Leaf} (hok : leafOk c2008 (.edge c2016 7 (some [(32, .var 34), (33, .var 32), (34, .var 31), (35, .var 33),
      (36, .var 35), (1034, .var 33), (1035, .var 31)]) (some [⟨0, 288, 8, .var 31⟩, ⟨0, 280, 8, .var 33⟩])) lf = true)
    {st' : MachineState} (hl : lf.Holds (c2008.envAt k g st.data) k st') (hnz : g 31 ≠ 0) :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c2016 (BaseB rt S σ0 m0 a c2016 Q2016)
      (gOf (sigmaOf c2008 c2016 lf.S) (c2008.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrs : c2016.rs = rsF ++ [] := (List.append_nil _).symm
  have hpos : c2016.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c2016.rs.length - 7)).all c2016.born.contains = true := by decide
  have hbd : c2016.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA (List.append_nil _).symm rfl hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, i, Ln, ns, p, ks, cap, xs, bs, tq, Lf, L1, j, hL, hG, h12, hF, h62, hj, h13, h76, h29, hn0, h8, h32, h33,
    h34, h35⟩ := hq
  have hgot : got (g 31) (48 * (bs.getD j default).terms.size) = [(g 31, 48 * (bs.getD j default).terms.size)] := by
    unfold got; split <;> simp_all
  rw [hgot, List.singleton_append] at hL
  set g' := gOf (sigmaOf c2008 c2016 lf.S) (c2008.envAt k g st.data) with hg'
  have hkp : ∀ j, 36 < j → j ≠ 1034 → j ≠ 1035 → g' j = g j := fun j hj h1 h2 => by
    rw [hg', gOf_sv hσ]
    exact sv_eval_of (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega) _
  have gv : ∀ q, g' q = (sv [(32, .var 34), (33, .var 32), (34, .var 31), (35, .var 33), (36, .var 35),
      (1034, .var 33), (1035, .var 31)] q).eval (c2008.envAt k g st.data) := fun q => by rw [hg', gOf_sv hσ]
  have hup1 : ∀ q, InBlk L1 q → InBlk L q := fun q ⟨x, hx, h1, h2⟩ => ⟨x, by rw [hL]; simp [hx], h1, h2⟩
  have hupf : ∀ q, InBlk Lf q → InBlk L q := fun q ⟨x, hx, h1, h2⟩ => ⟨x, by rw [hL]; simp [hx], h1, h2⟩
  have hnwf : ∀ x ∈ Lf, NoWrap x.1 x.2 := fun x hx => (hs'.2.2.1.2 x (by rw [hL]; simp [hx])).2.1.2.1
  have g34 : g' 34 = g 31 := gv 34
  refine ⟨fun r b n h7 hb => (no_new rfl h7 hb).elim, fun r _ _ _ _ _ h7 _ _ hb _ _ => (no_new rfl h7 hb).elim,
    (fun _ hq => by cases hq), (fun _ hq => by cases hq), w, i, Ln, ns, p, ks, cap, xs, bs, tq, Lf, L1, j,
    by rw [g34, hL],
    GS'.keep hG (fun j hj => hkp j (by simp [gsG', gctxG] at hj; omega) (by simp [gsG', gctxG] at hj; omega)
      (by simp [gsG', gctxG] at hj; omega)) (fun q hq => hk q (hup1 q hq)),
    (hkp 1012 (by decide) (by decide) (by decide)).trans h12,
    by rw [hkp 1261 (by decide) (by decide) (by decide), hkp 1260 (by decide) (by decide) (by decide)]
       exact hF.keep hnwf fun q hq => hk q (hupf q hq),
    (hkp 1262 (by decide) (by decide) (by decide)).trans h62, hj,
    by rw [hkp 1013 (by decide) (by decide) (by decide), hkp 1020 (by decide) (by decide) (by decide), h13],
    (hkp 1076 (by decide) (by decide) (by decide)).trans h76, (hkp 1029 (by decide) (by decide) (by decide)).trans h29,
    hn0, by rw [g34]; exact hnz, by rw [g34]; exact h8, (gv 1035).trans g34.symm, (gv 1034).trans h33,
    (gv 33).trans h32, (gv 32).trans h34, (gv 35).trans h33, (gv 36).trans h35, (gv 31).trans g34.symm⟩

/-- **`memcpy(new, terms, 48 n)`** (2016 to 2017): the delta's terms `group[j]`'s. -/
theorem e2016_2017 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S) (hcpy : MemcpySpec Sr)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c2016 (BaseB rt S σ0 m0 a c2016 Q2016) g st)
    {lf : Leaf} (hok : leafOk c2016 (.callTo copyCallD) lf = true) {st1 : MachineState}
    (hl : lf.Holds (c2016.envAt k g st.data) k st1) (hstop : lf.stop = .call "memcpy" 2017) :
    Eventually (step1 Host.exe) (fun st2 => (∃ g', At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c2017
      (BaseB rt S σ0 m0 a c2017 Q2017) g' st2) ∨ AtStop st2) st1 := by
  have hσ := leafOk_call_sigma (c := copyCallD) rfl hok
  have hd : ((.rdi, .var 34) : Reg64 × Sym) ∈ copyCallD.args := List.mem_cons_self
  have hs : ((.rsi, .var 33) : Reg64 × Sym) ∈ copyCallD.args := List.mem_cons_of_mem _ List.mem_cons_self
  have hn : ((.rdx, .var 32) : Reg64 × Sym) ∈ copyCallD.args :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)
  refine (e_copy (A := c2016) (Q' := Q2017) h hSr hcpy (List.append_nil _).symm rfl hA (c := copyCallD) rfl rfl rfl
    rfl (List.append_nil _).symm (List.append_nil _).symm rfl hok hl hstop hd hs hn ?_ ?_).mono
    fun _ h => h.imp_left fun h => ⟨_, h⟩
  · rintro σ L ⟨w, i, Ln, ns, p, ks, cap, xs, bs, tq, Lf, L1, j, hL, hG, -, -, -, hj, -, -, -, hn0, -, -, -, -, h33,
      h32, -⟩
    have hjb : j < bs.length := by omega
    obtain ⟨-, -, -, hin, htw⟩ := hG.2.2 j hjb
    rw [← getD_lt default hjb] at hin htw
    have hn48 : 48 * (bs.getD j default).terms.size < 2 ^ 64 := by have := htw; unfold NoWrap at this; omega
    have e32 : (g 32).toNat = 48 * (bs.getD j default).terms.size := by rw [h32, toNat_ofNat_lt hn48]
    refine ⟨Lf ++ L1, by rw [hL, e32]; rfl, ?_, by rw [h33, e32]; exact htw⟩
    obtain ⟨x, hx, h1, h2⟩ := hin (by rw [getD_lt default hjb] at hn0 ⊢; exact hn0)
    exact ⟨x, by simp [hx], by rw [h33]; exact h1, by rw [h33, e32]; exact h2⟩
  · rintro st2 σ σ' L L' ⟨w, i, Ln, ns, p, ks, cap, xs, bs, tq, Lf, L1, j, hL, hG, h12, hF, h62, hj, h13, h76, h29,
      hn0, hnz, h8, h35, h34, h33, h32, h35', h36, h31⟩ hL' hs2 hmov hk'
    have hjb : j < bs.length := by omega
    obtain ⟨hlb, -, -, -, htw⟩ := hG.2.2 j hjb
    rw [← getD_lt default hjb] at hlb htw
    have hn48 : 48 * (bs.getD j default).terms.size < 2 ^ 64 := by have := htw; unfold NoWrap at this; omega
    have e32 : (g 32).toNat = 48 * (bs.getD j default).terms.size := by rw [h32, toNat_ofNat_lt hn48]
    have hLL : L' = Lf ++ L1 := by rw [hL, e32] at hL'; exact (List.cons.inj hL').2.symm
    have hup1 : ∀ q, InBlk L1 q → InBlk L' q := fun q ⟨x, hx, h1, h2⟩ => ⟨x, by rw [hLL]; simp [hx], h1, h2⟩
    have hupf : ∀ q, InBlk Lf q → InBlk L' q := fun q ⟨x, hx, h1, h2⟩ => ⟨x, by rw [hLL]; simp [hx], h1, h2⟩
    have hnwf : ∀ x ∈ Lf, NoWrap x.1 x.2 := fun x hx => (hs2.2.2.1.2 x (by rw [hL']; simp [hLL, hx])).2.1.2.1
    rw [h33, e32] at hmov
    have hcopy := termbuf_move hlb.1.2 hmov
    set g' := copyCallD.ghosts c2016 lf.S (c2016.envAt k g st.data) st2.data with hg'
    have gv : ∀ j, g' j = (sv [(32, .var 35), (33, .var 36)] j).eval (c2016.envAt k g st.data) := fun j => by
      show gC (sigmaOf c2016 copyCallD.B lf.S (exOf copyCallD.res copyCallD.resM)) copyCallD.res copyCallD.resM _ _ j
        = _
      rw [hσ]
      rfl
    have hkp : ∀ j, 33 < j → g' j = g j := fun j hj => (gv j).trans (sv_eval_of (fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl <;> dsimp only <;> omega) _)
    have hLe : L = [(g' 1035, 48 * (g' 1034).toNat)] ++ Lf ++ L1 := by
      rw [hkp 1035 (by decide), hkp 1034 (by decide), h35, h34, hL, toNat_ofNat_lt (by omega)]
      rfl
    have hF' : FilledIn Lf st2.data.dmem (g' 1261) (g' 1260).toNat ((filledOf bs).take (j + 1)) := by
      rw [hkp 1261 (by decide), hkp 1260 (by decide)]; exact hF.keep hnwf fun q hq => hk' q (hupf q hq)
    have h13' : g' 1013 = off (g' 1020) (8 * j) := by rw [hkp 1013 (by decide), hkp 1020 (by decide), h13]
    have hD : DeltaT [(g' 1035, 48 * (g' 1034).toNat)] st2.data.dmem (g' 1035) (g' 1034).toNat
        (bs.getD j default).terms := by
      rw [hkp 1035 (by decide), hkp 1034 (by decide), h35, h34, toNat_ofNat_lt (by omega)]
      exact ⟨Nat.le_refl _, hn48, .inr ⟨hn0, rfl, hnz, h8⟩, hcopy⟩
    exact ⟨w, i, Ln, ns, p, ks, cap, xs, bs, tq, _, Lf, L1, j, hLe,
      GS'.keep hG (fun j hj => hkp j (by simp [gsG', gctxG] at hj; omega)) (fun q hq => hk' q (hup1 q hq)),
      (hkp 1012 (by decide)).trans h12, hF', (hkp 1262 (by decide)).trans h62, hj, h13',
      (hkp 1076 (by decide)).trans h76, (hkp 1029 (by decide)).trans h29, hD, (gv 32).trans h35',
      (gv 33).trans h36, (gv 31).trans (h31.trans (h35.symm.trans (hkp 1035 (by decide)).symm)),
      (hkp 1034 (by decide)).trans (h34.trans ((gv 32).trans h35').symm)⟩

/-- **`group[j + 1]`, region 7** (2017 to 2023). -/
theorem e2017_2023 (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64}
    {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c2017 (BaseB rt S σ0 m0 a c2017 Q2017) g st)
    {lf : Leaf} (hok : leafOk c2017 (.edge c2023 7 (some [(116, .var 33)]) (some [])) lf = true)
    {st' : MachineState} (hl : lf.Holds (c2017.envAt k g st.data) k st') :
    At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c2023 (BaseB rt S σ0 m0 a c2023 Q2023)
      (gOf (sigmaOf c2017 c2023 lf.S) (c2017.envAt k g st.data)) st' := by
  obtain ⟨hσ, hw, hlim⟩ := edge_parts hok
  have hrs : c2023.rs = rsF ++ [(116, 88)] := rfl
  have hpos : c2023.rs.all (0 < ·.2) = true := by decide
  have hborn : (List.range' 7 (c2023.rs.length - 7)).all c2023.born.contains = true := by decide
  have hbd : c2023.bounds = alignF ++ [] := (List.append_nil _).symm
  refine edge_step h hS hA (List.append_nil _).symm rfl hrs hpos hborn hbd hok hl fun σ L hs' hreg hq => ?_
  have hk := blk_kept h hS hA hreg hs'.2.2.1 hl.1 hw hlim (by unfold limOf; rw [leafOk_edge_ws hok]; rfl)
  obtain ⟨w, i, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, j, hL, hG, h12, hF, h62, hj, h13, h76, h29, hD, h32,
    h33, h31, h1034⟩ := hq
  set g' := gOf (sigmaOf c2017 c2023 lf.S) (c2017.envAt k g st.data) with hg'
  have hkp : ∀ j, j ≠ 116 → g' j = g j := fun j hj => by
    rw [hg', gOf_sv hσ]
    exact sv_eval_of (fun q hq he => by simp at hq; rw [hq] at he; exact hj he.symm) _
  have hup1 : ∀ q, InBlk L1 q → InBlk L q := fun q ⟨x, hx, h1, h2⟩ => ⟨x, by rw [hL]; simp [hx], h1, h2⟩
  have hupf : ∀ q, InBlk Lf q → InBlk L q := fun q ⟨x, hx, h1, h2⟩ => ⟨x, by rw [hL]; simp [hx], h1, h2⟩
  have hupd : ∀ q, InBlk Ld q → InBlk L q := fun q ⟨x, hx, h1, h2⟩ => ⟨x, by rw [hL]; simp [hx], h1, h2⟩
  have hnwf : ∀ x ∈ Lf, NoWrap x.1 x.2 := fun x hx => (hs'.2.2.1.2 x (by rw [hL]; simp [hx])).2.1.2.1
  have g116 : g' 116 = BitVec.ofNat 64 (xs.getD (j + 1) 0) := by rw [hg', hσ]; exact h33
  have hxl : bs.length = xs.length := hG.2.1
  obtain ⟨-, hin1, -, -, -⟩ := hG.2.2 (j + 1) (by omega)
  have hD' : DeltaT Ld st'.data.dmem (g' 1035) (g' 1034).toNat (bs.getD j default).terms := by
    rw [hkp 1035 (by decide), hkp 1034 (by decide)]
    exact hD.keep (fun x hx => (hs'.2.2.1.2 x (by rw [hL]; simp [hx])).2.1.2.1) fun q hq => hk q (hupd q hq)
  refine ⟨fun r b n h7 hb' => ?_, fun r r2 _ _ _ _ h7 h72 hne hb1 hb2 _ =>
      absurd ((only7 rfl h7 hb1).trans (only7 rfl h72 hb2).symm) hne, (fun _ hq => by cases hq),
    (fun _ hq => by cases hq), w, i, Ln, ns, p, ks, cap, xs, bs, tq, Ld, Lf, L1, j, hL,
    GS'.keep hG (fun j hj => hkp j (by simp [gsG', gctxG] at hj; omega)) (fun q hq => hk q (hup1 q hq)),
    (hkp 1012 (by decide)).trans h12,
    by rw [hkp 1261 (by decide), hkp 1260 (by decide)]; exact hF.keep hnwf fun q hq => hk q (hupf q hq),
    (hkp 1262 (by decide)).trans h62, hj, by rw [hkp 1013 (by decide), hkp 1020 (by decide), h13],
    (hkp 1076 (by decide)).trans h76, (hkp 1029 (by decide)).trans h29, g116, hD', (hkp 32 (by decide)).trans h32,
    (hkp 31 (by decide)).trans (h31.trans (hkp 1035 (by decide)).symm),
    (hkp 1034 (by decide)).trans (h1034.trans (hkp 32 (by decide)).symm)⟩
  obtain rfl := only7 rfl h7 hb'
  rw [region7 hrs, g116, Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨rfl, rfl⟩ := hb'
  obtain ⟨x, hx, h1, h2⟩ := hin1
  exact ⟨x, by rw [hL]; simp [hx], h1, h2⟩

/-- **`group[j]`'s terms' copy's `__rust_alloc`** (`c2007`). -/
theorem step_c2007 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S) (hral : RustAllocSpec rt Sr)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c2007 (BaseB rt S σ0 m0 a c2007 Q2007) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c2008 (BaseB rt S σ0 m0 a c2008 Q2008) g st) st := by
  have hw := w2007_ok
  rw [w2007] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w2007 ⟨rfl, trivial⟩
    ⟨fun st' hl => e2007_2008 h hSr hral hA h1 hl rfl, trivial⟩

/-- **The copy's buffer** (`c2008`): null a stop, else `memcpy`. -/
theorem step_c2008 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c2008 (BaseB rt S σ0 m0 a c2008 Q2008) g st) :
    Eventually (step1 Host.exe) (fun st => AtStop st ∨ ∃ g,
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c2016 (BaseB rt S σ0 m0 a c2016 Q2016) g st) st := by
  have hw := w2008_ok
  rw [w2008] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1, h2⟩ := hw
  have h1' := h1
  simp only [leafOk, Bool.and_eq_true, beq_iff_eq] at h1'
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w2008 ⟨trivial, trivial, trivial⟩
    ⟨fun st' hl => (stop_leaf hp hA (by rfl) hl.1 h1'.2 (by decide) hl.2.2).mono fun _ h => .inl h,
     fun st' hl => .done _ (.inr ⟨_, e2008_2016 h hS hA h2 hl (c_and_ne (c_eq_f hl.2.1.1))⟩), trivial⟩

/-- **`memcpy`** (`c2016`): after it, at 2017, or a stop. -/
theorem step_c2016 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hSr : Sr + fsz ≤ S) (hcpy : MemcpySpec Sr)
    {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c2016 (BaseB rt S σ0 m0 a c2016 Q2016) g st) :
    Eventually (step1 Host.exe) (fun st => (∃ g,
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c2017 (BaseB rt S σ0 m0 a c2017 Q2017) g st) ∨
      AtStop st) st := by
  have hw := w2016_ok
  rw [w2016] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w2016 ⟨rfl, trivial⟩
    ⟨fun st' hl => e2016_2017 h hSr hcpy hA h1 hl rfl, trivial⟩

/-- **`group[j]`'s terms copied** (`c2017`). -/
theorem step_c2017 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c2017 (BaseB rt S σ0 m0 a c2017 Q2017) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c2023 (BaseB rt S σ0 m0 a c2023 Q2023) g st) st := by
  have hw := w2017_ok
  rw [w2017] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w2017 ⟨trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, e2017_2023 h hS hA h1 hl⟩, trivial⟩

/-- **Window `j`'s pair** (`c1995`): `group[j]` without terms the delta's terms empty, else their copy. -/
theorem step_c1995 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1995 (BaseB rt S σ0 m0 a c1995 Q1995) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c2023 (BaseB rt S σ0 m0 a c2023 Q2023) g st ∨
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c2007 (BaseB rt S σ0 m0 a c2007 Q2007) g st) st := by
  have hw := w1995_ok
  rw [w1995] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1, h2⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1995 ⟨trivial, trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, .inl (e1995_2023 h hS hA h1 hl (c_and_eq (c_eq_t hl.2.1.1)))⟩,
     fun st' hl => .done _ ⟨_, .inr (e1995_2007 h hS hA h2 hl (c_and_ne (c_eq_f hl.2.1.1)))⟩, trivial⟩

/-- **Window `j`** (`c1993`): its pair read. -/
theorem step_c1993 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1993 (BaseB rt S σ0 m0 a c1993 Q1993) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1995 (BaseB rt S σ0 m0 a c1995 Q1995) g st) st := by
  have hw := w1993_ok
  rw [w1993] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1993 ⟨trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, e1993_1995 h hS hA h1 hl⟩, trivial⟩

/-- **The clone ready** (`c1936`): one block `filled` done, else the first window. -/
theorem step_c1936 (hp : Placed ProverX64V3Clmul.Bus.LeafProveBalance.code k)
    (h : BalancePre rt S σ0 T pool wp cell sc a m0) (hS : fsz ≤ S) {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1936 (BaseB rt S σ0 m0 a c1936 Q1936) g st) :
    Eventually (step1 Host.exe) (fun st => ∃ g,
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1993 (BaseB rt S σ0 m0 a c1993 Q1993) g st ∨
      At2 k m0 fsz (Out σ0 S pool wp T sc a m0) (Hp σ0 m0) c1958 (BaseB rt S σ0 m0 a c1958 Q1958) g st) st := by
  have hw := w1936_ok
  rw [w1936] at hw
  simp only [Option.all_some, walkB, List.zip_cons_cons, List.zip_nil_right, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hw
  obtain ⟨-, h1, h2⟩ := hw
  exact At2.walk hp hA (cuts := cutsB) (jt := jumpTargets) w1936 ⟨trivial, trivial, trivial⟩
    ⟨fun st' hl => .done _ ⟨_, .inl (e1936_1993 h hS hA h1 hl (c_ne_t hl.2.1.1))⟩,
     fun st' hl => .done _ ⟨_, .inr (e1936_1958 h hS hA h2 hl (c_ne_f hl.2.1.1))⟩, trivial⟩

end

end

end ProverAsm.Bus.X64.Balance.Steps
