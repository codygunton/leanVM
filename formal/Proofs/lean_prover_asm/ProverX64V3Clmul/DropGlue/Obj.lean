module

public import ProverX64V3Clmul.DropGlue.RowSet.Spec
public import ProverX64V3Clmul.Shim.Drop.Env

/-!
# A drop glue of one object, step by step

What `drop_glue::<GPow>`, `drop_glue::<Segment>` and `drop_glue::<(Run, Segment, Vec)>` share: the
value, `N` bytes at RDI, kept in RBX after the pushes (`tS`), and its blocks given back in the order
of their addresses `A`, always a prefix (`Inv … n`, the first `n`).

The shapes a block's run can have are checked by the kernel at each use: `Enter` (the prologue and its
first test), `Test`, `Call`, `FreeTail` and `Ret`. Each has its step here:

- `enter`: the prologue, to `Cx` and `Inv … 0`;
- `Cx.test`: a test, nothing written;
- `Cx.free`: a call of `free` on the next block; `Cx.vec`, `Cx.vecTail`: a `Vec`'s buffer, from its
  capacity's test and after it;
- `Cx.glue`: a call of the drop of a field, by its `GlueSpecH`;
- `Cx.freeTail`, `Cx.ret`: the end, by a tail call of `free` or the return;
- `glueE`, `GlueSpecE.placedH`: the contract, from a run in `Shim.Drop.Run`'s form; the program's own.

The run is any `ρ : RunCfg` whose bytes the drop has (`Grant`), so a claim's as well.
-/

namespace ProverX64V3Clmul.DropGlue.Obj

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Shim.Drop ProverAsm.Model.End
open NativeRustcX64.Sym.Cfg (SpecR)
open ProverX64V3Clmul.DropGlue.RowSet (Runs Same cz cz_eval wordOf_lt8 take_next take_all vecFree_zero
  vecFree_ne kept_of_same bytes_of_wordAt)

/-! ## The blocks' states and shapes -/

@[expose] public section

/-- The `n` directives of `code` from `a`. -/
def sl (code : List Directive) (a n : Nat) : List Directive := (code.drop a).take n

/-- The callee-saved registers the drop does not push. -/
abbrev kRegs (F : Fr) : List Reg64 :=
  [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15].filter fun r ↦ !F.saved.any (·.1 == r)

/-- The registers a test keeps. -/
abbrev tRegs (F : Fr) : List Reg64 := .rsp :: .rbx :: kRegs F

/-- The entry: region 0 the frame, region 1 the value, at RDI. -/
def eS (F : Fr) (N : Nat) : SState :=
  init [F.P + 16, N] [(.rsp, .ptr 0 ((F.P + 8 : Nat) : Int)), (.rdi, .ptr 1 0)]

/-- After the pushes: region 1 the value, at RBX, region 2 `free`'s GOT slot, only read. -/
def tS (F : Fr) (N : Nat) : SState :=
  SState.withKnownBytes { init [F.P + 16, N, 8] [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)] [] [] [(.label "free@GOTPCREL", 2, 0)] with roRegions := [2] }
    2 0 8 (.label "free")

/-- The prologue, `n` directives, and its first test `c`, the registers `xs` set. -/
abbrev Enter (code : List Directive) (F : Fr) (N n : Nat) (c : SBool) (l : Label)
    (xs : List (Reg64 × Sym) := []) : Prop :=
  Runs (sl code 0 n) (eS F N) fun S' x ↦ x = .cond c l ∧
    (∀ x ∈ F.saved, ∀ j < 8, findWrite 0 (x.2 + j) S'.mem = some (.reg x.1, j)) ∧
    (∀ w ∈ S'.mem, w.r = 0 ∧ 8 ≤ w.off ∧ w.off + w.n ≤ F.P + 8) ∧ S'.reg .rsp = some (.ptr 0 8) ∧
    S'.reg .rbx = some (.ptr 1 0) ∧ (∀ r ∈ kRegs F, S'.reg r = some (.reg r)) ∧
    ∀ x ∈ xs, S'.reg x.1 = some x.2

/-- A test `c` of the `n` directives from `a`, nothing written, the registers `xs` set. -/
abbrev Test (code : List Directive) (F : Fr) (N a n : Nat) (c : SBool) (l : Label)
    (xs : List (Reg64 × Sym) := []) : Prop :=
  Runs (sl code a n) (tS F N) fun S' x ↦ x = .cond c l ∧ S'.mem = [] ∧ Same (tRegs F) (tS F N) S' ∧
    ∀ x ∈ xs, S'.reg x.1 = some x.2

/-- A call of `l` with `v` in RDI. -/
abbrev Call (code : List Directive) (F : Fr) (N a n : Nat) (l : Label) (v : Sym) : Prop :=
  Runs (sl code a n) (tS F N) fun S' x ↦ x = .call l ∧ S'.mem = [⟨0, 0, 8, .retAddr⟩] ∧
    S'.reg .rsp = some (.ptr 0 0) ∧ keeps (tS F N) S' = true ∧ S'.reg .rdi = some v

/-- The epilogue: the pushed registers back, the others kept. -/
abbrev Popped (F : Fr) (S' : SState) : Prop :=
  (∀ x ∈ F.saved, S'.reg x.1 = some (.load 0 x.2 8)) ∧ ∀ r ∈ kRegs F, S'.reg r = some (.reg r)

/-- The end by a tail call of `free` with `v` in RDI. -/
abbrev FreeTail (code : List Directive) (F : Fr) (N a n : Nat) (v : Sym) : Prop :=
  Runs (sl code a n) (tS F N) fun S' x ↦ x = .jump "free" ∧ S'.mem = [] ∧
    S'.reg .rsp = some (.ptr 0 ((F.P + 8 + 0 : Nat) : Int)) ∧ Popped F S' ∧ S'.reg .rdi = some v

/-- The end by the return. -/
abbrev Ret (code : List Directive) (F : Fr) (N a n : Nat) : Prop :=
  Runs (sl code a n) (tS F N) fun S' x ↦ x = .ret (.load 0 (F.P + 8) 8) ∧ S'.mem = [] ∧
    S'.reg .rsp = some (.ptr 0 ((F.P + 8 + 8 : Nat) : Int)) ∧ Popped F S'

/-- The test of `jle` after `cmpq $0` on the 8 bytes at `o` of region 1: the top bit set (no overflow),
or zero. -/
abbrev sle (o : Nat) : SBool :=
  .or (.not (.beq (.msb .W64 (.load 1 o 8)) (.cmp .subV .W64 (.load 1 o 8) (.lit 0))))
    (.cmp .eq .W64 (.load 1 o 8) (.lit 0))

/-- The value's region, the drop's one object. -/
abbrev vObj (N : Nat) (m0 : MachineData) : List Blk := [(reg m0 .rdi, N)]

/-- The environment at the entry. -/
abbrev eEnv [Kraken.Labels] (F : Fr) (N : Nat) (m0 : MachineData) : Env :=
  Env.ofMachine m0 [frm F m0, (reg m0 .rdi, N)] (fun _ ↦ 0) 0

/-- The environment after the pushes: the frame, the value and `free`'s GOT slot, only read. -/
abbrev tEnv [Kraken.Labels] (F : Fr) (N : Nat) (m0 m : MachineData) (ret : BitVec 64) : Env :=
  { Env.ofMachine m [frm F m0, (reg m0 .rdi, N), (gotAddr "free", 8)] (fun _ ↦ 0) ret with roRegions := [2] }

/-- **A drop in the run `ρ`**: the code placed, the bytes that it takes and `free`'s contract with `Sf ≤ S` bytes of stack, the
precondition at the entry `m0`, the pushes done at `mp`, the blocks `bl` at the addresses `A`. -/
structure Cx [Host] (ρ : RunCfg) (code : List Directive) (F : Fr) (N k : Nat) (rt : Runtime) (S Sf : Nat) (σ : RtState)
    (A : List (BitVec 64)) (bl : List Blk) (m0 mp : MachineData) : Prop where
  hp : Placed code k
  G : Grant ρ Sf F rt S σ (vObj N m0) bl m0
  hSf : Sf ≤ S
  hN : 0 < N
  V : Pre F rt S σ (vObj N m0) bl m0
  P : Pushed F rt S σ m0 mp
  hA : bl.map (·.1) = A
  hal : F.P % 16 = 8

/-- **The run's invariant**: `Tail` with the first `n` blocks given back, the value in RBX, the
callee-saved registers the drop does not push kept. -/
structure Inv [Host] (F : Fr) (rt : Runtime) (S : Nat) (σ : RtState) (bl : List Blk) (m0 mp : MachineData)
    (n : Nat) (st : MachineState) : Prop where
  tail : Tail F rt S σ bl m0 mp (bl.take n) st
  rbx : st.data.regs.get64 .rbx = reg m0 .rdi
  kept : ∀ r ∈ kRegs F, st.data.regs.get64 r = m0.regs.get64 r

/-- `d'` agrees with `d` on the `n` bytes from `a`. -/
def AgreeOn (d d' : DataMem) (a : BitVec 64) (n : Nat) : Prop :=
  ∀ i < n, d'.get? (a + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 i)

/-- **What a drop called by another needs of its layout**: what it frees, reads and asks of memory is
the same from memory that agrees on the value and on what it reads; each area it reads, not empty,
starts at the address of a block it frees. -/
structure Lay (size : Nat) (ok : DataMem → BitVec 64 → Prop) (free : DataMem → BitVec 64 → List (BitVec 64))
    (reads : DataMem → BitVec 64 → List HeapBlock) : Prop where
  congr : ∀ {d d' : DataMem} {c : BitVec 64}, AgreeOn d d' c size → (∀ r ∈ reads d c, AgreeOn d d' r.1 r.2) →
    free d' c = free d c ∧ reads d' c = reads d c ∧ (ok d c → ok d' c)
  mem : ∀ {d : DataMem} {c : BitVec 64}, ok d c → ∀ r ∈ reads d c, 0 < r.2 ∧ r.1 ∈ free d c

/-- A callee drop's frame, as `Tail.callDrop` sees it: no pushes. -/
abbrev cF : Fr := ⟨0, 0, []⟩

/-- **What a callee drop's contract asks beyond `Pre`**: RDI its value at `c`, `ok`, the blocks `bl` at
the addresses it frees, none empty, and what it reads inside one of them. -/
def GlueX [Kraken.Labels] (ok : DataMem → BitVec 64 → Prop) (free : DataMem → BitVec 64 → List (BitVec 64))
    (reads : DataMem → BitVec 64 → List HeapBlock) (c : BitVec 64) (bl : List Blk) (m : MachineData) : Prop :=
  reg m .rdi = c ∧ ok m.dmem c ∧ bl.map (·.1) = free m.dmem c ∧ (∀ b ∈ bl, 0 < b.2) ∧
    ∀ r ∈ reads m.dmem c, ∃ b ∈ bl, Within r.1 r.2 b.1 b.2

end

public section

theorem kRegs_saved {F : Fr} {r : Reg64} (hr : r ∈ kRegs F) : calleeSaved r = true := by
  have h := (List.mem_filter.mp hr).1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem sl_len {code : List Directive} {a n : Nat} (h : a + n ≤ code.length) : (sl code a n).length = n := by
  simp only [sl, List.length_take, List.length_drop]
  omega

theorem sl_in [Host] {code : List Directive} {k a n : Nat} (hp : Placed code k) (h : a + n ≤ code.length)
    (hn : 0 < n) : (sl code a n).IsInfixAt Host.prog (k + a) :=
  (show (sl code a n).IsInfixAt code a from List.take_prefix _ _).trans hp.1
    (List.ne_nil_of_length_pos (by rw [sl_len h]; exact hn))

/-- Word `f` of the value at `a + o`. -/
theorem fieldOf_off (d : DataMem) (a : BitVec 64) (o f : Nat) :
    fieldOf d (a + BitVec.ofNat 64 o) f = wordOf d (a + BitVec.ofNat 64 (o + 8 * f)) 8 := by
  rw [fieldOf, add_add_ofNat]

/-- `jle`'s test, against the word `w`: `0`, or `2 ^ 63` and above as a signed number. -/
theorem sle_eval [Kraken.Labels] {env : Env} {o w : Nat} (hl : env.load 1 o 8 = BitVec.ofNat 64 w)
    (hw : w < 2 ^ 64) : (sle o).eval env = decide (w = 0 ∨ 2 ^ 63 ≤ w) := by
  have hv : (BitVec.ofNat 64 w).toNat = w := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw]
  have h1 : (sle o).eval env = ((BitVec.ofNat 64 w).msb || BitVec.ofNat 64 w == 0#64) := by
    simp [SBool.eval, Sym.eval, CmpOp.apply, low_W64, hl, show (0#64).signed = 0 from rfl]
  have h0 : (BitVec.ofNat 64 w == 0#64) = decide (w = 0) := by
    by_cases h : w = 0
    · subst h; rfl
    · have : BitVec.ofNat 64 w ≠ 0#64 := fun e ↦ h (by
        have := congrArg BitVec.toNat e
        rwa [hv, BitVec.toNat_ofNat] at this)
      rw [decide_eq_false h]
      exact beq_false_of_ne this
  rw [h1, h0, BitVec.msb_eq_decide, hv]
  by_cases h : w = 0 <;> simp [h]

theorem cF_ok : cF.Ok := ⟨fun _ h ↦ absurd h List.not_mem_nil, Nat.le_refl _⟩

theorem AgreeOn.sub {d d' : DataMem} {a : BitVec 64} {n o m : Nat} (h : AgreeOn d d' a n) (hm : o + m ≤ n) :
    AgreeOn d d' (a + BitVec.ofNat 64 o) m := fun i hi ↦ by
  rw [add_add_ofNat]
  exact h _ (by omega)

/-- Word `k` of the value at `a` from memory that agrees on it. -/
theorem AgreeOn.field {d d' : DataMem} {a : BitVec 64} {n k : Nat} (h : AgreeOn d d' a n) (hk : 8 * k + 8 ≤ n) :
    fieldOf d' a k = fieldOf d a k := by
  unfold fieldOf
  exact wordOf_eq_of fun i hi ↦ by rw [add_add_ofNat]; exact h _ (by omega)

/-- A `Vec`'s address from memory that agrees on its capacity and buffer. -/
theorem AgreeOn.vec {d d' : DataMem} {a : BitVec 64} {n : Nat} (h : AgreeOn d d' a n) (hn : 16 ≤ n) :
    vecFree d' a = vecFree d a := by
  simp only [vecFree, ptrOf, h.field (k := 0) (by omega), h.field (k := 1) (by omega)]

/-! The addresses given back, `[]` and then one part after the other, are prefixes of the whole. Stated for
any lists: at a drop's own parts the kernel would evaluate their tests. -/

section
variable {α : Type}

theorem pfx5 (a b c d e : List α) :
    [] ++ a <+: a ++ b ++ c ++ d ++ e ∧
    [] ++ a ++ b <+: a ++ b ++ c ++ d ++ e ∧
    [] ++ a ++ b ++ c <+: a ++ b ++ c ++ d ++ e ∧
    [] ++ a ++ b ++ c ++ d <+: a ++ b ++ c ++ d ++ e ∧
    [] ++ a ++ b ++ c ++ d ++ e = a ++ b ++ c ++ d ++ e := by
  simp only [List.append_assoc, List.nil_append, List.prefix_append_right_inj, List.prefix_append, and_self]

theorem pfx6 (a b c d e f : List α) :
    [] ++ a <+: a ++ b ++ c ++ d ++ e ++ f ∧
    [] ++ a ++ b <+: a ++ b ++ c ++ d ++ e ++ f ∧
    [] ++ a ++ b ++ c <+: a ++ b ++ c ++ d ++ e ++ f ∧
    [] ++ a ++ b ++ c ++ d <+: a ++ b ++ c ++ d ++ e ++ f ∧
    [] ++ a ++ b ++ c ++ d ++ e <+: a ++ b ++ c ++ d ++ e ++ f ∧
    [] ++ a ++ b ++ c ++ d ++ e ++ f = a ++ b ++ c ++ d ++ e ++ f := by
  simp only [List.append_assoc, List.nil_append, List.prefix_append_right_inj, List.prefix_append, and_self]

theorem pfx7 (a b c d e f g : List α) :
    [] ++ a <+: a ++ b ++ c ++ d ++ e ++ f ++ g ∧
    [] ++ a ++ b <+: a ++ b ++ c ++ d ++ e ++ f ++ g ∧
    [] ++ a ++ b ++ c <+: a ++ b ++ c ++ d ++ e ++ f ++ g ∧
    [] ++ a ++ b ++ c ++ d <+: a ++ b ++ c ++ d ++ e ++ f ++ g ∧
    [] ++ a ++ b ++ c ++ d ++ e <+: a ++ b ++ c ++ d ++ e ++ f ++ g ∧
    [] ++ a ++ b ++ c ++ d ++ e ++ f <+: a ++ b ++ c ++ d ++ e ++ f ++ g ∧
    [] ++ a ++ b ++ c ++ d ++ e ++ f ++ g = a ++ b ++ c ++ d ++ e ++ f ++ g := by
  simp only [List.append_assoc, List.nil_append, List.prefix_append_right_inj, List.prefix_append, and_self]

end

theorem flatMap_congr {α β : Type} {l : List α} {f g : α → List β} (h : ∀ x ∈ l, f x = g x) :
    l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.flatMap_cons, List.flatMap_cons, h x List.mem_cons_self,
      ih fun y hy ↦ h y (List.mem_cons_of_mem _ hy)]

/-- **What a drop reads lies in a block of `seg`**, when it lies in a block of `bl` (live blocks, apart,
none empty) and starts at the address of one of `seg`'s, all `bl`'s: two live blocks that share a byte
are one. -/
theorem within_seg {σ : RtState} {bl seg : List Blk} (hdisj : LiveDisjoint σ) (hlive : ∀ b ∈ bl, b ∈ σ.live)
    (hpos : ∀ b ∈ bl, 0 < b.2) (hseg : ∀ b ∈ seg, b ∈ bl) {x : BitVec 64} {n : Nat} (hn : 0 < n)
    (hx : x ∈ seg.map (·.1)) (hb : ∃ b ∈ bl, Within x n b.1 b.2) : ∃ b ∈ seg, Within x n b.1 b.2 := by
  obtain ⟨bo, hbo, rfl⟩ := List.mem_map.mp hx
  obtain ⟨b, hb, hW⟩ := hb
  refine ⟨b, ?_, hW⟩
  by_cases hbb : b = bo
  · subst hbb
    exact hbo
  · exfalso
    have hap := apart_of_pairwise hdisj (hlive b hb) (hlive bo (hseg bo hbo)) hbb
    have := hpos bo (hseg bo hbo)
    unfold Within at hW
    unfold Apart at hap
    omega

/-- **A callee drop's contract, in `Tail.callDropR`'s form**, its value at `c`. -/
theorem glue_callee [Host] {ρ : RunCfg} {entry : Label} {size : Nat} {ok : DataMem → BitVec 64 → Prop}
    {free : DataMem → BitVec 64 → List (BitVec 64)} {reads : DataMem → BitVec 64 → List HeapBlock}
    {rt : Runtime} {Sc : Nat} (h : GlueSpecE ρ entry size ok free reads rt (Sc + 8)) (c : BitVec 64)
    (bl : List Blk) (σ : RtState) :
    SpecR ρ.tr (Kraken.label! entry) (fun m ↦ Pre cF rt Sc σ [(c, size)] bl m ∧ GlueX ok free reads c bl m ∧ Perm ρ cF Sc σ [(c, size)] bl m)
      (fun m m' ↦ Post cF rt Sc σ bl m m' ∧ HoleKept m m') := by
  intro m ⟨V, ⟨hrdi, hok, hmap, hpos, hreads⟩, W⟩
  subst hrdi
  exact h σ bl m ⟨⟨hok, V.pre, V.df, fun q hq ↦ ⟨(V.obj q hq).1, (V.obj q hq).2.1, (V.obj q hq).2.2.1⟩,
    fun o ho ↦ (V.obj o ho).2.2.2, hmap, V.nodup, fun b hb ↦ ⟨V.live b hb, hpos b hb⟩,
    fun b hb i hi ↦ ⟨(V.blocks b hb i hi).2, (V.blocks b hb i hi).1⟩, hreads⟩, W.stk, W.obj, W.thaw⟩

end

/-! ## The run -/

public section
variable [Host] {ρ : RunCfg} {code : List Directive} {F : Fr} {N k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState}
  {A : List (BitVec 64)} {bl : List Blk} {m0 mp : MachineData} {n : Nat} {st : MachineState}
  {R : MachineState → Prop}

omit [Host] in
theorem vObj_mem : (reg m0 .rdi, N) ∈ vObj N m0 := List.mem_singleton_self _

/-- A word of the value at the entry. -/
theorem eload (V : Pre F rt S σ (vObj N m0) bl m0) {o : Nat} (ho : o + 8 ≤ N) :
    (eEnv F N m0).load 1 o 8 = BitVec.ofNat 64 (wordOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8) :=
  LibcWitness.load_of_wordAt ⟨(V.area_obj (st := ⟨m0, 0⟩) (Left.of_kept fun _ h ↦ h) vObj_mem
    (within_add (V.obj _ vObj_mem).2.1 ho (by decide)) (by decide)).1.1, rfl⟩

section
variable (C : Cx ρ code F N k rt S Sf σ A bl m0 mp) (I : Inv F rt S σ bl m0 mp n st)
include C

theorem Cx.within {o w : Nat} (h : o + w ≤ N) (hw : 0 < w) :
    Within (reg m0 .rdi + BitVec.ofNat 64 o) w (reg m0 .rdi) N :=
  within_add (C.V.obj _ vObj_mem).2.1 h hw

/-- The address of a label of the code. -/
theorem Cx.lbl {i : Nat} {l : Label} (h : code[i]? = some (.label l)) :
    Kraken.label! l = Host.addrOf (k + i) := C.hp.label h

include I in
/-- The environment after the pushes is well formed. -/
theorem Cx.wf (ret : BitVec 64) : (tEnv F N m0 st.data ret).WF := by
  have hk := I.tail.kept C.P
  have ho := C.V.area_obj hk vObj_mem within_self C.hN
  have hg := C.V.area_got hk
  refine wf_ro (wf_of_list (fun x hx ↦ ?_)
    (.cons (fun e he ↦ ?_) (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact ⟨C.V.frm_mapped hk, C.V.frm_noWrap⟩
    · exact ho.1
    · exact hg.1
  · rcases List.mem_cons.mp he with rfl | he
    · exact ho.2
    · rw [List.mem_singleton] at he
      subst he
      exact hg.2
  · rw [List.mem_singleton] at he
    subst he
    exact C.V.apart_og vObj_mem within_self C.hN

/-- The bytes of the environment after the pushes are the run's. -/
theorem Cx.tin (dm : DataMem) (m : MachineData) (ret : BitVec 64) : EnvIn (ρ.Rd dm) (ρ.Wr dm) (tEnv F N m0 m ret) :=
  C.G.toPerm.env_in C.V C.G.acc ⟨fun i hi ↦ have h := C.G.toPerm.obj_in C.V vObj_mem within_self dm i hi; ⟨h.1, fun _ ↦ h.2⟩,
    fun i hi ↦ ⟨C.G.got_in dm i hi, fun h ↦ absurd (List.mem_singleton_self 2) h⟩, trivial⟩

/-- `free`'s GOT slot holds `free`'s address, at any state of the run. -/
theorem Cx.got {d : List Blk} (T : Tail F rt S σ bl m0 mp d st) : ∀ i < 8,
    st.data.dmem.get? (gotAddr "free" + BitVec.ofNat 64 i) =
      some (Sym.byteOf (Kraken.label! "free").toBitVec i) := fun i hi ↦
  (T.get_got C.V C.P hi).trans (bytes_of_wordAt (C.V.pre.2.2.2.2.1.1 "free" (by decide)).1 i hi)

include I in
/-- **`tS` matches** a state of the run. -/
theorem Cx.mt (ret : BitVec 64) : Match (tEnv F N m0 st.data ret) (tS F N) st.data := by
  have hm := match_ofMachine_ro (m := st.data) (ro := [2])
    (regions := [frm F m0, (reg m0 .rdi, N), (gotAddr "free", 8)])
    (vars := fun _ ↦ 0) (ret := ret) (sregions := [F.P + 16, N, 8])
    (known := [(.rsp, .ptr 0 8), (.rbx, .ptr 1 0)]) (labels := []) (bounds := [])
    (aliases := [(.label "free@GOTPCREL", 2, 0)]) ⟨rfl, rfl, rfl, trivial⟩
    ⟨I.tail.rsp.trans frm8.symm, I.rbx.trans (BitVec.add_zero _).symm, trivial⟩ trivial trivial
    ⟨(BitVec.add_zero _).symm, trivial⟩
  apply hm.withKnownBytes (r := 2) (off := 0) (n := 8) (v := .label "free")
  intro i hi
  rw [Nat.zero_add]
  exact C.got I.tail i hi

include I in
/-- A word of the value at a state of the run: its entry value. -/
theorem Cx.load {o : Nat} (ho : o + 8 ≤ N) (ret : BitVec 64) : (tEnv F N m0 st.data ret).load 1 o 8 =
    BitVec.ofNat 64 (wordOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 8) := by
  have hW := C.within ho (by decide)
  refine LibcWitness.load_of_wordAt ⟨?_, I.tail.wordOf_obj C.V C.P vObj_mem hW⟩
  exact (C.V.area_obj (I.tail.kept C.P) vObj_mem hW (by decide)).1.1

include I in
/-- Field `f` of the value at offset `o`, at a state of the run. -/
theorem Cx.field {o f : Nat} (ho : o + 8 * f + 8 ≤ N) (ret : BitVec 64) :
    (tEnv F N m0 st.data ret).load 1 (o + 8 * f) 8 =
      BitVec.ofNat 64 (fieldOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) f) := by
  rw [C.load I ho ret, fieldOf_off]

include I in
/-- The first word of the value at offset `o`, at a state of the run. -/
theorem Cx.cap {o : Nat} (ho : o + 8 ≤ N) (ret : BitVec 64) : (tEnv F N m0 st.data ret).load 1 o 8 =
    BitVec.ofNat 64 (fieldOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 0) :=
  C.field I (f := 0) (by omega) ret

include I in
/-- **A test**: nothing written. -/
theorem Cx.test {a w : Nat} {c : SBool} {l : Label} {xs : List (Reg64 × Sym)} (hT : Test code F N a w c l xs)
    (hlen : a + w ≤ code.length) (hw : 0 < w) (hpc : st.pc = Host.addrOf (k + a))
    (cont : ∀ st', Inv F rt S σ bl m0 mp n st' → st'.data.dmem = st.data.dmem →
      (∀ x ∈ xs, st'.data.regs.get64 x.1 = x.2.eval (tEnv F N m0 st.data 0)) →
      st'.pc = (if c.eval (tEnv F N m0 st.data 0) then Kraken.label! l else Host.addrOf (k + (a + w))) →
      Eventually ρ.tr R st') : Eventually ρ.tr R st := by
  obtain ⟨S', x, hx, rfl, hmem, hsame, hxs⟩ := hT
  have hm := C.mt I 0
  refine I.tail.testR C.G.acc (C.tin _ _ _) (sl_in C.hp hlen hw) hx (C.wf I 0) hm rfl hmem (hsame .rsp (by simp)) hpc
    fun st1 B1 hm1 hd1 hpc1 ↦ ?_
  have kp : ∀ r ∈ tRegs F, st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦ kept_of_same hm hm1 hsame hr
  refine cont st1 ⟨B1, (kp .rbx (by simp)).trans I.rbx,
    fun r hr ↦ (kp r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))).trans (I.kept r hr)⟩ hd1
    (fun x hx ↦ hm1.regs _ _ (hxs x hx)) ?_
  rw [hpc1, sl_len hlen, Nat.add_assoc]

/-- **A call of `free` on the next block**, at the address `x`. -/
theorem Cx.free {pre : List (BitVec 64)} (I : Inv F rt S σ bl m0 mp pre.length st) {a w : Nat} {v : Sym}
    {x : BitVec 64} (hT : Call code F N a w "free" v) (hlen : a + w ≤ code.length) (hw : 0 < w)
    (hpre : pre ++ [x] <+: A) (hv : ∀ ret, v.eval (tEnv F N m0 st.data ret) = x)
    (hpc : st.pc = Host.addrOf (k + a))
    (cont : ∀ st', Inv F rt S σ bl m0 mp (pre ++ [x]).length st' → st'.pc = Host.addrOf (k + (a + w)) →
      Eventually ρ.tr R st') : Eventually ρ.tr R st := by
  obtain ⟨b, rr, hbe, hb1, hbt⟩ := take_next C.hA hpre
  obtain ⟨S', y, hx, rfl, hmem, hrsp, hkeep, hrdi⟩ := hT
  refine I.tail.callR C.V C.P C.G C.hSf (C.tin _ _ _) (sl_in C.hp hlen hw) hx (C.wf I _) rfl (C.mt I _) rfl rfl
    hmem hrsp hkeep hrdi ((hv _).trans hb1.symm) hpc (r := rr) ⟨[], by rw [List.append_nil, hbe]⟩
    (hal := C.hal) fun st3 B3 hpc3 hsv3 _ ↦ cont st3 ⟨by rw [hbt]; exact B3, (hsv3 .rbx rfl).trans I.rbx,
      fun r hr ↦ (hsv3 r (kRegs_saved hr)).trans (I.kept r hr)⟩ ?_
  rw [hpc3, sl_len hlen, Nat.add_assoc]

/-- **A `Vec`'s buffer after its capacity's test** (the `Vec` at `o`): given back if its capacity is not
zero, by the call at `a`; on to `l`, after the call. -/
theorem Cx.vecTail {pre : List (BitVec 64)} (I : Inv F rt S σ bl m0 mp pre.length st) {o p a w i : Nat} {l : Label}
    (hT : Call code F N a w "free" (.load 1 p 8)) (hp : o + 8 = p) (hi : a + w = i) (hlen : i ≤ code.length)
    (hw : 0 < w) (hl : code[i]? = some (.label l)) (ho : o + 16 ≤ N)
    (hpre : pre ++ vecFree m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) <+: A)
    (hpc : st.pc = if fieldOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 0 = 0 then Kraken.label! l
      else Host.addrOf (k + a))
    (cont : ∀ st', Inv F rt S σ bl m0 mp (pre ++ vecFree m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o)).length st' →
      st'.pc = Host.addrOf (k + i) → Eventually ρ.tr R st') :
    Eventually ρ.tr R st := by
  subst hp hi
  by_cases hz : fieldOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 0 = 0
  · simp only [hz, ↓reduceIte] at hpc
    exact cont st (by rw [vecFree_zero hz, List.append_nil]; exact I) (hpc.trans (C.lbl hl))
  · simp only [hz, ↓reduceIte] at hpc
    rw [vecFree_ne hz] at hpre cont
    exact C.free I hT hlen hw hpre (fun ret ↦ C.field I (f := 1) (by omega) ret) hpc cont

/-- **A `Vec`'s buffer**, from its capacity's test at `a`. -/
theorem Cx.vec {pre : List (BitVec 64)} (I : Inv F rt S σ bl m0 mp pre.length st) {o p a w a' w' i : Nat} {l : Label}
    (hT : Test code F N a w (cz o) l) (hT' : Call code F N a' w' "free" (.load 1 p 8))
    (hp : o + 8 = p) (ha : a + w = a') (hw : 0 < w) (hi : a' + w' = i) (hlen : i ≤ code.length) (hw' : 0 < w')
    (hl : code[i]? = some (.label l)) (ho : o + 16 ≤ N)
    (hpre : pre ++ vecFree m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) <+: A) (hpc : st.pc = Host.addrOf (k + a))
    (cont : ∀ st', Inv F rt S σ bl m0 mp (pre ++ vecFree m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o)).length st' →
      st'.pc = Host.addrOf (k + i) → Eventually ρ.tr R st') :
    Eventually ρ.tr R st := by
  refine C.test I hT (by omega) hw hpc fun st1 I1 _ _ hpc1 ↦ C.vecTail I1 hT' hp hi hlen hw' hl ho hpre ?_ cont
  rw [cz_eval (C.cap I (by omega) 0) (wordOf_lt8 _ _), ha] at hpc1
  simpa only [decide_eq_true_eq] using hpc1

/-- An `Option<Vec>`'s buffer, from its capacity's signed test at `a`. -/
theorem Cx.optVec {pre : List (BitVec 64)} (I : Inv F rt S σ bl m0 mp pre.length st) {o p a w a' w' i : Nat} {l : Label}
    (hT : Test code F N a w (sle o) l) (hT' : Call code F N a' w' "free" (.load 1 p 8))
    (hp : o + 8 = p) (ha : a + w = a') (hw : 0 < w) (hi : a' + w' = i) (hlen : i ≤ code.length) (hw' : 0 < w')
    (hl : code[i]? = some (.label l)) (ho : o + 16 ≤ N)
    (hpre : pre ++ optVecFree m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) <+: A) (hpc : st.pc = Host.addrOf (k + a))
    (cont : ∀ st', Inv F rt S σ bl m0 mp
        (pre ++ optVecFree m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o)).length st' →
      st'.pc = Host.addrOf (k + i) → Eventually ρ.tr R st') :
    Eventually ρ.tr R st := by
  subst hp hi
  refine C.test I hT (by omega) hw hpc fun st1 I1 _ _ hpc1 ↦ ?_
  rw [sle_eval (C.cap I (by omega) 0) (wordOf_lt8 _ _), ha] at hpc1
  by_cases hz : fieldOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 0 = 0 ∨
      2 ^ 63 ≤ fieldOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 0
  · rw [decide_eq_true hz, ite_eq_left_of_eq_true _ _ (eq_self true)] at hpc1
    refine cont st1 ?_ (hpc1.trans (C.lbl hl))
    rw [optVecFree, ite_eq_left_of_eq_true _ _ (eq_true hz), List.append_nil]
    exact I1
  · rw [decide_eq_false hz, ite_eq_right_of_eq_false _ _ Bool.false_eq_true] at hpc1
    rw [optVecFree, ite_eq_right_of_eq_false _ _ (eq_false hz)] at hpre cont
    exact C.free I1 hT' hlen hw' hpre (fun ret ↦ C.field I1 (f := 1) (by omega) ret) hpc1 cont

/-- **A call of the drop of the field at `o`** (`leaq o(%rbx), %rdi`), by its contract with the hole
left alone: the field's blocks given back. -/
theorem Cx.glue {pre : List (BitVec 64)} (I : Inv F rt S σ bl m0 mp pre.length st) {entry : Label} {size : Nat}
    {ok : DataMem → BitVec 64 → Prop} {free : DataMem → BitVec 64 → List (BitVec 64)}
    {reads : DataMem → BitVec 64 → List HeapBlock} (L : Lay size ok free reads) {Sc : Nat}
    (hs : GlueSpecE ρ entry size ok free reads rt (Sc + 8)) (hSc : Sc + 8 ≤ S) {o a w i : Nat}
    (hT : Call code F N a w entry (.ptr 1 (o : Int))) (hi : a + w = i) (hlen : i ≤ code.length) (hw : 0 < w)
    (ho : o + size ≤ N) (hsz : 0 < size) (hpos : ∀ b ∈ bl, 0 < b.2)
    (hok : ok m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o))
    (hreads : ∀ r ∈ reads m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o), ∃ b ∈ bl, Within r.1 r.2 b.1 b.2)
    (hpre : pre ++ free m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) <+: A) (hpc : st.pc = Host.addrOf (k + a))
    (cont : ∀ st', Inv F rt S σ bl m0 mp (pre ++ free m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o)).length st' →
      st'.pc = Host.addrOf (k + i) → Eventually ρ.tr R st') :
    Eventually ρ.tr R st := by
  subst hi
  obtain ⟨S', x, hx, rfl, hmem, hrsp, hkeep, hrdi⟩ := hT
  have V := C.V
  -- The field's blocks `seg`, after the first `pre.length`.
  let T := reg m0 .rdi + BitVec.ofNat 64 o
  let n2 := pre.length
  let Ln := (free m0.dmem T).length
  let seg := (bl.drop n2).take Ln
  have hseg_map : seg.map (·.1) = free m0.dmem T := by
    obtain ⟨t, ht⟩ := hpre
    have h : bl.map (·.1) = pre ++ (free m0.dmem T ++ t) := by rw [C.hA, ← ht, List.append_assoc]
    rw [List.map_take, List.map_drop, h, List.drop_left' rfl, List.take_left' rfl]
  have hsplit : bl.take n2 ++ seg ++ (bl.drop n2).drop Ln = bl := by
    rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  have hseg_sub : ∀ b ∈ seg, b ∈ bl := fun b hb ↦ List.mem_of_mem_drop (List.mem_of_mem_take hb)
  have hRseg : ∀ r ∈ reads m0.dmem T, ∃ b ∈ seg, Within r.1 r.2 b.1 b.2 := fun r hr ↦
    within_seg V.pre.2.2.1.2.1 V.live hpos hseg_sub (L.mem hok r hr).1
      (by rw [hseg_map]; exact (L.mem hok r hr).2) (hreads r hr)
  have hnw := (V.obj _ vObj_mem).2.1
  have hW : Within T size (reg m0 .rdi) N := C.within ho hsz
  have hobjs : ∀ q ∈ [(T, size)], NoWrap q.1 q.2 ∧ GotApart q.1 q.2 ∧
      ∀ i < q.2, ∃ o' ∈ vObj N m0, InRange o'.1 o'.2 (q.1 + BitVec.ofNat 64 i) := by
    intro q hq
    rw [List.mem_singleton] at hq
    subst hq
    refine ⟨hW.noWrap hnw, fun l hl i hi h ↦ ?_, fun i hi ↦ ⟨_, vObj_mem, hW.inRange hnw hi⟩⟩
    obtain ⟨e, hi'⟩ := inRange_eq_add h
    exact (V.obj _ vObj_mem).2.2.2 l hl i hi (by rw [e]; exact hW.inRange hnw hi')
  have hrst : (rspOf st.data).toNat = (rspOf m0).toNat - F.P := by
    rw [I.tail.rsp]
    exact toNat_sub_of_le (by have := V.T; omega)
  have hslot : ∀ p, InRange (rspOf st.data - 8#64) 8 p → scratchRet m0 (S + F.P + 8) p := fun p h ↦ by
    have := V.T
    have := V.top
    rw [inRange_num (by rw [toNat_sub_of_le (S := 8) (by omega), hrst]) (by omega)] at h
    rw [scratchRet_iff V.T V.top]
    omega
  -- What the callee reads, at its entry: the entry's values.
  have hX : ∀ m, Match (tEnv F N m0 st.data (Host.addrOf (k + a + (sl code a w).length)).toBitVec) S' m →
      SameOutside st.data.dmem m.dmem (InRange (rspOf st.data - 8#64) 8) →
      GlueX ok free reads T seg m := by
    intro m hmS hso
    have hag : ∀ p, (InRange (reg m0 .rdi) N p ∨ ∃ b ∈ seg, InRange b.1 b.2 p) →
        m.dmem.get? p = m0.dmem.get? p := by
      intro p hp'
      have hnot : ¬ InRange (rspOf st.data - 8#64) 8 p := fun hs ↦ by
        rcases hp' with h | ⟨b, hb, h⟩
        · exact (V.obj_off vObj_mem h).2.1 (hslot p hs)
        · exact V.blk_off (hseg_sub b hb) h (hslot p hs)
      rw [hso p hnot]
      rcases hp' with h | ⟨b, hb, h⟩
      · exact I.tail.get_obj V C.P vObj_mem h
      · exact I.tail.get_blk V C.P (hseg_sub b hb) (notin_of_pfx ⟨_, hsplit⟩ V.nodup hb) h
    obtain ⟨hf, hrd, hok'⟩ := L.congr (d := m0.dmem) (d' := m.dmem) (c := T)
      (fun i hi ↦ hag _ (.inl (hW.inRange hnw hi))) fun r hr i hi ↦ by
        obtain ⟨b, hb, hWb⟩ := hRseg r hr
        exact hag _ (.inr ⟨b, hb, hWb.inRange (V.blk (hseg_sub b hb)).2.2 hi⟩)
    refine ⟨?_, hok' hok, by rw [hf]; exact hseg_map, fun b hb ↦ hpos b (hseg_sub b hb), by rw [hrd]; exact hRseg⟩
    show m.regs.get64 .rdi = _
    rw [hmS.regs .rdi _ hrdi]
    exact congrArg (reg m0 .rdi + ·) (BitVec.ofInt_natCast 64 o)
  refine I.tail.callDropR V C.P C.G (Fc := cF) (Sc := Sc) (by show Sc + 0 + 8 ≤ S; omega) cF_ok
    (hal := C.hal) (X := GlueX ok free reads T seg) (fun σc ↦ glue_callee hs T seg σc) hobjs
    (List.pairwise_singleton _ _) (C.tin _ _ _) (sl_in C.hp hlen hw) hx (C.wf I _) rfl (C.mt I _) rfl rfl hmem hrsp hkeep hpc
    (r := (bl.drop n2).drop Ln) ⟨[], by rw [List.append_nil, hsplit]⟩
    hX fun st3 B3 hpc3 hsv3 _ ↦ cont st3 ⟨?_, (hsv3 .rbx rfl).trans I.rbx,
      fun r hr ↦ (hsv3 r (kRegs_saved hr)).trans (I.kept r hr)⟩ (by rw [hpc3, sl_len hlen, Nat.add_assoc])
  rw [List.length_append, List.take_add]
  exact B3

omit C in
include I in
/-- Each callee-saved register at the end. -/
theorem Inv.cover {Sx : SState} (hk : ∀ r ∈ kRegs F, Sx.reg r = some (.reg r)) : Cover F m0 st Sx := by
  have key : ∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], (∃ o, (r, o) ∈ F.saved) ∨
      (st.data.regs.get64 r = m0.regs.get64 r ∧ Sx.reg r = some (.reg r)) := by
    intro r hr
    by_cases h : F.saved.any (·.1 == r) = true
    · obtain ⟨x, hx, he⟩ := List.any_eq_true.mp h
      exact .inl ⟨x.2, by rw [← Reg64.eq_of_beq he]; exact hx⟩
    · have hr' : r ∈ kRegs F := List.mem_filter.mpr ⟨hr, by simpa using h⟩
      exact .inr ⟨I.kept r hr', hk r hr'⟩
  refine Cover.of fun r hr ↦ ?_
  cases r <;> first
    | exact absurd hr (by decide)
    | exact key _ (by simp)

/-- **The return**, the blocks all given back. -/
theorem Cx.ret (I : Inv F rt S σ bl m0 mp A.length st) {a w : Nat} (hT : Ret code F N a w)
    (hlen : a + w ≤ code.length) (hw : 0 < w) (hpc : st.pc = Host.addrOf (k + a)) :
    Eventually ρ.tr (Done F rt S σ bl m0) st := by
  obtain ⟨SR, x, hx, rfl, hmem, hrsp, hsv, hk⟩ := hT
  have B := I.tail
  rw [take_all C.hA] at B
  exact ret_doneR C.V C.P C.G.acc B (rest := [(reg m0 .rdi, N), (gotAddr "free", 8)]) (ro := [2]) (C.tin _ _ _) (sl_in C.hp hlen hw)
    hx (C.wf I 0) (C.mt I 0) hmem hrsp hsv (I.cover hk) hpc

/-- **The tail call of `free` on the last block**, at the address `x`. -/
theorem Cx.freeTail {pre : List (BitVec 64)} (I : Inv F rt S σ bl m0 mp pre.length st) {a w : Nat} {v : Sym}
    {x : BitVec 64} (hT : FreeTail code F N a w v) (hlen : a + w ≤ code.length) (hw : 0 < w)
    (hA : pre ++ [x] = A) (hv : v.eval (tEnv F N m0 st.data 0) = x) (hpc : st.pc = Host.addrOf (k + a)) :
    Eventually ρ.tr (Done F rt S σ bl m0) st := by
  obtain ⟨SR, y, hx, rfl, hmem, hrsp, ⟨hsv, hk⟩, hrdi⟩ := hT
  obtain ⟨b, -, -, hb1, hbt⟩ := take_next C.hA (by rw [hA])
  have hend : bl.take pre.length ++ [b] = bl := by
    rw [← hbt, hA]
    exact take_all C.hA
  exact free_done_memR C.V C.P C.G C.hSf hend I.tail (stx := st) rfl (rest := [(reg m0 .rdi, N), (gotAddr "free", 8)]) (ro := [2])
    (C.tin _ _ _) (sl_in C.hp hlen hw) hx (C.wf I 0) (C.mt I 0) hmem hrsp hsv (I.cover hk) hrdi (hv.trans hb1.symm) hpc

/-- **The end with a `Vec`'s buffer** (the `Vec` at `o`): its capacity's test, then the tail call of
`free` or the return. -/
theorem Cx.vecEnd {pre : List (BitVec 64)} (I : Inv F rt S σ bl m0 mp pre.length st) {o p a w a' w' b w2 : Nat}
    {l : Label} (hT : Test code F N a w (cz o) l) (hT' : FreeTail code F N a' w' (.load 1 p 8))
    (hR : Ret code F N b w2) (hp : o + 8 = p) (ha : a + w = a') (hw : 0 < w) (hlen : a' + w' ≤ code.length) (hw' : 0 < w')
    (hl : code[b]? = some (.label l)) (hlen2 : b + w2 ≤ code.length) (hw2 : 0 < w2) (ho : o + 16 ≤ N)
    (hA : pre ++ vecFree m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) = A) (hpc : st.pc = Host.addrOf (k + a)) :
    Eventually ρ.tr (Done F rt S σ bl m0) st := by
  subst hp
  refine C.test I hT (by omega) hw hpc fun st1 I1 _ _ hpc1 ↦ ?_
  rw [cz_eval (C.cap I (by omega) 0) (wordOf_lt8 _ _), ha] at hpc1
  by_cases hz : fieldOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 o) 0 = 0
  · simp only [hz, decide_true, ↓reduceIte] at hpc1
    rw [vecFree_zero hz, List.append_nil] at hA
    exact C.ret (hA ▸ I1) hR hlen2 hw2 (hpc1.trans (C.lbl hl))
  · simp only [hz, decide_false, Bool.false_eq_true, ↓reduceIte] at hpc1
    rw [vecFree_ne hz] at hA
    exact C.freeTail I1 hT' hlen hw' hA (C.field I1 (f := 1) (by omega) 0) hpc1

end

/-! ## The prologue and the contract -/

/-- **The prologue**, to its first test's exits: `Cx` and `Inv … 0`. -/
theorem enter (hp : Placed code k) (V : Pre F rt S σ (vObj N m0) bl m0) (G : Grant ρ Sf F rt S σ (vObj N m0) bl m0) (hSf : Sf ≤ S) (hN : 0 < N)
    (hA : bl.map (·.1) = A) {entry l : Label} {w : Nat} {c : SBool}
    {xs : List (Reg64 × Sym)} (l0 : code[0]? = some (.label entry)) (hT : Enter code F N w c l xs)
    (hlen : w ≤ code.length) (hw : 0 < w)
    (cont : ∀ st, Cx ρ code F N k rt S Sf σ A bl m0 st.data →
      Inv F rt S σ bl m0 st.data ([] : List (BitVec 64)).length st →
      (∀ x ∈ xs, st.data.regs.get64 x.1 = x.2.eval (eEnv F N m0)) →
      st.pc = (if c.eval (eEnv F N m0) then Kraken.label! l else Host.addrOf (k + w)) →
      Eventually ρ.tr R st) (hal : F.P % 16 = 8 := by decide) :
    Eventually ρ.tr R ⟨m0, Kraken.label! entry⟩ := by
  obtain ⟨S1, x, hx, rfl, hfind, hwr, hrsp1, hrbx1, hk1, hxs⟩ := hT
  have hL : Left σ bl [] m0 (⟨m0, 0⟩ : MachineState).data.dmem := Left.of_kept fun _ h ↦ h
  have hTa := V.area_obj hL vObj_mem within_self hN
  have hwf : (eEnv F N m0).WF := wf_of_list (fun x hx ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨V.frm_mapped hL, V.frm_noWrap⟩
      · exact hTa.1)
    (.cons (fun e he ↦ by rw [List.mem_singleton] at he; subst he; exact hTa.2)
      (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil))
  have hm0 : Match (eEnv F N m0) (eS F N) m0 :=
    match_ofMachine ⟨rfl, rfl, trivial⟩
      ⟨((frame_rsp (m := m0) (rest := [(reg m0 .rdi, N)]) (F.P + 8) 0).trans (BitVec.add_zero _)).symm,
        (BitVec.add_zero _).symm, trivial⟩ trivial trivial trivial
  rw [hp.label l0]
  have hlen' : 0 + w ≤ code.length := by omega
  have hin : EnvIn (ρ.Rd m0.dmem) (ρ.Wr m0.dmem) (eEnv F N m0) := G.toPerm.env_in V G.acc (ro := [])
    ⟨fun i hi ↦ have h := G.toPerm.obj_in V vObj_mem within_self m0.dmem i hi; ⟨h.1, fun _ ↦ h.2⟩, trivial⟩
  refine G.acc.exec (st := ⟨m0, _⟩) (sl_in hp hlen' hw) hx hwf.toWFRo hin (fun _ h ↦ by cases h) rfl hm0 fun st1 hm1 hpc1 ↦ ?_
  have hdf1 : st1.data.df = m0.df := hm1.df.trans hm0.df.symm
  have P := V.pushed hwf hm1 hfind hwr hrsp1
  simp only [PcOk] at hpc1
  rw [sl_len hlen', Nat.add_zero] at hpc1
  exact cont st1 ⟨hp, G, hSf, hN, V, P, hA, hal⟩
    ⟨⟨P.rsp, hdf1.trans V.df.df, ⟨σ, Frame.refl P.pre, rfl⟩, List.take_prefix _ _, ProverAsm.Runtime.HoleKept.refl _⟩,
      by rw [hm1.regs .rbx _ hrbx1]; exact BitVec.add_zero _, fun r hr ↦ by rw [hm1.regs r _ (hk1 r hr)]; rfl⟩
    (fun x hx ↦ hm1.regs _ _ (hxs x hx)) hpc1

/-- **The contract from a run in `Shim.Drop.Run`'s form**, `F.P + 8` bytes of its stack the drop's own. -/
theorem glueE (hρ : ρ.Acc) (hrt : rt = ρ.rt) (hfree : ∀ σ n, FreeFn ρ rt Sf σ n) {entry : Label} {ok : DataMem → BitVec 64 → Prop} {free : DataMem → BitVec 64 → List (BitVec 64)}
    {reads : DataMem → BitVec 64 → List HeapBlock} (hF : F.Ok) (hS : F.P + 8 ≤ S)
    (h : ∀ σ bl m0, ok m0.dmem (reg m0 .rdi) → Pre F rt (S - (F.P + 8)) σ (vObj N m0) bl m0 →
      Grant ρ Sf F rt (S - (F.P + 8)) σ (vObj N m0) bl m0 →
      bl.map (·.1) = free m0.dmem (reg m0 .rdi) → (∀ b ∈ bl, 0 < b.2) →
      (∀ r ∈ reads m0.dmem (reg m0 .rdi), ∃ b ∈ bl, Within r.1 r.2 b.1 b.2) →
      Eventually ρ.tr (Done F rt (S - (F.P + 8)) σ bl m0) ⟨m0, Kraken.label! entry⟩) :
    GlueSpecE ρ entry N ok free reads rt S := by
  intro σ bl m0 ⟨⟨hok, hpre, hdf, hobj, hga, hmap, hnd, hlive, hbl, hreads⟩, hI⟩
  have eS' : S - (F.P + 8) + F.P + 8 = S := by omega
  obtain ⟨hm, hnw, hown⟩ := hobj _ List.mem_cons_self
  have V : Pre F rt (S - (F.P + 8)) σ (vObj N m0) bl m0 :=
    { ok := hF
      pre := by rw [eS']; exact hpre
      df := hdf
      obj := fun o ho ↦ by
        rw [List.mem_singleton] at ho
        subst ho
        exact ⟨hm, hnw, fun i hi ↦ by rw [eS']; exact hown i hi, hga _ List.mem_cons_self⟩
      objsApart := List.pairwise_singleton _ _
      live := fun b hb ↦ (hlive b hb).1
      nodup := hnd
      blocks := fun b hb i hi ↦ ⟨by rw [eS']; exact (hbl b hb i hi).2, (hbl b hb i hi).1⟩ }
  refine Eventually.monoR (h σ bl m0 hok V { hI.perm F eS' with acc := hρ, rtE := hrt, free := hfree } hmap (fun b hb ↦ (hlive b hb).2) hreads) fun st hd ↦ ?_
  obtain ⟨hpc, hrsp, hpost⟩ := hd.spec
  unfold Shim.Drop.Post at hpost
  rw [eS'] at hpost
  exact ⟨hpc, hrsp, hpost, hd.hole⟩

end

end ProverX64V3Clmul.DropGlue.Obj
