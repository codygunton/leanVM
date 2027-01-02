module

public import ProverX64V3Clmul.DropGlue.Obj
public import ProverAsm.Heavy

/-!
# The drop glue of a value made of `Vec`s: the steps

A drop glue that calls only `free` is a list of parts: a `Vec` field of the value, and a `Vec` of elements that own `Vec`s, by a loop. Both free, field by field, the buffer of each `Vec` whose capacity is not zero.
This module has the kernel's checks of the blocks (`Q`, `CallF`, `FldChk`, `FsChk`, `RowsChk`, `EndChk`) and the step of each:

- `Cx.quiet`, `Cx.jmp`, `Cx.call`: a block that writes nothing, to a test or a jump; a call of `free`;
- `Cx.fld`, `Cx.flds`: a field, the fields of an element;
- `Cx.rows`: the loop over the elements of a `Vec`;
- `Cx.fin`: the last field, freed by a tail call.

A field is at an offset of an area (`Area`): the value, or an element in a block that is not freed yet.
-/

namespace ProverX64V3Clmul.DropGlue.Fields

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Calib
open ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Shim.Drop ProverAsm.Model.End
open ProverX64V3Clmul.DropGlue.RowSet (Runs Same cz cz_eval tz tz_eval wordOf_lt8 take_next take_all kept_of_same bytes_of_wordAt upToL upToL_succ upToL_prefix upToL_zero not_mem_take)
open NativeRustcX64.Sym.Cfg (allOf_of_forall)
open ProverX64V3Clmul.DropGlue.Obj (sl sl_len sl_in kRegs kRegs_saved sle sle_eval)

@[expose] public section

/-! ## The fields -/

/-- **A `Vec` field**: its offset, and whether its capacity also says that there is none (`Option<Vec>`, from `2 ^ 63` on). -/
structure Fld where
  o : Nat
  neg : Bool := false
  deriving DecidableEq

/-- What its drop frees. -/
def Fld.free (f : Fld) (d : DataMem) (a : BitVec 64) : List (BitVec 64) :=
  if f.neg then optVecFree d (a + BitVec.ofNat 64 f.o) else vecFree d (a + BitVec.ofNat 64 f.o)

/-- The test that skips it, its area in region 1. -/
abbrev Fld.c (f : Fld) : SBool := if f.neg then sle f.o else cz f.o

/-- What the drop of the fields `fs` of the value at `a` frees. -/
def fsFree (fs : List Fld) (d : DataMem) (a : BitVec 64) : List (BitVec 64) := fs.flatMap fun f ↦ f.free d a

/-- **A `Vec` of elements that own `Vec`s**: its offset `o`, an element's bytes `sz` and fields `fs`; in the code, the cursor's offset `cu` in an element, whether the cursor moves by a subtraction (`sub`), the
number of directives of the loop's head (`hw`), and of those that align the turn (`al`). -/
structure Rows where
  o : Nat
  sz : Nat
  fs : List Fld
  cu : Nat
  hw : Nat := 5
  sub : Bool := false
  al : Nat := 1
  deriving DecidableEq

/-- The first `n` elements' buffers. -/
def Rows.freeTo (R : Rows) (d : DataMem) (a : BitVec 64) (n : Nat) : List (BitVec 64) :=
  upToL (fun i ↦ fsFree R.fs d (ptrOf d (a + BitVec.ofNat 64 R.o) 1 + BitVec.ofNat 64 (R.sz * i))) n

/-- The elements' buffers. -/
def Rows.free (R : Rows) (d : DataMem) (a : BitVec 64) : List (BitVec 64) := R.freeTo d a (fieldOf d (a + BitVec.ofNat 64 R.o) 2)

/-! ## The checks -/

/-- The callee-saved registers but RSP. -/
abbrev cs : List Reg64 := [.rbx, .rbp, .r12, .r13, .r14, .r15]

/-- Membership of a register, by `Reg64`'s own test. -/
scoped instance memDec (r : Reg64) (l : List Reg64) : Decidable (r ∈ l) :=
  decidable_of_iff (l.any (· == r) = true) ⟨fun h ↦ by obtain ⟨x, hx, he⟩ := List.any_eq_true.mp h; exact Reg64.eq_of_beq he ▸ hx, fun h ↦ List.any_eq_true.mpr ⟨r, h, by cases r <;> rfl⟩⟩

/-- A block's state: region 0 the frame, region 1 an area of `z` bytes, region 2 `free`'s GOT slot; the registers `rs`. -/
def kS (F : Fr) (z : Nat) (rs : List (Reg64 × Sym)) : SState :=
  SState.withKnownBytes (init [F.P + 16, z, 8] ((.rsp, .ptr 0 8) :: rs) [] [] [(.label "free@GOTPCREL", 2, 0)]) 2 0 8 (.label "free")

/-- The label at directive `i`. -/
def lab (code : List Directive) (i : Nat) : Label := match code[i]? with | some (.label l) => l | _ => ""

abbrev IsLab (code : List Directive) (i : Nat) : Prop := code[i]? = some (.label (lab code i))

/-- **A block that writes nothing**: the `n` directives from `a`, to the exit `x`, the registers `keep` kept and `out` set. -/
def Q (code : List Directive) (F : Fr) (z : Nat) (rs : List (Reg64 × Sym)) (a n : Nat) (x : Exit) (keep : List Reg64) (out : List (Reg64 × Sym)) : Prop :=
  Runs (sl code a n) (kS F z rs) fun S' y ↦ y = x ∧ S'.mem = [] ∧ Same (.rsp :: keep) (kS F z rs) S' ∧ ∀ p ∈ out, S'.reg p.1 = some p.2

instance (code : List Directive) (F : Fr) (z : Nat) (rs : List (Reg64 × Sym)) (a n : Nat) (x : Exit) (keep : List Reg64) (out : List (Reg64 × Sym)) : Decidable (Q code F z rs a n x keep out) := by delta Q; exact inferInstance

/-- **A call of `free`** with `v` in RDI. -/
def CallF (code : List Directive) (F : Fr) (z : Nat) (rs : List (Reg64 × Sym)) (a n : Nat) (v : Sym) : Prop :=
  Runs (sl code a n) (kS F z rs) fun S' y ↦ y = .call "free" ∧ S'.mem = [⟨0, 0, 8, .retAddr⟩] ∧ S'.reg .rsp = some (.ptr 0 0) ∧ keeps (kS F z rs) S' = true ∧ S'.reg .rdi = some v

instance (code : List Directive) (F : Fr) (z : Nat) (rs : List (Reg64 × Sym)) (a n : Nat) (v : Sym) : Decidable (CallF code F z rs a n v) := by delta CallF; exact inferInstance

/-- **A field**: its test, `w` directives from `a`, the call with `v` in RDI, and, if `j`, a jump; on at the label at `l`. The registers `rs'` are known at the test. -/
def FldChk (code : List Directive) (F : Fr) (z : Nat) (rs' rs : List (Reg64 × Sym)) (f : Fld) (a w : Nat) (v : Sym) (l : Nat) (j : Bool) : Prop :=
  IsLab code l ∧ a + w + 3 ≤ code.length ∧ 0 < w ∧ f.o + 16 ≤ z ∧ Q code F z rs' a w (.cond f.c (lab code l)) cs [] ∧ CallF code F z rs (a + w) 2 v ∧
    (j = true → Q code F z rs (a + w + 2) 1 (.jump (lab code l)) cs []) ∧ (j = false → a + w + 2 = l)

instance (code : List Directive) (F : Fr) (z : Nat) (rs' rs : List (Reg64 × Sym)) (f : Fld) (a w : Nat) (v : Sym) (l : Nat) (j : Bool) : Decidable (FldChk code F z rs' rs f a w v l j) := by delta FldChk; exact inferInstance

/-- The registers in the loop: the cursor and `free`. -/
abbrev lR (cu : Nat) : List (Reg64 × Sym) := [(.r12, .ptr 1 cu), (.r13, .label "free")]

/-- **The fields of an element**, from `p`; after the last on at the label at `t`. -/
def FsChk (code : List Directive) (F : Fr) (z cu t : Nat) : Nat → List Fld → Prop
  | _, [] => False
  | p, [f] => FldChk code F z (lR cu) (lR cu) f p 3 (.load 1 (f.o + 8) 8) t true
  | p, f :: g :: fs => FldChk code F z (lR cu) (lR cu) f p 3 (.load 1 (f.o + 8) 8) (p + 5) false ∧ FsChk code F z cu t (p + 5) (g :: fs)

instance decFs (code : List Directive) (F : Fr) (z cu t : Nat) : (p : Nat) → (fs : List Fld) → Decidable (FsChk code F z cu t p fs)
  | _, [] => isFalse id
  | p, [f] => inferInstanceAs (Decidable (FldChk code F z (lR cu) (lR cu) f p 3 (.load 1 (f.o + 8) 8) t true))
  | p, f :: g :: fs =>
    have := decFs code F z cu t (p + 5) (g :: fs)
    inferInstanceAs (Decidable (FldChk code F z (lR cu) (lR cu) f p 3 (.load 1 (f.o + 8) 8) (p + 5) false ∧ FsChk code F z cu t (p + 5) (g :: fs)))

/-- The cursor after a turn. -/
abbrev Rows.adv (R : Rows) : Sym := if R.sub then .bin .sub .W64 (.reg .r12) (.lit (2 ^ 64 - R.sz)) else .bin .add .W64 (.lit R.sz) (.reg .r12)

/-- The elements left after a turn. -/
abbrev dec : Sym := .bin .sub .W64 (.reg .r15) (.lit 1)

/-- The end of the loop over `R`, its head at `h`. -/
abbrev Rows.e (R : Rows) (h : Nat) : Nat := h + R.hw + R.al + 8 + 5 * R.fs.length

/-- **The loop over the elements of a `Vec`**, its head at `h`: the head, the setup, the turn, the fields. The value is in `rT`, the buffer's address goes to `rB`. -/
def RowsChk (code : List Directive) (F : Fr) (N : Nat) (rT rB : Reg64) (rs : List (Reg64 × Sym)) (h : Nat) (R : Rows) : Prop :=
  (IsLab code (h + R.hw + R.al + 3) ∧ IsLab code (h + R.hw + R.al + 7) ∧ IsLab code (R.e h) ∧ R.e h < code.length ∧ 0 < R.hw ∧ R.o + 24 ≤ N ∧ 0 < R.sz ∧ R.sz < 2 ^ 64 ∧ rT ∈ cs ∧ rB ∈ cs ∧ rT ∉ [Reg64.r12, .r13, .r15]) ∧
  Q code F N rs h R.hw (.cond (tz (R.o + 16)) (lab code (R.e h))) (rT :: kRegs F) [(rB, .load 1 (R.o + 8) 8), (.r15, .load 1 (R.o + 16) 8)] ∧
  Q code F N [] (h + R.hw) 3 (.jump (lab code (h + R.hw + R.al + 7))) (rT :: rB :: .r15 :: kRegs F) [(.r12, .bin .add .W64 (.reg rB) (.lit R.cu)), (.r13, .label "free")] ∧
  Q code F N [] (h + R.hw + R.al + 3) 4 (.cond (.cmp .eq .W64 dec (.lit 0)) (lab code (R.e h))) (rT :: rB :: .r13 :: kRegs F) [(.r15, dec), (.r12, R.adv)] ∧
  FsChk code F R.sz R.cu (h + R.hw + R.al + 3) (h + R.hw + R.al + 7) R.fs

instance (code : List Directive) (F : Fr) (N : Nat) (rT rB : Reg64) (rs : List (Reg64 × Sym)) (h : Nat) (R : Rows) : Decidable (RowsChk code F N rT rB rs h R) := by delta RowsChk; exact @instDecidableAnd _ _ inferInstance inferInstance

/-- The epilogue: the pushed registers back, the others kept. -/
abbrev Popped (F : Fr) (S' : SState) : Prop := (∀ x ∈ F.saved, S'.reg x.1 = some (.load 0 x.2 8)) ∧ ∀ r ∈ kRegs F, S'.reg r = some (.reg r)

/-- **The last field**: its test, `w` directives from `a`; the tail call of `free` with `v` in RDI, and the return, `n` directives each. -/
def EndChk (code : List Directive) (F : Fr) (N : Nat) (rs' rs : List (Reg64 × Sym)) (f : Fld) (a w n : Nat) (v : Sym) : Prop :=
  (IsLab code (a + w + n) ∧ a + w + n + n ≤ code.length ∧ 0 < w ∧ 0 < n ∧ f.o + 16 ≤ N) ∧
  Q code F N rs' a w (.cond f.c (lab code (a + w + n))) cs [] ∧
  Runs (sl code (a + w) n) (kS F N rs) (fun S' x ↦ x = .jump "free" ∧ S'.mem = [] ∧ S'.reg .rsp = some (.ptr 0 ((F.P + 8 + 0 : Nat) : Int)) ∧ Popped F S' ∧ S'.reg .rdi = some v) ∧
  Runs (sl code (a + w + n) n) (kS F N rs) fun S' x ↦ x = .ret (.load 0 (F.P + 8) 8) ∧ S'.mem = [] ∧ S'.reg .rsp = some (.ptr 0 ((F.P + 8 + 8 : Nat) : Int)) ∧ Popped F S'

instance (code : List Directive) (F : Fr) (N : Nat) (rs' rs : List (Reg64 × Sym)) (f : Fld) (a w n : Nat) (v : Sym) : Decidable (EndChk code F N rs' rs f a w n v) := by delta EndChk; exact inferInstance

/-- **A `Vec` field of an enum's variant**: the tag at `t`, whose variants `0` and `1` have the field; the two tests of the tag from `q`, then the field. -/
def TagChk (code : List Directive) (F : Fr) (N : Nat) (rs : List (Reg64 × Sym)) (t : Nat) (f : Fld) (q : Nat) : Prop :=
  (IsLab code (q + 6) ∧ t + 8 ≤ N) ∧ Q code F N rs q 4 (.cond (tz t) (lab code (q + 6))) cs [(.rax, .load 1 t 8)] ∧
  Q code F N rs (q + 4) 2 (.cond (.not (.cmp .eq .W32 (.reg .rax) (.lit 1))) (lab code (q + 11))) cs [] ∧ FldChk code F N rs rs f (q + 6) 3 (.load 1 (f.o + 8) 8) (q + 11) false

instance (code : List Directive) (F : Fr) (N : Nat) (rs : List (Reg64 × Sym)) (t : Nat) (f : Fld) (q : Nat) : Decidable (TagChk code F N rs t f q) := by delta TagChk; exact inferInstance

/-- What its drop frees. -/
def tagFree (t : Nat) (f : Fld) (d : DataMem) (a : BitVec 64) : List (BitVec 64) :=
  if fieldOf d (a + BitVec.ofNat 64 t) 0 = 0 ∨ fieldOf d (a + BitVec.ofNat 64 t) 0 % 2 ^ 32 = 1 then f.free d a else []

/-! ## The run -/

/-- A block's environment. -/
abbrev E [Kraken.Labels] (F : Fr) (m0 m : MachineData) (a : BitVec 64) (z : Nat) (ret : BitVec 64) : Env :=
  Env.ofMachine m [frm F m0, (a, z), (gotAddr "free", 8)] (fun _ ↦ 0) ret

/-- **An area that the run reads**, in the memory `dm`, with the entry's words. -/
structure Area [Kraken.Labels] (F : Fr) (m0 : MachineData) (dm : DataMem) (a : BitVec 64) (z : Nat) : Prop where
  map : Mapped dm a z
  nw : NoWrap a z
  frm : Apart (stackBelow m0 (F.P + 8)) (F.P + 16) a z
  got : Apart a z (gotAddr "free") 8
  same : ∀ o, o + 8 ≤ z → wordOf dm (a + BitVec.ofNat 64 o) 8 = wordOf m0.dmem (a + BitVec.ofNat 64 o) 8

/-- **A drop**: the code placed, `free`'s contract with `Sf ≤ S` bytes of stack, the precondition at the entry `m0`, the pushes done at `mp`, the blocks `bl` at the addresses `A`. -/
structure Cx [Host] (code : List Directive) (F : Fr) (N k : Nat) (rt : Runtime) (S Sf : Nat) (σ : RtState) (A : List (BitVec 64)) (bl : List Blk) (m0 mp : MachineData) : Prop where
  hp : Placed code k
  hfree : FreeSpec rt Sf
  hSf : Sf ≤ S
  hN : 0 < N
  V : Pre F rt S σ [(reg m0 .rdi, N)] bl m0
  P : Pushed F rt S σ m0 mp
  hA : bl.map (·.1) = A
  hpos : ∀ b ∈ bl, 0 < b.2
  hal : F.P % 16 = 8

/-- **The run's invariant**: the first `n` blocks given back; the registers that are not pushed are kept. -/
structure Inv [Host] (F : Fr) (rt : Runtime) (S : Nat) (σ : RtState) (bl : List Blk) (m0 mp : MachineData) (n : Nat) (st : MachineState) : Prop where
  tail : Tail F rt S σ bl m0 mp (bl.take n) st
  kept : ∀ r ∈ kRegs F, st.data.regs.get64 r = m0.regs.get64 r

/-- The registers `rs` hold their values, in each memory. -/
def Regs [Kraken.Labels] (F : Fr) (m0 : MachineData) (a : BitVec 64) (z : Nat) (rs : List (Reg64 × Sym)) (m : MachineData) : Prop :=
  ∀ x ∈ rs, ∀ m' ret, m.regs.get64 x.1 = x.2.eval (E F m0 m' a z ret)

end

public section

theorem fsFree_cons (f : Fld) (fs : List Fld) (d : DataMem) (a : BitVec 64) : fsFree (f :: fs) d a = f.free d a ++ fsFree fs d a := rfl

theorem Rows.freeTo_succ (R : Rows) (d : DataMem) (a : BitVec 64) (i : Nat) :
    R.freeTo d a (i + 1) = R.freeTo d a i ++ fsFree R.fs d (ptrOf d (a + BitVec.ofNat 64 R.o) 1 + BitVec.ofNat 64 (R.sz * i)) := upToL_succ _ i

theorem kRegs_cs {F : Fr} {r : Reg64} (h : r ∈ kRegs F) : r ∈ cs := (List.mem_filter.mp h).1

theorem cs_saved {r : Reg64} (h : r ∈ cs) : calleeSaved r = true := by
  simp only [cs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- A field's buffer, when the test does not skip it. -/
theorem Fld.free_eq (f : Fld) (d : DataMem) (a : BitVec 64) : ∃ b : Bool, f.free d a = (if b then [] else [ptrOf d (a + BitVec.ofNat 64 f.o) 1]) ∧
    ∀ [Kraken.Labels] (env : Env), env.load 1 f.o 8 = BitVec.ofNat 64 (fieldOf d (a + BitVec.ofNat 64 f.o) 0) → f.c.eval env = b := by
  obtain ⟨o, neg⟩ := f
  cases neg
  · refine ⟨decide (fieldOf d (a + BitVec.ofNat 64 o) 0 = 0), ?_, fun env h ↦ cz_eval h (wordOf_lt8 _ _)⟩
    simp only [Fld.free, vecFree, decide_eq_true_eq, Bool.false_eq_true, ite_false]
  · refine ⟨decide (fieldOf d (a + BitVec.ofNat 64 o) 0 = 0 ∨ 2 ^ 63 ≤ fieldOf d (a + BitVec.ofNat 64 o) 0), ?_, fun env h ↦ sle_eval h (wordOf_lt8 _ _)⟩
    simp only [Fld.free, optVecFree, decide_eq_true_eq, ite_true]

variable [Host] {code : List Directive} {F : Fr} {N k : Nat} {rt : Runtime} {S Sf : Nat} {σ : RtState}
  {A : List (BitVec 64)} {bl : List Blk} {m0 mp : MachineData} {n : Nat} {st : MachineState} {R : MachineState → Prop}
  {x : BitVec 64} {z : Nat} {rs rs' : List (Reg64 × Sym)}

omit [Host] in
theorem Regs.of_same [Kraken.Labels] {m m' : MachineData} (h : Regs F m0 x z rs m) (hcs : ∀ y ∈ rs, y.1 ∈ cs) (hs : ∀ r ∈ cs, m'.regs.get64 r = m.regs.get64 r) : Regs F m0 x z rs m' :=
  fun y hy m'' ret ↦ (hs _ (hcs y hy)).trans (h y hy m'' ret)

section
variable (C : Cx code F N k rt S Sf σ A bl m0 mp) (I : Inv F rt S σ bl m0 mp n st)
include C I

/-- The value. -/
theorem Cx.obj : Area F m0 st.data.dmem (reg m0 .rdi) N := by
  have hk := I.tail.kept C.P
  have hm : (reg m0 .rdi, N) ∈ [(reg m0 .rdi, N)] := List.mem_singleton_self _
  have hW : Within (reg m0 .rdi) N (reg m0 .rdi) N := ⟨Nat.le_refl _, Nat.le_refl _⟩
  have ho := C.V.area_obj hk hm hW C.hN
  exact ⟨ho.1.1, ho.1.2, ho.2, C.V.apart_og hm hW C.hN, fun o h ↦ I.tail.wordOf_obj C.V C.P hm (within_add (C.V.obj _ hm).2.1 h (by decide))⟩

/-- An area in a block that is not given back. -/
theorem Cx.blk {b : Blk} (hb : b ∈ bl) (hbd : b ∉ bl.take n) (hW : Within x z b.1 b.2) (hz : 0 < z) : Area F m0 st.data.dmem x z := by
  have hk := I.tail.kept C.P
  have ho := C.V.area_blk hk hb hbd hW hz
  refine ⟨ho.1.1, ho.1.2, ho.2, C.V.apart_bg hb hW hz, fun o h ↦ I.tail.wordOf_blk C.V C.P hb hbd ((within_add ho.1.2 h (by decide)).trans hW)⟩

variable (hA : Area F m0 st.data.dmem x z)
include hA

omit hA in
theorem Cx.wf (hA : Area F m0 st.data.dmem x z) (ret : BitVec 64) : (E F m0 st.data x z ret).WF := by
  have hk := I.tail.kept C.P
  have hg := C.V.area_got hk
  refine wf_of_list (fun y hy ↦ ?_) (.cons (fun e he ↦ ?_) (.cons (fun e he ↦ ?_) (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)))
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact ⟨C.V.frm_mapped hk, C.V.frm_noWrap⟩
    · exact ⟨hA.map, hA.nw⟩
    · exact hg.1
  · rcases List.mem_cons.mp he with rfl | he
    · exact hA.frm
    · rw [List.mem_singleton.mp he]
      exact hg.2
  · rw [List.mem_singleton.mp he]
    exact hA.got

omit hA in
theorem Cx.mt (hrs : Regs F m0 x z rs st.data) (ret : BitVec 64) : Match (E F m0 st.data x z ret) (kS F z rs) st.data := by
  have hm := match_ofMachine (m := st.data) (regions := [frm F m0, (x, z), (gotAddr "free", 8)]) (vars := fun _ ↦ 0) (ret := ret) (sregions := [F.P + 16, z, 8])
    (known := (.rsp, .ptr 0 8) :: rs) (labels := []) (bounds := []) (aliases := [(.label "free@GOTPCREL", 2, 0)]) ⟨rfl, rfl, rfl, trivial⟩
    ⟨I.tail.rsp.trans frm8.symm, allOf_of_forall fun y hy ↦ hrs y hy _ _⟩ trivial trivial ⟨(BitVec.add_zero _).symm, trivial⟩
  apply hm.withKnownBytes (r := 2) (off := 0) (n := 8) (v := .label "free")
  intro i hi
  rw [Nat.zero_add]
  exact (I.tail.get_got C.V C.P hi).trans (bytes_of_wordAt (C.V.pre.2.2.2.2.1.1 "free" (by decide)).1 i hi)

omit C I in
/-- A word of the area. -/
theorem Area.load {o : Nat} (ho : o + 8 ≤ z) (ret : BitVec 64) : (E F m0 st.data x z ret).load 1 o 8 = BitVec.ofNat 64 (wordOf m0.dmem (x + BitVec.ofNat 64 o) 8) :=
  LibcWitness.load_of_wordAt ⟨fun i hi ↦ by rw [add_add_ofNat]; exact hA.map _ (by omega), hA.same o ho⟩

omit C I in
/-- Word `i` of a field. -/
theorem Area.field {o i : Nat} (ho : o + 8 * i + 8 ≤ z) (ret : BitVec 64) :
    (E F m0 st.data x z ret).load 1 (o + 8 * i) 8 = BitVec.ofNat 64 (fieldOf m0.dmem (x + BitVec.ofNat 64 o) i) := by
  rw [hA.load ho ret, Obj.fieldOf_off]

/-- **A block to a test.** -/
theorem Cx.quiet {a w : Nat} {c : SBool} {l : Label} {keep : List Reg64} {out : List (Reg64 × Sym)} (hQ : Q code F z rs a w (.cond c l) keep out) (hrs : Regs F m0 x z rs st.data)
    (hkp : ∀ r ∈ kRegs F, r ∈ keep) (hlen : a + w ≤ code.length) (hw : 0 < w) (hpc : st.pc = Host.addrOf (k + a))
    (cont : ∀ st', Inv F rt S σ bl m0 mp n st' → st'.data.dmem = st.data.dmem → (∀ r ∈ keep, st'.data.regs.get64 r = st.data.regs.get64 r) →
      (∀ y ∈ out, st'.data.regs.get64 y.1 = y.2.eval (E F m0 st.data x z 0)) → st'.pc = (if c.eval (E F m0 st.data x z 0) then Kraken.label! l else Host.addrOf (k + (a + w))) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨S', y, hx, rfl, hmem, hsame, hout⟩ := hQ
  have hm := C.mt I hrs 0
  refine I.tail.test (sl_in C.hp hlen hw) hx (C.wf I hA 0) hm rfl hmem (hsame .rsp (List.mem_cons_self)) hpc fun st1 B1 hm1 hd1 hpc1 ↦ ?_
  have kp : ∀ r ∈ keep, st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦ kept_of_same hm hm1 hsame (List.mem_cons_of_mem _ hr)
  refine cont st1 ⟨B1, fun r hr ↦ (kp r (hkp r hr)).trans (I.kept r hr)⟩ hd1 kp (fun y hy ↦ hm1.regs _ _ (hout y hy)) ?_
  rw [hpc1, sl_len hlen, Nat.add_assoc]

/-- **A block to a jump.** -/
theorem Cx.jmp {a w : Nat} {l : Label} {keep : List Reg64} {out : List (Reg64 × Sym)} (hQ : Q code F z rs a w (.jump l) keep out) (hrs : Regs F m0 x z rs st.data)
    (hkp : ∀ r ∈ kRegs F, r ∈ keep) (hlen : a + w ≤ code.length) (hw : 0 < w) (hpc : st.pc = Host.addrOf (k + a))
    (cont : ∀ st', Inv F rt S σ bl m0 mp n st' → st'.data.dmem = st.data.dmem → (∀ r ∈ keep, st'.data.regs.get64 r = st.data.regs.get64 r) →
      (∀ y ∈ out, st'.data.regs.get64 y.1 = y.2.eval (E F m0 st.data x z 0)) → st'.pc = Kraken.label! l → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨S', y, hx, rfl, hmem, hsame, hout⟩ := hQ
  have hm := C.mt I hrs 0
  refine I.tail.jump (sl_in C.hp hlen hw) hx (C.wf I hA 0) hm rfl hmem (hsame .rsp (List.mem_cons_self)) hpc fun st1 B1 hm1 hd1 hpc1 ↦ ?_
  have kp : ∀ r ∈ keep, st1.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦ kept_of_same hm hm1 hsame (List.mem_cons_of_mem _ hr)
  exact cont st1 ⟨B1, fun r hr ↦ (kp r (hkp r hr)).trans (I.kept r hr)⟩ hd1 kp (fun y hy ↦ hm1.regs _ _ (hout y hy)) hpc1

end

variable (C : Cx code F N k rt S Sf σ A bl m0 mp)
include C

/-- **A call of `free`** on the next block, at the address `y`. -/
theorem Cx.call {pre : List (BitVec 64)} (I : Inv F rt S σ bl m0 mp pre.length st) (hA : Area F m0 st.data.dmem x z) {a w : Nat} {v : Sym} {y : BitVec 64} (hT : CallF code F z rs a w v)
    (hrs : Regs F m0 x z rs st.data) (hlen : a + w ≤ code.length) (hw : 0 < w) (hpre : pre ++ [y] <+: A) (hv : ∀ ret, v.eval (E F m0 st.data x z ret) = y) (hpc : st.pc = Host.addrOf (k + a))
    (cont : ∀ st', Inv F rt S σ bl m0 mp (pre ++ [y]).length st' → (∀ r ∈ cs, st'.data.regs.get64 r = st.data.regs.get64 r) → st'.pc = Host.addrOf (k + (a + w)) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨b, rr, hbe, hb1, hbt⟩ := take_next C.hA hpre
  obtain ⟨S', y', hx, rfl, hmem, hrsp, hkeep, hrdi⟩ := hT
  refine I.tail.call C.V C.P C.hSf C.hfree (sl_in C.hp hlen hw) hx (C.wf I hA _) rfl (C.mt I hrs _) rfl rfl hmem hrsp hkeep hrdi ((hv _).trans hb1.symm) hpc (r := rr)
    ⟨[], by rw [List.append_nil, hbe]⟩ (hal := C.hal) fun st3 B3 hpc3 hsv3 _ ↦ cont st3 ⟨by rw [hbt]; exact B3, fun r hr ↦ (hsv3 r (kRegs_saved hr)).trans (I.kept r hr)⟩ (fun r hr ↦ hsv3 r (cs_saved hr)) ?_
  rw [hpc3, sl_len hlen, Nat.add_assoc]

/-- **A field** of the value at `x`. -/
theorem Cx.fld {pre : List (BitVec 64)} (I : Inv F rt S σ bl m0 mp pre.length st) {f : Fld} {a w l : Nat} {v : Sym} {j : Bool} (hT : FldChk code F z rs' rs f a w v l j)
    (hA : Area F m0 st.data.dmem x z) (hA' : ∀ st', Inv F rt S σ bl m0 mp (pre ++ f.free m0.dmem x).length st' → Area F m0 st'.data.dmem x z)
    (hrs' : Regs F m0 x z rs' st.data) (hrs : Regs F m0 x z rs st.data) (hcs : ∀ y ∈ rs, y.1 ∈ cs)
    (hv : ∀ m, m.dmem = st.data.dmem → (∀ r ∈ cs, m.regs.get64 r = st.data.regs.get64 r) → ∀ ret, v.eval (E F m0 m x z ret) = ptrOf m0.dmem (x + BitVec.ofNat 64 f.o) 1)
    (hpre : pre ++ f.free m0.dmem x <+: A) (hpc : st.pc = Host.addrOf (k + a))
    (cont : ∀ st', Inv F rt S σ bl m0 mp (pre ++ f.free m0.dmem x).length st' → (∀ r ∈ cs, st'.data.regs.get64 r = st.data.regs.get64 r) → st'.pc = Host.addrOf (k + l) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨hl, hlen, hw, hz, hQ, hC, hj, hj'⟩ := hT
  obtain ⟨b, hb, hc⟩ := f.free_eq m0.dmem x
  have hlab : Kraken.label! (lab code l) = Host.addrOf (k + l) := C.hp.label hl
  refine C.quiet I hA hQ hrs' (fun r hr ↦ kRegs_cs hr) (by omega) hw hpc fun st1 I1 hd1 kp1 _ hpc1 ↦ ?_
  rw [hc _ (hA.field (o := f.o) (i := 0) (by omega) 0)] at hpc1
  cases b
  · simp only [Bool.false_eq_true, ite_false] at hb hpc1
    rw [hb] at hpre cont hA'
    have hA1 : Area F m0 st1.data.dmem x z := by rw [hd1]; exact hA
    refine C.call I1 hA1 hC (hrs.of_same hcs kp1) (by omega) (by decide) hpre (hv _ hd1 kp1) hpc1 fun st2 I2 kp2 hpc2 ↦ ?_
    have kp : ∀ r ∈ cs, st2.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦ (kp2 r hr).trans (kp1 r hr)
    cases j
    · exact cont st2 I2 kp (by rw [hpc2, hj' rfl])
    · exact C.jmp I2 (hA' st2 I2) (hj rfl) (hrs.of_same hcs kp) (fun r hr ↦ kRegs_cs hr) (by omega) (by decide) hpc2 fun st3 I3 _ kp3 _ hpc3 ↦
        cont st3 I3 (fun r hr ↦ (kp3 r hr).trans (kp r hr)) (hpc3.trans hlab)
  · simp only [ite_true] at hb hpc1
    rw [hb, List.append_nil] at cont
    exact cont st1 I1 kp1 (hpc1.trans hlab)

/-- **The fields of an element** at `x`, which stays readable. -/
theorem Cx.flds {cu t : Nat} : ∀ (fs : List Fld) (p : Nat) (pre : List (BitVec 64)) (st : MachineState), FsChk code F z cu t p fs → Inv F rt S σ bl m0 mp pre.length st →
    (∀ m st', m ≤ (pre ++ fsFree fs m0.dmem x).length → Inv F rt S σ bl m0 mp m st' → Area F m0 st'.data.dmem x z) → Regs F m0 x z (lR cu) st.data →
    pre ++ fsFree fs m0.dmem x <+: A → st.pc = Host.addrOf (k + p) →
    (∀ st', Inv F rt S σ bl m0 mp (pre ++ fsFree fs m0.dmem x).length st' → (∀ r ∈ cs, st'.data.regs.get64 r = st.data.regs.get64 r) → st'.pc = Host.addrOf (k + t) → Eventually (step1 Host.exe) R st') →
    Eventually (step1 Host.exe) R st := by
  have hcs : ∀ y ∈ lR cu, y.1 ∈ cs := by simp
  have hone : ∀ (f : Fld) (p l : Nat) (j : Bool) (pre : List (BitVec 64)) (st : MachineState), FldChk code F z (lR cu) (lR cu) f p 3 (.load 1 (f.o + 8) 8) l j →
      Inv F rt S σ bl m0 mp pre.length st → (∀ m st', m ≤ (pre ++ f.free m0.dmem x).length → Inv F rt S σ bl m0 mp m st' → Area F m0 st'.data.dmem x z) → Regs F m0 x z (lR cu) st.data →
      pre ++ f.free m0.dmem x <+: A → st.pc = Host.addrOf (k + p) →
      (∀ st', Inv F rt S σ bl m0 mp (pre ++ f.free m0.dmem x).length st' → (∀ r ∈ cs, st'.data.regs.get64 r = st.data.regs.get64 r) → st'.pc = Host.addrOf (k + l) → Eventually (step1 Host.exe) R st') →
      Eventually (step1 Host.exe) R st := by
    intro f p l j pre st hT I hA hrs hpre hpc cont
    have hA0 := hA _ st (by rw [List.length_append]; omega) I
    refine C.fld I hT hA0 (fun st' I' ↦ hA _ st' (Nat.le_refl _) I') hrs hrs hcs (fun m hm _ ret ↦ ?_) hpre hpc cont
    have hA1 : Area F m0 (⟨m, 0⟩ : MachineState).data.dmem x z := by rw [hm]; exact hA0
    exact hA1.field (o := f.o) (i := 1) hT.2.2.2.1 ret
  intro fs
  induction fs with
  | nil => intro p pre st h; exact h.elim
  | cons f fs ih =>
    intro p pre st h I hA hrs hpre hpc cont
    cases fs with
    | nil =>
      rw [fsFree_cons, show fsFree [] m0.dmem x = [] from rfl, List.append_nil] at hA hpre cont
      exact hone f p t true pre st h I hA hrs hpre hpc cont
    | cons g fs =>
      obtain ⟨h1, h2⟩ := h
      rw [fsFree_cons, ← List.append_assoc] at hA hpre cont
      refine hone f p _ false pre st h1 I (fun m st' hm ↦ hA m st' (by rw [List.length_append]; omega)) hrs ((List.prefix_append _ _).trans hpre) hpc fun st1 I1 kp1 hpc1 ↦ ?_
      exact ih _ _ st1 h2 I1 hA (hrs.of_same hcs kp1) hpre hpc1 fun st2 I2 kp2 hpc2 ↦ cont st2 I2 (fun r hr ↦ (kp2 r hr).trans (kp1 r hr)) hpc2

omit C [Host] in
theorem sub_neg (c : BitVec 64) {z : Nat} (h : z < 2 ^ 64) : c - BitVec.ofNat 64 (2 ^ 64 - z) = c + BitVec.ofNat 64 z := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

omit C [Host] in
theorem adv_eval [Kraken.Labels] {env : Env} {R : Rows} (h : R.sz < 2 ^ 64) {c : BitVec 64} (he : env.regs .r12 = c) : R.adv.eval env = c + BitVec.ofNat 64 R.sz := by
  unfold Rows.adv
  split
  · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, he]
    exact sub_neg c h
  · simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, he]
    exact BitVec.add_comm _ _

omit C [Host] in
theorem dec_eval [Kraken.Labels] {env : Env} {m : Nat} (he : env.regs .r15 = BitVec.ofNat 64 (m + 1)) : dec.eval env = BitVec.ofNat 64 m := by
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, he]
  rw [BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

omit C [Host] in
theorem dec_zero [Kraken.Labels] {env : Env} {m : Nat} (he : env.regs .r15 = BitVec.ofNat 64 (m + 1)) (hm : m < 2 ^ 64) : (SBool.cmp .eq .W64 dec (.lit 0)).eval env = decide (m = 0) := by
  show CmpOp.apply .eq .W64 (dec.eval env) (BitVec.ofNat 64 0) = _
  rw [dec_eval he]
  simp only [CmpOp.apply, low_W64]
  by_cases h : m = 0
  · simp [h]
  · have : BitVec.ofNat 64 m ≠ 0#64 := fun e ↦ by
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hm] at this
      exact h this
    simp [h, this]

/-- **The turn of the loop**: on to the next element, or the end after the last. -/
theorem Cx.turn {rT rB : Reg64} {h : Nat} {W : Rows} (hT : RowsChk code F N rT rB rs h W) (I : Inv F rt S σ bl m0 mp n st) {m : Nat} (hm : m < 2 ^ 64) {c : BitVec 64}
    (h15 : st.data.regs.get64 .r15 = BitVec.ofNat 64 (m + 1)) (h12 : st.data.regs.get64 .r12 = c) (hpc : st.pc = Host.addrOf (k + (h + W.hw + W.al + 3)))
    (cont : ∀ st', Inv F rt S σ bl m0 mp n st' → (∀ r ∈ [rT, rB, .r13], st'.data.regs.get64 r = st.data.regs.get64 r) → st'.data.regs.get64 .r15 = BitVec.ofNat 64 m →
      st'.data.regs.get64 .r12 = c + BitVec.ofNat 64 W.sz → st'.pc = Host.addrOf (k + if m = 0 then W.e h else h + W.hw + W.al + 7) → Eventually (step1 Host.exe) R st') : Eventually (step1 Host.exe) R st := by
  obtain ⟨⟨-, -, le, hlen, -, -, -, hz64, -⟩, -, -, hQt, -⟩ := hT
  refine C.quiet I (C.obj I) hQt (fun _ h ↦ absurd h List.not_mem_nil) (fun r hr ↦ by simp only [List.mem_cons, hr, or_true]) (by unfold Rows.e at hlen; omega) (by decide) hpc fun st3 I3 _ kp3 out3 hpc3 ↦ ?_
  refine cont st3 I3 (fun r hr ↦ kp3 r ?_) ((out3 (.r15, _) List.mem_cons_self).trans (dec_eval h15)) ((out3 (.r12, _) (List.mem_cons_of_mem _ List.mem_cons_self)).trans (adv_eval hz64 h12)) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with rfl | rfl | rfl <;> simp
  · rw [dec_zero h15 hm] at hpc3
    rw [hpc3]
    by_cases h : m = 0
    · simp only [h, decide_true, ite_true]; exact C.hp.label le
    · simp only [h, decide_false, Bool.false_eq_true, ite_false]

/-- **The loop over the elements** of the `Vec` at `R.o` of the value, whose own buffer is freed next. -/
theorem Cx.rows {rT rB : Reg64} {h : Nat} {W : Rows} (hT : RowsChk code F N rT rB rs h W) {pre : List (BitVec 64)} (I : Inv F rt S σ bl m0 mp pre.length st)
    (hr : st.data.regs.get64 rT = reg m0 .rdi) (hrs : Regs F m0 (reg m0 .rdi) N rs st.data) (hok : VecOk m0.dmem (reg m0 .rdi + BitVec.ofNat 64 W.o))
    (hreads : fieldOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 W.o) 2 ≠ 0 →
      ∃ b ∈ bl, Within (ptrOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 W.o) 1) (W.sz * fieldOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 W.o) 2) b.1 b.2)
    (hpre : pre ++ W.free m0.dmem (reg m0 .rdi) ++ vecFree m0.dmem (reg m0 .rdi + BitVec.ofNat 64 W.o) <+: A) (hpc : st.pc = Host.addrOf (k + h))
    (cont : ∀ st', Inv F rt S σ bl m0 mp (pre ++ W.free m0.dmem (reg m0 .rdi)).length st' → st'.data.regs.get64 rT = reg m0 .rdi →
      st'.data.regs.get64 rB = ptrOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 W.o) 1 → st'.pc = Host.addrOf (k + W.e h) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  have hT' := hT
  obtain ⟨⟨lt, lp, le, hlen, hhw, hoN, hz, hz64, hTcs, hBcs, hTne⟩, hQh, hQs, hQt, hF⟩ := hT
  have hnc := wordOf_lt8 m0.dmem (reg m0 .rdi + BitVec.ofNat 64 W.o + BitVec.ofNat 64 (8 * 2))
  change fieldOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 W.o) 2 < 2 ^ 64 at hnc
  unfold Rows.free at hpre cont
  generalize hnn : fieldOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 W.o) 2 = nc at *
  generalize hpp : ptrOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 W.o) 1 = p at *
  have hkT : ∀ r ∈ kRegs F, r ∈ rT :: kRegs F := fun r hr ↦ List.mem_cons_of_mem _ hr
  have hkT3 : ∀ {a b : Reg64}, ∀ r ∈ kRegs F, r ∈ rT :: a :: b :: kRegs F := fun r hr ↦ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr))
  have hW8 := C.obj I
  have e1 : ∀ st' : MachineState, Area F m0 st'.data.dmem (reg m0 .rdi) N → (E F m0 st'.data (reg m0 .rdi) N 0).load 1 (W.o + 8) 8 = p := fun st' h' ↦ by
    rw [← hpp]; exact h'.field (o := W.o) (i := 1) (by omega) 0
  have e2 : (E F m0 st.data (reg m0 .rdi) N 0).load 1 (W.o + 16) 8 = BitVec.ofNat 64 nc := by
    rw [← hnn]; exact hW8.field (o := W.o) (i := 2) (by omega) 0
  refine C.quiet I hW8 hQh hrs hkT (by unfold Rows.e at hlen; omega) hhw hpc fun st1 I1 _ kp1 out1 hpc1 ↦ ?_
  rw [tz_eval e2 hnc] at hpc1
  have r1 := (kp1 rT List.mem_cons_self).trans hr
  have b1 : st1.data.regs.get64 rB = p := (out1 (rB, _) List.mem_cons_self).trans (e1 st hW8)
  have c1 : st1.data.regs.get64 .r15 = BitVec.ofNat 64 nc := (out1 (.r15, _) (List.mem_cons_of_mem _ List.mem_cons_self)).trans e2
  by_cases h0 : nc = 0
  · subst h0
    simp only [decide_true, ite_true] at hpc1
    have : W.freeTo m0.dmem (reg m0 .rdi) 0 = [] := rfl
    rw [this, List.append_nil] at cont
    exact cont st1 I1 r1 b1 (hpc1.trans (C.hp.label le))
  simp only [h0, decide_false, Bool.false_eq_true, ite_false] at hpc1
  -- The buffer's block: the next one after the elements'.
  have hcap : fieldOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 W.o) 0 ≠ 0 := by
    unfold VecOk at hok; omega
  rw [RowSet.vecFree_ne hcap, hpp] at hpre
  obtain ⟨bo, r, he, hb1, -⟩ := take_next C.hA hpre
  have hbo : bo ∈ bl := by rw [← he]; exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨b, hb, hW⟩ := hreads h0
  have hn1 : 0 < W.sz * nc := Nat.mul_pos hz (Nat.pos_of_ne_zero h0)
  have hbb : b = bo := by
    by_contra hne
    have hap := apart_of_pairwise C.V.pre.2.2.1.2.1 (C.V.live b hb) (C.V.live bo hbo) hne
    have := C.hpos bo hbo
    unfold Within at hW
    unfold Apart at hap
    rw [hb1] at hap
    omega
  subst hbb
  have hnb : ∀ i ≤ nc, ∀ m ≤ (pre ++ W.freeTo m0.dmem (reg m0 .rdi) i).length, b ∉ bl.take m := fun i hi m hm ↦
    not_mem_take C.V.nodup (by
      have := (show W.freeTo m0.dmem (reg m0 .rdi) i <+: W.freeTo m0.dmem (reg m0 .rdi) nc from upToL_prefix _ hi).length_le
      simp only [List.length_append] at hm ⊢
      omega) he
  have hel : ∀ i < nc, Within (p + BitVec.ofNat 64 (W.sz * i)) W.sz b.1 b.2 := fun i hi ↦ by
    have hnw := (C.V.blk hbo).2.2
    have hm : W.sz * i + W.sz ≤ W.sz * nc := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
    exact (within_add (hW.noWrap hnw) hm hz).trans hW
  -- The loop, from element `i`'s first field.
  have loop : ∀ j i st, nc - i = j → i < nc → Inv F rt S σ bl m0 mp (pre ++ W.freeTo m0.dmem (reg m0 .rdi) i).length st → st.data.regs.get64 rT = reg m0 .rdi → st.data.regs.get64 rB = p →
      st.data.regs.get64 .r15 = BitVec.ofNat 64 (nc - i) → st.data.regs.get64 .r12 = p + BitVec.ofNat 64 (W.sz * i) + BitVec.ofNat 64 W.cu → st.data.regs.get64 .r13 = (Kraken.label! "free").toBitVec →
      st.pc = Host.addrOf (k + (h + W.hw + W.al + 7)) → Eventually (step1 Host.exe) R st := by
    intro j
    induction j with
    | zero => intro i st hn hi; omega
    | succ j ih =>
    intro i st hn hi I hT hB h15 h12 h13 hpc
    have hsucc : pre ++ W.freeTo m0.dmem (reg m0 .rdi) (i + 1) = pre ++ W.freeTo m0.dmem (reg m0 .rdi) i ++ fsFree W.fs m0.dmem (p + BitVec.ofNat 64 (W.sz * i)) := by
      rw [Rows.freeTo_succ, ← List.append_assoc, hpp]
    have hpfx : pre ++ W.freeTo m0.dmem (reg m0 .rdi) (i + 1) <+: A := by
      have h1 : W.freeTo m0.dmem (reg m0 .rdi) (i + 1) <+: W.freeTo m0.dmem (reg m0 .rdi) nc := upToL_prefix _ hi
      exact ((List.prefix_append_right_inj pre).mpr h1).trans ((List.prefix_append _ _).trans hpre)
    refine C.flds (x := p + BitVec.ofNat 64 (W.sz * i)) W.fs _ _ st hF I (fun m st' hm I' ↦ C.blk I' hbo (hnb (i + 1) hi m (by rw [hsucc]; exact hm)) (hel i hi) hz) ?_ (by rw [← hsucc]; exact hpfx) hpc
      fun st2 I2 kp2 hpc2 ↦ ?_
    · intro y hy m' ret
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact h12
      · exact h13
    rw [← hsucc] at I2
    have t2 := (kp2 rT hTcs).trans hT
    refine C.turn hT' I2 (m := nc - (i + 1)) (by omega) (((kp2 .r15 (by simp)).trans h15).trans (by rw [show nc - i = nc - (i + 1) + 1 by omega])) ((kp2 .r12 (by simp)).trans h12) hpc2
      fun st3 I3 kp3 c3 a3 hpc3 ↦ ?_
    have t3 := (kp3 rT List.mem_cons_self).trans t2
    have b3 := ((kp3 rB (by simp)).trans (kp2 rB hBcs)).trans hB
    by_cases hend : i + 1 = nc
    · rw [ite_eq_left (by omega)] at hpc3
      rw [hend] at I3
      exact cont st3 I3 t3 b3 hpc3
    · rw [ite_eq_right (by omega)] at hpc3
      refine ih (i + 1) st3 (by omega) (by omega) I3 t3 b3 c3 (a3.trans ?_) (((kp3 .r13 (by simp)).trans (kp2 .r13 (by simp))).trans h13) hpc3
      rw [show W.sz * (i + 1) = W.sz * i + W.sz from Nat.mul_succ _ _, BitVec.ofNat_add]
      generalize BitVec.ofNat 64 (W.sz * i) = y
      generalize BitVec.ofNat 64 W.sz = w
      generalize BitVec.ofNat 64 W.cu = u
      bv_omega
  refine C.jmp I1 (C.obj I1) hQs (fun _ h ↦ absurd h List.not_mem_nil) hkT3 (by unfold Rows.e at hlen; omega) (by decide) hpc1 fun st2 I2 _ kp2 out2 hpc2 ↦ ?_
  have hz0 : W.freeTo m0.dmem (reg m0 .rdi) 0 = [] := rfl
  refine loop nc 0 st2 (by omega) (by omega) (by rw [hz0, List.append_nil]; exact I2) ((kp2 rT List.mem_cons_self).trans r1) ((kp2 rB (by simp)).trans b1) ((kp2 .r15 (by simp)).trans c1)
    ((out2 (.r12, _) List.mem_cons_self).trans ?_) (out2 (.r13, _) (List.mem_cons_of_mem _ List.mem_cons_self)) (hpc2.trans (C.hp.label lp))
  simp only [Sym.eval, BinOp.apply, low_W64, ext_W64, Env.ofMachine_regs, b1, Nat.mul_zero]
  rw [BitVec.add_zero]

/-- **A field of an enum's variant.** -/
theorem Cx.tag {pre : List (BitVec 64)} (I : Inv F rt S σ bl m0 mp pre.length st) {t q : Nat} {f : Fld} (hT : TagChk code F N rs t f q) (hrs : Regs F m0 (reg m0 .rdi) N rs st.data) (hcs : ∀ y ∈ rs, y.1 ∈ cs)
    (hpre : pre ++ tagFree t f m0.dmem (reg m0 .rdi) <+: A) (hpc : st.pc = Host.addrOf (k + q))
    (cont : ∀ st', Inv F rt S σ bl m0 mp (pre ++ tagFree t f m0.dmem (reg m0 .rdi)).length st' → (∀ r ∈ cs, st'.data.regs.get64 r = st.data.regs.get64 r) → st'.pc = Host.addrOf (k + (q + 11)) → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st := by
  obtain ⟨⟨l6, hN⟩, h1, h2, h3⟩ := hT
  have h3' := h3
  obtain ⟨l11, hlen, -, hz, -⟩ := h3'
  have hw := wordOf_lt8 m0.dmem (reg m0 .rdi + BitVec.ofNat 64 t + BitVec.ofNat 64 (8 * 0))
  change fieldOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 t) 0 < 2 ^ 64 at hw
  have hA := C.obj I
  have e0 := hA.field (o := t) (i := 0) (by omega) 0
  unfold tagFree at hpre cont
  generalize fieldOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 t) 0 = w at *
  have fld : ∀ st1, Inv F rt S σ bl m0 mp pre.length st1 → (∀ r ∈ cs, st1.data.regs.get64 r = st.data.regs.get64 r) → (w = 0 ∨ w % 2 ^ 32 = 1) → st1.pc = Host.addrOf (k + (q + 6)) → Eventually (step1 Host.exe) R st1 := by
    intro st1 I1 kp1 hc hpc1
    rw [ite_eq_left hc] at hpre cont
    have hrs1 := hrs.of_same hcs kp1
    refine C.fld I1 h3 (C.obj I1) (fun st' I' ↦ C.obj I') hrs1 hrs1 hcs (fun m hm _ ret ↦ ?_) hpre hpc1 fun st2 I2 kp2 hpc2 ↦ cont st2 I2 (fun r hr ↦ (kp2 r hr).trans (kp1 r hr)) hpc2
    have hA1 : Area F m0 (⟨m, 0⟩ : MachineState).data.dmem (reg m0 .rdi) N := by rw [hm]; exact C.obj I1
    exact hA1.field (o := f.o) (i := 1) hz ret
  refine C.quiet I hA h1 hrs (fun r hr ↦ kRegs_cs hr) (by omega) (by decide) hpc fun st1 I1 _ kp1 out1 hpc1 ↦ ?_
  rw [tz_eval (o := t) e0 hw] at hpc1
  by_cases h0 : w = 0
  · simp only [h0, decide_true, ite_true] at hpc1
    exact fld st1 I1 kp1 (.inl h0) (hpc1.trans (C.hp.label l6))
  simp only [h0, decide_false, Bool.false_eq_true, ite_false] at hpc1
  have hax : st1.data.regs.get64 .rax = BitVec.ofNat 64 w := (out1 (.rax, _) List.mem_cons_self).trans e0
  refine C.quiet I1 (C.obj I1) h2 (hrs.of_same hcs kp1) (fun r hr ↦ kRegs_cs hr) (by omega) (by decide) hpc1 fun st2 I2 _ kp2 _ hpc2 ↦ ?_
  have kp : ∀ r ∈ cs, st2.data.regs.get64 r = st.data.regs.get64 r := fun r hr ↦ (kp2 r hr).trans (kp1 r hr)
  have hcond : (SBool.not (.cmp .eq .W32 (.reg .rax) (.lit 1))).eval (E F m0 st1.data (reg m0 .rdi) N 0) = !decide (w % 2 ^ 32 = 1) := by
    simp only [SBool.eval, Sym.eval, CmpOp.apply, Env.ofMachine_regs, hax]
    congr 1
    rw [Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq, ← BitVec.toNat_inj]
    simp [low, Width.bits]
  rw [hcond] at hpc2
  by_cases h1' : w % 2 ^ 32 = 1
  · simp only [h1', decide_true, Bool.not_true, Bool.false_eq_true, ite_false] at hpc2
    exact fld st2 I2 kp (.inr h1') hpc2
  · simp only [h1', decide_false, Bool.not_false, ite_true] at hpc2
    rw [ite_eq_right fun h ↦ h.elim h0 h1', List.append_nil] at cont
    exact cont st2 I2 kp (hpc2.trans (C.hp.label l11))

omit C in
/-- The registers that are not pushed, at the end. -/
theorem Inv.cover (I : Inv F rt S σ bl m0 mp n st) {Sx : SState} (hk : ∀ r ∈ kRegs F, Sx.reg r = some (.reg r)) : Cover F m0 st Sx := by
  have key : ∀ r ∈ cs, (∃ o, (r, o) ∈ F.saved) ∨ (st.data.regs.get64 r = m0.regs.get64 r ∧ Sx.reg r = some (.reg r)) := by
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

/-- **The last field**, freed by a tail call. -/
theorem Cx.fin {pre : List (BitVec 64)} (I : Inv F rt S σ bl m0 mp pre.length st) {f : Fld} {a w n : Nat} {v : Sym} (hT : EndChk code F N rs' rs f a w n v)
    (hrs' : Regs F m0 (reg m0 .rdi) N rs' st.data) (hrs : Regs F m0 (reg m0 .rdi) N rs st.data) (hcs : ∀ y ∈ rs, y.1 ∈ cs)
    (hv : ∀ m, m.dmem = st.data.dmem → (∀ r ∈ cs, m.regs.get64 r = st.data.regs.get64 r) → ∀ ret, v.eval (E F m0 m (reg m0 .rdi) N ret) = ptrOf m0.dmem (reg m0 .rdi + BitVec.ofNat 64 f.o) 1)
    (hpre : pre ++ f.free m0.dmem (reg m0 .rdi) = A) (hpc : st.pc = Host.addrOf (k + a)) : Eventually (step1 Host.exe) (Done F rt S σ bl m0) st := by
  obtain ⟨⟨hl, hlen, hw, hn, hz⟩, hQ, hC, hR⟩ := hT
  obtain ⟨b, hb, hc⟩ := f.free_eq m0.dmem (reg m0 .rdi)
  have hA := C.obj I
  refine C.quiet I hA hQ hrs' (fun r hr ↦ kRegs_cs hr) (by omega) hw hpc fun st1 I1 hd1 kp1 _ hpc1 ↦ ?_
  rw [hc _ (hA.field (o := f.o) (i := 0) (by omega) 0)] at hpc1
  have hA1 := C.obj I1
  have hrs1 := hrs.of_same hcs kp1
  cases b
  · simp only [Bool.false_eq_true, ite_false] at hb hpc1
    rw [hb] at hpre
    obtain ⟨SR, y, hx, rfl, hmem, hrsp, ⟨hsv, hk⟩, hrdi⟩ := hC
    obtain ⟨b, -, -, hb1, hbt⟩ := take_next C.hA (by rw [hpre])
    have hend : bl.take pre.length ++ [b] = bl := by
      rw [← hbt, hpre]
      exact take_all C.hA
    exact free_done C.V C.P C.hSf C.hfree hend I1.tail (rest := [(reg m0 .rdi, N), (gotAddr "free", 8)])
      (sl_in C.hp (by omega) hn) hx (C.wf I1 hA1 0) (C.mt I1 hrs1 0) hmem hrsp hsv (I1.cover hk) hrdi ((hv _ hd1 kp1 0).trans hb1.symm) hpc1
  · simp only [ite_true] at hb hpc1
    rw [hb, List.append_nil] at hpre
    subst hpre
    obtain ⟨SR, y, hx, rfl, hmem, hrsp, ⟨hsv, hk⟩⟩ := hR
    have B := I1.tail
    rw [take_all C.hA] at B
    exact ret_done C.V C.P B (rest := [(reg m0 .rdi, N), (gotAddr "free", 8)]) (sl_in C.hp (by omega) hn) hx (C.wf I1 hA1 0) (C.mt I1 hrs1 0) hmem hrsp hsv (I1.cover hk)
      (hpc1.trans (C.hp.label hl))

end

end ProverX64V3Clmul.DropGlue.Fields
