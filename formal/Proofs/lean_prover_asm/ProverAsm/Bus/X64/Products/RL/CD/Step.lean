module

public import ProverAsm.Bus.X64.Products.Step
public import ProverAsm.Bus.X64.Products.RL.CD.Cuts
public import ProverAsm.Bus.X64.Products.RL.Facts
public import ProverAsm.Bus.X64.Products.RL.Step
public import ProverAsm.Bus.X64.Products.E.Step
public import ProverAsm.Bus.X64.Products.RL.E.Step

/-!
# `gkr::prove_products_with`: `RL`'s parts c and d, from cut to cut

The cuts of parts c and d are `cutL`'s (`cut3` with `BIN.wLoop`'s words, `IN_TASK`'s byte shared
region 24 on ghost 41, and the `ProverState`, own region 0, ghost 3), most `RL.Plain`; the chunks'
slot cuts have their own region 1, born. A walk's leaves are checked by `RL.walkR`, its calls'
callees `cdCallee`, its panics `cdPanics`; `cd_to` is `RL.rl_walkR` for a walk with no call.
-/

namespace ProverAsm.Bus.X64.Products.RL.CD

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Bus
open ProverAsm.Statement ProverAsm.Statement.Bus.X64
open R BIN RL
open ProverX64V3Clmul.Bus.GkrProveProductsWith

set_option Elab.async false

@[expose] public section

section
variable [Host] {k : Nat} {rt : Runtime} {S : Nat} {σ0 : RtState} {T : Nat}
  {pool wp cell tlsIndex dtpoff : BitVec 64} {sc : Scratches} {a : ProductsArgs} {m0 : MachineData}

/-- The callees of parts c and d, by the cut their call returns to: `posix_memalign` (EAX, the
block at 672, its range), `__rust_alloc` and `__rust_realloc` (RAX), `coarsen` (the `Vec` at 1344,
its range); `free` has none. -/
def cdCallee (c : Cut2) : Callee :=
  match c.i with
  | 6352 | 7267 | 7325 => { res := [(.rax, 1230)], resM := [(8, 672, 1231)], clim := [(8, 672, 680)] }
  | 7500 => { res := [(.rax, 1320)] }
  | 7597 => { res := [(.rax, 1328)] }
  | 7629 => { resM := [(8, 1344, 1300), (8, 1352, 1301), (8, 1360, 1302)], clim := [(8, 1344, 1368)] }
  | 7640 => { resM := [(8, 1344, 1303), (8, 1352, 1304), (8, 1360, 1305)], clim := [(8, 1344, 1368)] }
  | 7652 => { resM := [(8, 1344, 1306), (8, 1352, 1307), (8, 1360, 1308)], clim := [(8, 1344, 1368)] }
  | _ => {}

/-- The panics' calls of parts c and d: `handle_error`'s (8896, 8906). -/
def cdPanics : List Nat := [8896, 8906]

omit [Host] in
theorem cdPanics_sites : ∀ n ∈ cdPanics, n ∈ panicSites := by decide

/-- The trees part c is done with at its cut `i` (by directive), their groups' blocks set from then
on: `t` at tree `t`'s `free` (`cf<t>`), after it (`fr<t>`) and after its allocation (`pm<t>`), `3`
at part d's entry. -/
def doneIdx (i : Nat) : Nat :=
  match i with
  | 7248 | 7249 | 7267 => 1
  | 7306 | 7307 | 7325 => 2
  | 7429 => 3
  | _ => 0

/-- The `free`s of the groups' old blocks (`cf<t>`). -/
def cfCut (i : Nat) : Bool := i == 6334 || i == 7248 || i == 7306

/-- After a `free` of a groups' old block (`fr<t>`). -/
def frCut (i : Nat) : Bool := i == 6335 || i == 7249 || i == 7307

/-- After a groups' block's allocation (`pm<t>`). -/
def pmCut (i : Nat) : Bool := i == 6352 || i == 7267 || i == 7325

omit [Host] in
theorem cfCut_lt {i : Nat} (h : cfCut i = true) : doneIdx i < 3 := by
  simp only [cfCut, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (rfl | rfl) | rfl <;> decide

/-- Where a tree's groups' block is at a cut of part c: its old block held (`old`), freed
(`freed`), a new one allocated, by `posix_memalign`'s outcome (`alloc`), or done, its block the
one part d holds (`done`). -/
inductive GK
  | old | freed | alloc | done
  deriving DecidableEq

/-- Tree `t`'s groups' state at part c's cut `i`. -/
def kd (i t : Nat) : GK :=
  if t < doneIdx i then .done else if t = doneIdx i ∧ frCut i = true then .freed
  else if t = doneIdx i ∧ pmCut i = true then .alloc else .old

omit [Host] in
theorem kd_done {i t : Nat} : kd i t = .done ↔ t < doneIdx i := by
  unfold kd
  split_ifs <;> simp_all

/-- Ghost `j` not `0`: the branch a leaf takes when `j` is not `0` (`test`, `je`). -/
def nzC (j : Nat) : SBool := .cmp .eq .W64 (.bin .and .W64 (.var j) (.var j)) (.lit 0)

theorem nzC_ne {env : Env} {j : Nat} (h : (nzC j).eval env = false) : env.vars j ≠ 0 := by
  intro h0
  revert h
  show (CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.vars j) (env.vars j)) (BitVec.ofNat 64 0)) = false → False
  rw [h0]
  decide

/-- The bound on a halved count past which its groups' bytes overflow (`.LBB384_1064`). -/
def szBnd : Nat := 6004799503160661

/-- A count's groups' bytes, `1536` a group: `(c << 9) + 2 (c << 9)`. -/
def szS (c : Sym) : Sym :=
  .bin .add .W64 (.bin .shl .W64 c (.lit 9)) (.bin .mul .W64 (.bin .shl .W64 c (.lit 9)) (.lit 2))

/-- The count past the bound (`szBnd`): the overflow's branch. -/
def bndS (c : Sym) : SBool := .and (.not (.cmp .ult .W64 c (.lit szBnd))) (.not (.cmp .eq .W64 c (.lit szBnd)))

/-- The descriptors' runs' ghosts (tree `t`'s pointer `1203 + 10 t` and length `1204 + 10 t`), set
at part c's entry's edge (`dsOk`) and kept from then on. -/
def dKeep (j : Nat) : Bool := j == 1203 || j == 1204 || j == 1213 || j == 1214 || j == 1223 || j == 1224

/-- The ghosts parts c's and d's calls and part d's edges keep: the groups' (`glKeep`) and the
descriptors' runs' (`dKeep`). -/
def cdKeep (j : Nat) : Bool := E.glKeep j || dKeep j

omit [Host] in
theorem cdKeep_gl {j : Nat} (h : E.glKeep j = true) : cdKeep j = true := by simp [cdKeep, h]

omit [Host] in
theorem cdKeep_d {j : Nat} (h : dKeep j = true) : cdKeep j = true := by simp [cdKeep, h]

/-- **Each tree's descriptor's runs are its state's** (`stG`'s pointer `4` and length `5`). -/
def DescRuns (g : Nat → BitVec 64) : Prop :=
  ∀ t < 3, g (1203 + 10 * t) = stG g t 4 ∧ g (1204 + 10 * t) = stG g t 5

omit [Host] in
theorem DescRuns.carry {g g' : Nat → BitVec 64} (h : DescRuns g) (hg : ∀ j, rlKeep j = true → g' j = g j)
    (hd : ∀ j, dKeep j = true → g' j = g j) : DescRuns g' := fun t ht => by
  have e : ∀ i, i < 10 → stG g' t i = stG g t i := fun i hi => hg _ (by
    simp only [rlKeep, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega)
  rw [e 4 (by omega), e 5 (by omega), hd _ (by simp only [dKeep, Bool.or_eq_true, beq_iff_eq]; omega),
    hd _ (by simp only [dKeep, Bool.or_eq_true, beq_iff_eq]; omega)]
  exact h t ht

omit [Host] in
/-- `RunsFit` across a change of ghosts that keeps `rlKeep`'s. -/
theorem RunsFit.carryR {g g' : Nat → BitVec 64} (h : RunsFit g) (hg : ∀ j, rlKeep j = true → g' j = g j) :
    RunsFit g' :=
  h.carry fun j h1 h2 => hg j (by
    simp only [rlKeep, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]; omega)

/-- An edge from `A` sets the descriptors' runs: from part c's entry (`c0`), each to its state's
(`1704 + 10 t`, `1705 + 10 t`); from another cut, none of them. -/
def dsOk (A : Cut2) (σ : List (Nat × Sym)) : Bool :=
  if A.i = 6253 then (List.range 3).all fun t =>
    σ.lookup (1203 + 10 * t) == some (.var (1704 + 10 * t)) && σ.lookup (1204 + 10 * t) == some (.var (1705 + 10 * t))
  else σ.all fun q => !dKeep q.1

/-- The value `s` is `0` (`test`, `je`). -/
def zS (s : Sym) : SBool := .cmp .eq .W64 (.bin .and .W64 s s) (.lit 0)

/-- `posix_memalign`'s status (EAX, ghost 1230) not `0`. -/
def eaxS : SBool := .not (.cmp .eq .W32 (.bin .and .W32 (.var 1230) (.var 1230)) (.lit 0))

/-- **An edge from `A` to `B` keeps tree `t`'s groups** (`σ` its ghosts, `cs` its conditions): a tree
done at `A` keeps its count and block (`1205 + 10 t`, `1207 + 10 t`); one done at `B` but not at `A`
has its old block kept, its capacity (ghost `1707 + 10 t`) no less than its count, its block the old
one (`1708 + 10 t`), or its new one (ghost 1231, `posix_memalign`'s success, its count kept), or its
count `0` (its bytes `0`, no overflow). -/
def tOk (A B : Cut2) (σ : List (Nat × Sym)) (cs : List (SBool × Bool)) (t : Nat) : Bool :=
  let c := sv σ (1205 + 10 * t)
  let z := cs.contains (zS (szS c), true) && cs.contains (bndS c, false)
  match kd A.i t, kd B.i t with
  | .done, .done => (σ.lookup (1205 + 10 * t)).isNone && (σ.lookup (1207 + 10 * t)).isNone
  | .old, .old => true
  | .old, .freed => true
  | .old, .done => (cs.contains (.not (.cmp .ult .W64 (.var (1707 + 10 * t)) c), true) &&
      sv σ (1207 + 10 * t) == .var (1708 + 10 * t)) || z
  | .freed, .done => z
  | .alloc, .done => ((σ.lookup (1205 + 10 * t)).isNone && sv σ (1207 + 10 * t) == .var 1231 &&
      cs.contains (eaxS, false)) || z
  | _, _ => false

/-- A call of tree `t`'s `posix_memalign` (`l`): RDX its count's bytes, no overflow, not `0`. -/
def pmOk (t : Nat) (l : Leaf) : Bool :=
  l.S.reg .rdx == some (szS (.var (1205 + 10 * t))) && l.conds.contains (bndS (.var (1205 + 10 * t)), false) &&
    l.conds.contains (zS (szS (.var (1205 + 10 * t))), false)

/-- **A walk of part c from `A`**: each leaf at a cut `B` of `Bs` keeps the trees' groups (`tOk`) and
goes to a `free` of tree `t`'s groups' old block only when its capacity (ghost `1700 + 10 t + 7`) is
not `0`; each call returning to a cut of `Cs` (`callee`) sets none of `cdKeep`'s ghosts, and a
`posix_memalign`'s is tree `doneIdx A.i`'s (`pmOk`); each edge sets the descriptors' runs as `dsOk`
has it. -/
def cOk (A : Cut2) (Bs Cs : List Cut2) (callee : Cut2 → Callee) : Option (List Leaf) → Bool
  | some lv => lv.all fun l => match l.stop with
    | .at n => Bs.all fun B => B.i != n ||
        ((List.range 3).all fun t => tOk A B (σOf [] A B l.S) l.conds t) &&
          (!cfCut n || l.conds.contains (nzC (1700 + 10 * doneIdx n + 7), false)) && dsOk A (σOf [] A B l.S)
    | .call _ n => Cs.all fun C => C.i != n ||
        let ex := exOf (callee C).res (callee C).resM
        (σOf ex A C l.S).all (fun q => !cdKeep q.1) && !ex.any cdKeep && (!pmCut n || pmOk (doneIdx A.i) l)
    | _ => true
  | none => false

/-- The chunks' capacity from a count `n`: `max(n, 4)` (`n` below `5` gives `4`). -/
def capS (n : Sym) : Sym := .ite (.not (.cmp .ult .W64 n (.lit 5))) n (.lit 4)

/-- The `n` of a capacity `capS n`. -/
def capArg : Sym → Sym
  | .ite _ n _ => n
  | _ => .lit 0

/-- The chunks' overflow branch (to `.LBB384_1078`, 8896): their bytes `capS n << 4` past
`2^63 - 8`, or `n` past `2^60 - 1`. -/
def ovfS (n : Sym) : SBool :=
  .not (.cmp .eq .W8 (.bin .or .W8
    (.bin .merge .W8 (.lit 9223372036854775800) (.ite (.and
      (.not (.cmp .ult .W64 (.bin .shl .W64 (capS n) (.lit 4)) (.lit 9223372036854775800)))
      (.not (.cmp .eq .W64 (.bin .shl .W64 (capS n) (.lit 4)) (.lit 9223372036854775800)))) (.lit 1) (.lit 0)))
    (.bin .merge .W8 (.lit 1152921504606846975) (.ite (.and
      (.not (.cmp .ult .W64 n (.lit 1152921504606846975)))
      (.not (.cmp .eq .W64 n (.lit 1152921504606846975)))) (.lit 1) (.lit 0)))) (.lit 0))

/-- **The chunks' `__rust_alloc`** (`l`, the call's ghosts `σ`): their capacity (ghost 1327) `capS n`
for some count `n`, the overflow branch not taken (`ovfS`), RDI the capacity's bytes `1327 << 4`. -/
def allocSz (l : Leaf) (σ : List (Nat × Sym)) : Bool :=
  sv σ 1327 == capS (capArg (sv σ 1327)) && l.conds.contains (ovfS (capArg (sv σ 1327)), false) &&
    l.S.reg .rdi == some (.bin .shl .W64 (sv σ 1327) (.lit 4))

/-- **The calls of a walk of part d from `A`** to `lb`, returning to a cut `C` of `Cs` whose check
the leaf passes (`callE`, the callee `callee C`): `callR`'s conditions (the ghosts keep the base ones
and miss `rlKeep`'s and `cdKeep`'s, the results' none of them, the ranges the stack's, RSP the return
address's, the registers `regs`) and `sz`'s. -/
def dCallOk (A : Cut2) (Cs : List Cut2) (callee : Cut2 → Callee) (lb : Label) (regs : List (Reg64 × Sym))
    (sz : Leaf → List (Nat × Sym) → Bool) : Option (List Leaf) → Bool
  | some lv => lv.all fun l => match l.stop with
    | .call lb' n => Cs.all fun C => C.i != n || !callE (callee C) A C l.S || (
        let ex := exOf (callee C).res (callee C).resM
        let σ := σOf ex A C l.S
        lb' == lb && KeepsBase σ && ex.all keyOk && decide (26 ≤ pOf σ ex A C) &&
          σ.all (fun q => !rlKeep q.1 && !cdKeep q.1) && !ex.any rlKeep && !ex.any cdKeep &&
          (limOf l.S ++ (callee C).clim).all StackLim && l.S.reg .rsp == some (.ptr 8 (-8)) &&
          regs.all (fun q => l.S.reg q.1 == some q.2) && sz l σ)
    | _ => true
  | none => false

/-- The chunks' grown capacity (`.LBB384_913`), `R` the groups left (RBX's ghost, 1321), `c` the
capacity: the request `c + (R + 1)` (`2^64 - 1` when `R + 1` wraps), or twice the capacity when larger. -/
def r1S (R : Sym) : Sym := .bin .add .W64 R (.lit 1)
def rpS (R : Sym) : Sym := .ite (.cmp .eq .W64 (r1S R) (.lit 0)) (.lit 18446744073709551615) (r1S R)
def reqS (R c : Sym) : Sym := .bin .add .W64 c (rpS R)
def dblS (c : Sym) : Sym := .bin .add .W64 c c
def mxS (R c : Sym) : Sym :=
  .ite (.and (.not (.cmp .ult .W64 (reqS R c) (dblS c))) (.not (.cmp .eq .W64 (reqS R c) (dblS c)))) (reqS R c) (dblS c)

/-- `x` above `b`. -/
def gtS (x : Sym) (b : Nat) : SBool := .and (.not (.cmp .ult .W64 x (.lit b))) (.not (.cmp .eq .W64 x (.lit b)))

/-- The growth's overflow branch (to `.LBB384_1080`, 8898): the grown capacity's bytes past
`2^63 - 8`, or the capacity past `2^60 - 1`. -/
def rovfS (R c : Sym) : SBool :=
  .not (.cmp .eq .W8 (.bin .or .W8
    (.bin .merge .W8 (reqS R c) (.ite (gtS (.bin .shl .W64 (mxS R c) (.lit 4)) 9223372036854775800) (.lit 1) (.lit 0)))
    (.bin .merge .W8 (mxS R c) (.ite (gtS (mxS R c) 1152921504606846975) (.lit 1) (.lit 0)))) (.lit 0))

/-- **The chunks' `__rust_realloc`** (`l`, the call's ghosts `σ`), `R` the groups left: below `5` the
grown capacity is never (`4`'s branch, dead: the capacity is at least `4`); else the grown
capacity (ghost 1329) `mxS`, no carry, no overflow, the length (1325, kept, and the slot's offset
1326) the capacity, RCX its bytes. -/
def reallocSz (l : Leaf) (σ : List (Nat × Sym)) : Bool :=
  l.conds.contains (.not (.cmp .ult .W64 (mxS (sv σ 1321) (.var 1327)) (.lit 5)), false) ||
  (sv σ 1329 == mxS (sv σ 1321) (.var 1327) && l.conds.contains (rovfS (sv σ 1321) (.var 1327), false) &&
    l.conds.contains (.cmp .addC .W64 (.var 1327) (rpS (sv σ 1321)), false) &&
    l.conds.contains (.not (.cmp .eq .W64 (v 1325) (v 1327)), false) &&
    sv σ 1325 == v 1325 && sv σ 1326 == v 1326 &&
    l.S.reg .rcx == some (.bin .shl .W64 (sv σ 1329) (.lit 4)))

/-- The regions of a chunks' cut whose bytes a leaf from it writes: the slot (`chB`, `chW`). -/
def chHs (i : Nat) : List Nat := if i = 7502 ∨ i = 7520 then [26] else []

/-- **An edge of the chunks' loop from `A` to `B`**: `edgeOk2` with `B`'s regions from 26 on new,
its ghosts none of the base ones, `rlKeep`'s or `cdKeep`'s, its ranges `limsE`'s with `chHs`, its
writes the stack's or the slot's (region 26), the ranges on region 26 inside it. -/
def chEdge (A B : Cut2) (S : SState) : Bool :=
  edgeOk2 (σOf [] A B S) A B 26 S (limOf S) && KeepsBase (σOf [] A B S) &&
    (σOf [] A B S).all (fun q => !(rlKeep q.1 || cdKeep q.1)) && limsE (σOf [] A B S) [] A B (chHs A.i) (limOf S) &&
    (limOf S).all (fun q => StackLim q || q.1 == 26) &&
    (A.dirty.tail ++ limOf S).all fun q => q.1 != 26 || decide (q.2.2 ≤ sizeAt A.toCut 26)

/-- A walk of the chunks' loop from `A`: every leaf at a cut of `Bs`, by `chEdge`. -/
def chOk (A : Cut2) (Bs : List Cut2) : Option (List Leaf) → Bool
  | some lv => lv.all fun l => match l.stop with
    | .at n => Bs.any fun B => B.i == n && chEdge A B l.S
    | _ => false
  | none => false

/-- Each leaf of a walk from `A` at a cut of `Bs` passes `chEdge`. -/
def chOut (A : Cut2) (Bs : List Cut2) : Option (List Leaf) → Bool
  | some lv => lv.all fun l => match l.stop with
    | .at n => !Bs.any (·.i == n) || Bs.any fun B => B.i == n && chEdge A B l.S
    | _ => true
  | none => false

/-- The slot's window in the block `b`: `b` plus the slot's offset plus 8 (1326), less 8. -/
def slotS (b : Sym) : Sym := .bin .add .W64 (.bin .add .W64 b (v 1326)) (.lit 18446744073709551608)

/-- The ghosts `js` kept. -/
def kp (js : List Nat) : List (Nat × Sym) := js.map fun j => (j, .var j)

/-- The conditions and ghosts of the chunks' edges from directive `i` to `j`: the block not null
(`chA → chB`, `chG → chN`), the first slot (`chB → chL`), the length below the capacity (`chL →
chW`), the next slot (`chW → chL`), the grown block (`chN → chW`). -/
def chSpec (i j : Nat) : List (SBool × Bool) × List (Nat × Sym) :=
  match i, j with
  | 7500, 7502 => ([(nzC 1320, false)], (1330, v 1320) :: kp [1320, 1327])
  | 7502, 7526 => ([], (1325, .lit 1) :: (1326, .lit 24) :: kp [1320, 1327])
  | 7526, 7520 => ([(.not (.cmp .eq .W64 (v 1325) (v 1327)), true)], (1330, slotS (v 1320)) :: kp [1320, 1325, 1326, 1327])
  | 7520, 7526 => ([], (1325, .bin .add .W64 (v 1325) (.lit 1)) :: (1326, .bin .add .W64 (.lit 16) (v 1326)) ::
      kp [1320, 1327])
  | 7597, 7509 => ([(.not (nzC 1328), true)], kp [1325, 1326, 1328, 1329])
  | 7509, 7520 => ([], (1320, v 1328) :: (1327, v 1329) :: (1330, slotS (v 1328)) :: kp [1325, 1326])
  | _, _ => ([], [])

/-- Each leaf of a walk from `A` at a cut `B` of `Bs` holds `chSpec`'s conditions and sets its ghosts. -/
def chLk (A : Cut2) (Bs : List Cut2) : Option (List Leaf) → Bool
  | some lv => lv.all fun l => match l.stop with
    | .at n => Bs.all fun B => B.i != n ||
        ((chSpec A.i B.i).1.all fun c => l.conds.contains c) &&
          (chSpec A.i B.i).2.all fun q => sv (σOf [] A B l.S) q.1 == q.2
    | _ => true
  | none => false

omit [Host] in
theorem chOk_leaf {A : Cut2} {Bs : List Cut2} {lv : List Leaf} (h : chOk A Bs (some lv) = true) {l : Leaf}
    (hl : l ∈ lv) : ∃ B ∈ Bs, l.stop = .at B.i ∧ chEdge A B l.S = true := by
  have h' := List.all_eq_true.mp h l hl
  cases hs : l.stop with
  | «at» n =>
    simp only [hs, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h'
    obtain ⟨B, hB, hi, he⟩ := h'
    exact ⟨B, hB, by rw [hi], he⟩
  | _ => simp [hs] at h'

omit [Host] in
theorem chOut_leaf {A : Cut2} {Bs : List Cut2} {lv : List Leaf} (h : chOut A Bs (some lv) = true) {l : Leaf}
    (hl : l ∈ lv) {n : Nat} (hn : Bs.any (·.i == n) = true) (hs : l.stop = .at n) :
    ∃ B ∈ Bs, B.i = n ∧ chEdge A B l.S = true := by
  have h' := List.all_eq_true.mp h l hl
  simp only [hs, hn, Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at h'
  exact h'

omit [Host] in
theorem chLk_leaf {A : Cut2} {Bs : List Cut2} {lv : List Leaf} (h : chLk A Bs (some lv) = true) {l : Leaf}
    (hl : l ∈ lv) {B : Cut2} (hB : B ∈ Bs) (hs : l.stop = .at B.i) :
    (∀ c ∈ (chSpec A.i B.i).1, c ∈ l.conds) ∧ ∀ q ∈ (chSpec A.i B.i).2, sv (σOf [] A B l.S) q.1 = q.2 := by
  have h0 := List.all_eq_true.mp h l hl
  simp only [hs] at h0
  have h' := List.all_eq_true.mp h0 B hB
  simp only [bne_self_eq_false, Bool.false_or, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem,
    beq_iff_eq] at h'
  exact h'

omit [Host] in
theorem chEdge_parts {A B : Cut2} {S : SState} (h : chEdge A B S = true) :
    edgeOk2 (σOf [] A B S) A B 26 S (limOf S) = true ∧ KeepsBase (σOf [] A B S) = true ∧
      (∀ j, rlKeep j = true → (σOf [] A B S).lookup j = none) ∧
      (∀ j, cdKeep j = true → (σOf [] A B S).lookup j = none) ∧
      limsE (σOf [] A B S) [] A B (chHs A.i) (limOf S) = true ∧ (∀ q ∈ limOf S, StackLim q = true ∨ q.1 = 26) ∧
      ∀ q ∈ A.dirty.tail ++ limOf S, q.1 = 26 → q.2.2 ≤ sizeAt A.toCut 26 := by
  simp only [chEdge, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
  exact ⟨h1, h2, fun j hj => E.lookup_none_of_all (p := fun j => rlKeep j || cdKeep j) h3 (by simp [hj]),
    fun j hj => E.lookup_none_of_all (p := fun j => rlKeep j || cdKeep j) h3 (by simp [hj]), h4,
    fun q hq => by simpa using List.all_eq_true.mp h5 q hq,
    fun q hq h26 => by simpa [h26] using List.all_eq_true.mp h6 q hq⟩

/-- Tree 0's runs at its `coarsen` (`cc0`: RSI ghost 1316, RDX 1317) its descriptor's. -/
def ccEq (σ : List (Nat × Sym)) : Bool := σ.lookup 1316 == some (.var 1203) && σ.lookup 1317 == some (.var 1204)

/-- Each leaf of a walk from `A` at tree 0's `coarsen` (`cc0`) passes `ccEq`. -/
def ccOk (A : Cut2) : Option (List Leaf) → Bool
  | some lv => lv.all fun l => match l.stop with
    | .at n => n != 7628 || ccEq (σOf [] A cc0 l.S)
    | _ => true
  | none => false

/-- At a cut of parts c and d with `PR`, `X` its part's facts. -/
abbrev CDAt (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell dtpoff : BitVec 64)
    (sc : Scratches) (a : ProductsArgs) (m0 : MachineData) (A : Cut2)
    (X : RtState → (Nat → BitVec 64) → MachineData → Prop) (st : MachineState) : Prop :=
  ∃ g, At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
    (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a X g d) g st

/-- **A walk of parts c and d with no call and no stop left to the caller** (`rl_walkR`): from a
`Plain` cut with `PR`, at one of the `Plain` cuts `Bs` with `PR`, the part's facts carried by `hX`,
or at a stop. -/
theorem cd_to (hp : Placed code k) (hpre : ProductsPre rt S σ0 T pool wp cell tlsIndex dtpoff sc a m0)
    (hS : 3200 ≤ S) {A : Cut2} {Bs : List Cut2} (hAp : Plain A) (hBs : ∀ B ∈ Bs, Plain B)
    {X X' : RtState → (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st : MachineState}
    (hA : At2 k m0 48 (Out σ0 S m0 T sc a) (Hp S σ0 T pool wp sc a m0) A
      (fun g d => Base m0 g d ∧ PR rt σ0 m0 T pool wp cell dtpoff sc a X g d) g st)
    {lv : List Leaf} (hw : run code jumpTargets stopsCD A.i A.S = some lv)
    (hok : walkR A Bs [] cdCallee [] cdPanics (some lv) = true)
    (hX : ∀ σr (g' : Nat → BitVec 64) (d' : MachineData), (∀ j, rlKeep j = true → g' j = g j) →
      Kept st.data.dmem d'.dmem → X σr g st.data → X' σr g' d') :
    Eventually (step1 Host.exe)
      (fun s => (∃ B ∈ Bs, CDAt k rt S σ0 T pool wp cell dtpoff sc a m0 B X' s) ∨ AtStop s) st :=
  rl_walkR hp hpre hS hAp hBs hA hw hok cdPanics_sites (X' := fun _ => X')
    (fun _ _ _ _ _ _ σr d' _ hg hk _ hx => hX σr _ d' hg hk hx) (fun _ _ h => .inr h)
    (fun B hB _ g' h => .done _ (.inl ⟨B, hB, g', h⟩)) (fun _ _ _ _ hC => absurd hC List.not_mem_nil)
    (fun _ _ _ hn => absurd hn List.not_mem_nil)

end

/-! ## The cuts with no region of their own -/

theorem c0_plain : Plain c0 := cutL_plain
theorem h721_plain : Plain h721 := cutL_plain
theorem cf0_plain : Plain cf0 := cutL_plain.withRet _
theorem fr0_plain : Plain fr0 := cutL_plain.withRet _
theorem pm0_plain : Plain pm0 := cutL_plain
theorem cf1_plain : Plain cf1 := cutL_plain.withRet _
theorem fr1_plain : Plain fr1 := cutL_plain.withRet _
theorem pm1_plain : Plain pm1 := cutL_plain
theorem cf2_plain : Plain cf2 := cutL_plain.withRet _
theorem fr2_plain : Plain fr2 := cutL_plain.withRet _
theorem pm2_plain : Plain pm2 := cutL_plain
theorem d0_plain : Plain d0 := cutL_plain.withRet _
theorem chA_plain (k : Nat) : Plain (chA k) := cutL_plain
theorem chL_plain (k : Nat) : Plain (chL k) := cutL_plain.withRet _
theorem chG_plain (k : Nat) : Plain (chG k) := cutL_plain
theorem chN_plain (k : Nat) : Plain (chN k) := cutL_plain
theorem e80_plain : Plain e80 := cutL_plain
theorem cc0_plain : Plain cc0 := cutL_plain.withRet _
theorem co0_plain : Plain co0 := cutL_plain.withRet _
theorem co1_plain : Plain co1 := cutL_plain.withRet _
theorem co2_plain : Plain co2 := cutL_plain
theorem ve_plain : Plain ve := cutL_plain.withRet _

end

end ProverAsm.Bus.X64.Products.RL.CD
