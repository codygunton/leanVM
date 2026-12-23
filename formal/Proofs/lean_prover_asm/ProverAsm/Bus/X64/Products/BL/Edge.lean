module

public import ProverAsm.Bus.X64.Products.BL.Cuts
public import ProverAsm.Bus.X64.Products.R.Cuts
public import ProverAsm.Bus.X64.Products.WalkOk
public import Bridge.ProverAsm.Statement.Bus.X64

/-!
# `BL`'s edges: the check of a walk's leaves

A walk from a cut of tree `t` ends at a cut of `cuts t`, at the next tree's head (`next t`: `hd 1`,
`hd 2`, then `R`'s `rt`), at a call returning to a cut, at a call of a stop entry (`stopSites`), or
at one of the stops a cut's facts refute (`refuted`: 403, a fourth group of sixteen headers,
`D ≥ 64`; 536, a capacity of `2^64 - 1`; the `infeasible` calls). `walkB A Bs` is `Products.walkOk`
with `BL`'s callees (`callee`: `malloc`'s block in RAX) and stops, and every call returning to `A`'s
`ret` (`retsOk`, which gives the walk's `RetOk`: `walkB_retOk`).
-/

namespace ProverAsm.Bus.X64.Products.BL

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg

@[expose] public section

/-- The head after tree `t`: tree `t + 1`'s, or `R`'s `rt` after tree 2. -/
def next (t : Nat) : Cut2 := if t < 2 then hd (t + 1) else rt

/-- The cuts a walk of tree `t` ends at. -/
def tgts (t : Nat) : List Cut2 := cuts t ++ [next t]

/-- The stops a cut's facts refute: 403 (`D ≥ 64`), 536 (a capacity of `2^64 - 1`), the
infeasible calls. -/
def refuted : List Nat := [403, 536] ++ infeasible

/-- The callees, by their return directive: `malloc`'s block in RAX (`layers`' 44, `next`'s 60, the
root's 77); `drain` (787) writes the pool's counter; the others' results unused, their ranges none of
the cut's. -/
def callee : Nat → Callee
  | 339 => { res := [(.rax, 44)] }
  | 670 => { res := [(.rax, 60)] }
  | 616 => { res := [(.rax, 77)] }
  | 1130 => { res := [(.rax, 77)] }
  | 787 => { clim := [(o0, 128, 136)] }
  | _ => {}

/-- A walk's calls return to `A`'s `ret`. -/
def retsOk (A : Cut2) : Option (List Leaf) → Bool
  | some lv => lv.all fun l => match l.stop with
    | .call _ n => n == A.ret
    | .callAt _ n => n == A.ret
    | _ => true
  | none => false

/-- A walk of `BL` from `A`: its leaves checked (`walkOk`), its calls returning to `A`'s `ret`. -/
def walkB (A : Cut2) (Bs : List Cut2) (w : Option (List Leaf)) : Bool :=
  walkOk callee (refuted ++ stopSites) A Bs w && retsOk A w

theorem walkB_walkOk {A : Cut2} {Bs : List Cut2} {w : Option (List Leaf)} (h : walkB A Bs w = true) :
    walkOk callee (refuted ++ stopSites) A Bs w = true :=
  (Bool.and_eq_true _ _ ▸ h).1

/-- **A walk's calls return to `A`'s `ret`** (`retsOk`). -/
theorem retsOk_retOk [Host] {A : Cut2} {lv : List Leaf} (h2 : retsOk A (some lv) = true)
    {k : Nat} {g : Nat → BitVec 64} {d : MachineData} :
    AllOf (fun lf => lf.stop.RetOk (A.envAt k g d) k) lv := by
  have hall : ∀ l ∈ lv, l.stop.RetOk (A.envAt k g d) k := fun l hl => by
    have h' := List.all_eq_true.mp h2 l hl
    revert h'
    cases l.stop with
    | call f n => intro h'; simp only [beq_iff_eq] at h'; simp only [Stop.RetOk, h']; rfl
    | callAt t n => intro h'; simp only [beq_iff_eq] at h'; simp only [Stop.RetOk, h']; rfl
    | _ => intro _; trivial
  clear h2
  induction lv with
  | nil => trivial
  | cons l lv ih =>
    exact ⟨hall l (List.mem_cons_self ..), ih fun l' hl' => hall l' (List.mem_cons_of_mem _ hl')⟩

/-- **A `walkB` walk's calls return to `A`'s `ret`.** -/
theorem walkB_retOk [Host] {A : Cut2} {Bs : List Cut2} {lv : List Leaf} (h : walkB A Bs (some lv) = true)
    {k : Nat} {g : Nat → BitVec 64} {d : MachineData} :
    AllOf (fun lf => lf.stop.RetOk (A.envAt k g d) k) lv :=
  retsOk_retOk (Bool.and_eq_true _ _ ▸ h).2

/-! ## The levels' loop: `next`'s `malloc` -/

/-- The tail's flag off `layers[level]`'s length (the word at 16 of region `o0`). -/
def neL : Sym :=
  .bin .merge .W8 (.lit 0)
    (.ite (.not (.cmp .eq .W64 (.bin .and .W64 (.load o0 16 8) (.lit 3)) (.lit 0))) (.lit 1) (.lit 0))

/-- `next`'s capacity off `layers[level]`'s length: `capS` before the edge sets ghosts 62 and 84. -/
def capL : Sym :=
  .bin .and .W64 (.bin .add .W64 (.lit 3) (.bin .add .W64 (.bin .shr .W64 (.load o0 16 8) (.lit 2)) neL)) mask

/-- `next`'s length as the edge from `c678` to the dispatch computes it (ghost 85): `⌊n / 4⌋ + tail`,
at most `next`'s capacity (`capS`). -/
def nxV : Sym :=
  .ite (.not (.cmp .ult .W64 (.bin .add .W64 fullS neS) capS)) capS (.bin .add .W64 fullS neS)

/-- `layers[level + 2]`'s header (`c992`'s alias): `layers`' block (44) plus `24` times the next level (72). -/
def a992 : Sym := .bin .add .W64 (.var 44) (.bin .mul .W64 (x3 (.var 72)) (.lit 8))

/-- The level's length (62) a multiple of four: no tail, the walk from `c853` to `c992`. -/
def rem0 : SBool :=
  .cmp .eq .W64 (.bin .and .W64 (.bin .and .W64 (.var 62) (.lit 3)) (.bin .and .W64 (.var 62) (.lit 3))) (.lit 0)

/-- The edge from `c641` to `c670` (`next`'s `malloc`): `current`'s pointer and length (61, 62) off
`layers[level]`, the tail's flag (84). -/
abbrev σ641 : List (Nat × Sym) := [(61, .load o0 8 8), (62, .load o0 16 8), (84, neL)]

/-- `next`'s block (ghost 60) not null: the walk from `c670` reaches `c678` under it. -/
def nz60 : SBool := .not (.cmp .eq .W64 (.bin .and .W64 (.var 60) (.var 60)) (.lit 0))

/-! ## `next_level`'s dispatch -/

/-- `next_level`'s trampoline (`for_each_chunks_mut`'s `for_each`, `gkrVtables`' sixth). -/
def tramp5 : Label := (ProverAsm.Statement.Bus.X64.gkrVtables.getD 5 ("", "")).2

/-! ## The pool's path -/

/-- A thread panicking (`GLOBAL_PANIC_COUNT`, region 23, shifted out of its top bit): the walks reach
`is_zero_slow_path` (1052, 1068, 1100, 1109) when this is true. -/
def panicC : SBool :=
  .not (.cmp .eq .W64 (.bin .and .W64 (.bin .shl .W64 (.load 23 0 8) (.lit 1)) (.bin .shl .W64 (.load 23 0 8) (.lit 1)))
    (.lit 0))

/-- The `cmpxchg` from `0` of the futex word at `o` of the pool: the walks reach `lock_contended`
(1045 the dispatch lock's, 1062 the panic lock's) when this is false. -/
def lockC (o : Nat) : SBool := .cmp .eq .W32 (.lit 0) (.load o0 o 4)

/-- A lock's poison flag (the byte at `o` of the pool) set: the walks reach `unwrap_failed` (8704 the
dispatch lock's at 540, 8722 the panic lock's at 548) when this is true. -/
def poisonC (o : Nat) : SBool :=
  .not (.cmp .eq .W8 (.bin .and .W8 (.un (.zext .W8) .W32 (.load o0 o 1)) (.un (.zext .W8) .W32 (.load o0 o 1)))
    (.lit 0))

/-- No worker (the workers' count at 584 `0`): the walk reaches `slice_index_fail` (8712) when this is
true. -/
def zeroT : SBool := .cmp .eq .W64 (.bin .and .W64 (.load o0 584 8) (.load o0 584 8)) (.lit 0)

/-- A panic payload pending (the word at 552 of the pool not `0`): the walks reach `resume_unwind`
(8911) when this is true. -/
def payC : SBool := .not (.cmp .eq .W64 (.bin .and .W64 (.load o0 552 8) (.load o0 552 8)) (.lit 0))

/-- More than one worker (`24 T ≠ 24`, `T` the workers' count at 584). -/
def twoC : SBool :=
  .not (.cmp .eq .W64 (.bin .add .W64 (.bin .shl .W64 (.load o0 584 8) (.lit 3))
    (.bin .mul .W64 (.bin .shl .W64 (.load o0 584 8) (.lit 3)) (.lit 2))) (.lit 24))

/-- The wake loop's end: the next worker's offset (`81` plus `24`) the end (`71`). -/
def endC : SBool := .cmp .eq .W64 (.var 71) (.bin .add .W64 (.lit 24) (.var 81))

/-- A worker's `Once` word (at `8` of its block, region `o0 + 1`) not `0`: not started. -/
def onceC : SBool :=
  .not (.cmp .eq .W32 (.bin .and .W32 (.load (o0 + 1) 8 4) (.load (o0 + 1) 8 4)) (.lit 0))

/-- The publication's writes: the generation, the counter, `entry`, `exited`, the job, the dispatch
lock (`PubOff`), the frame's words. -/
def pubLim : List (Nat × Nat × Nat) :=
  [(8, 304, 392), (o0, 0, 8), (o0, 128, 136), (o0, 256, 264), (o0, 384, 392), (o0, 512, 540)]

/-- The join's writes: `entry`, the two locks' futex words, the payload's first word (`JoinOff`). -/
def joinLim : List (Nat × Nat × Nat) := [(o0, 256, 264), (o0, 536, 540), (o0, 544, 548), (o0, 552, 560)]

/-- The wake loop's next worker: the offset `81` plus `24`, its block `82` (`wAddr`'s). -/
def σW : List (Nat × Sym) :=
  [(82, .bin .add .W64 (.bin .add .W64 (.var 70) (.bin .add .W64 (.lit 24) (.var 81))) (.lit 24)),
    (81, .bin .add .W64 (.lit 24) (.var 81))]

/-- From the publication to the wake loop: the workers (70, `Pool::workers`), the end (71,
`24 (T - 1)`), the first worker's offset (81, `0`) and block (82). -/
def σP : List (Nat × Sym) :=
  [(82, .bin .add .W64 (.bin .add .W64 (.load o0 576 8) (.lit 0)) (.lit 24)),
    (71, .bin .add .W64 (.lit 18446744073709551592) (.bin .add .W64 (.bin .shl .W64 (.load o0 584 8) (.lit 3))
      (.bin .mul .W64 (.bin .shl .W64 (.load o0 584 8) (.lit 3)) (.lit 2)))),
    (81, .lit 0), (70, .load o0 576 8)]

/-- A parked worker: its thread (89, the word at `0` of its block) and parker word (83). -/
def σK : List (Nat × Sym) := [(83, .bin .add .W64 (.load (o0 + 1) 0 8) (.lit 40)), (89, .load (o0 + 1) 0 8)]

/-- **A leaf of the publication** (`c748`): the slow paths and the panics refuted by a condition
(`lockC`, `panicC`, `poisonC`, `zeroT`), the edges to `drain` and to the wake loop (more than one
worker) under the publication's writes. -/
def ok748L (t : Nat) (l : Leaf) : Bool :=
  (l.stop != .at 1045 || l.conds.contains (lockC 536, false)) &&
  (l.stop != .at 1052 || l.conds.contains (panicC, true)) &&
  (l.stop != .at 8704 || l.conds.contains (poisonC 540, true)) &&
  (l.stop != .at 8712 || l.conds.contains (zeroT, true)) &&
  (l.stop != .at 782 || edgeOk2 [] (c748 t) (c782 t) 26 l.S pubLim) &&
  (l.stop != .at 1013 || (edgeOk2 σP (c748 t) (c1013 t) 26 l.S pubLim && l.conds.head? == some (twoC, true)))

/-- **A leaf of the wake loop's head** (`c1013`): past the last worker to `drain`, else the next
worker or, started and parked, its parker word. -/
def ok1013L (t : Nat) (l : Leaf) : Bool :=
  (l.stop != .at 782 || (edgeOk2 [] (c1013 t) (c782 t) 26 l.S [] && l.conds.head? == some (endC, true))) &&
  (l.stop != .at 1013 || (edgeOk2 σW (c1013 t) (c1013 t) 26 l.S [] && l.conds.head? == some (endC, false))) &&
  (l.stop != .at 1021 || (edgeOk2 σK (c1013 t) (c1021 t) 26 l.S [] && l.conds.head? == some (onceC, false)))

/-- **A leaf of a parked worker** (`c1021`): its parker word exchanged with `1`, then the next worker,
`drain`, or a futex wake (`syscall(202, parker, 129, 1)`). -/
def ok1021L (t : Nat) (l : Leaf) : Bool :=
  (l.stop != .at 782 || (edgeOk2 [] (c1021 t) (c782 t) 26 l.S [(o0 + 1, 0, 4)] && l.conds.head? == some (endC, true))) &&
  (l.stop != .at 1013 ||
    (edgeOk2 σW (c1021 t) (c1013 t) 26 l.S [(o0 + 1, 0, 4)] && l.conds.head? == some (endC, false))) &&
  (l.stop != .call "syscall" 1032 ||
    (callOk2 [] [] [] (c1021 t) (c1032 t) 26 l.S [(9, 0, 8), (o0 + 1, 0, 4)] [] [] &&
      l.S.reg .rsp == some (.ptr 8 (-8)) && l.S.reg .rdi == some (.lit 202) && l.S.reg .rdx == some (.lit 129)))

/-- **A leaf after a futex wake** (`c1032`): the next worker or `drain`. -/
def ok1032L (t : Nat) (l : Leaf) : Bool :=
  (l.stop != .at 782 || (edgeOk2 [] (c1032 t) (c782 t) 26 l.S [] && l.conds.head? == some (endC, true))) &&
  (l.stop != .at 1013 || (edgeOk2 σW (c1032 t) (c1013 t) 26 l.S [] && l.conds.head? == some (endC, false)))

/-- **`drain`'s call** (`c782`): RDI the pool, its counter the call's range. -/
def ok782L (t : Nat) (l : Leaf) : Bool :=
  l.stop != .call "_RNvCsbEINLP2WzYj_8parallel5drain" 787 ||
    (callOk2 [] [] [] (c782 t) (c787 t) 26 l.S [(9, 0, 8)] [(o0, 128, 136)] [] &&
      l.S.reg .rsp == some (.ptr 8 (-8)) && l.S.reg .rdi == some (.var 69))

/-- **After `drain`** (`c787`): to the join. -/
def ok787L (t : Nat) (l : Leaf) : Bool := l.stop != .at 790 || edgeOk2 [] (c787 t) (c790 t) 26 l.S []

/-- The `n` bytes at `o` of region `r` are `v`'s newest write's (`wroteAt`'s check). -/
def wrote (r o n : Nat) (v : Sym) (S : SState) : Bool :=
  (List.range n).all fun i => findWrite r (o + i) S.mem == some (v, i)

/-- **A leaf of the join** (`c790`): the slow paths and the panics refuted (`lockC`, `panicC`,
`poisonC`, `payC`), the edge to `c853` under the join's writes, both locks' futex words and the
payload's first word `0`. -/
def ok790L (t : Nat) (l : Leaf) : Bool :=
  (l.stop != .at 1062 || l.conds.contains (lockC 544, false)) &&
  ((l.stop != .at 1068 && l.stop != .at 1100 && l.stop != .at 1109) || l.conds.contains (panicC, true)) &&
  (l.stop != .at 8722 || l.conds.contains (poisonC 548, true)) &&
  (l.stop != .at 8911 || l.conds.contains (payC, true)) &&
  (l.stop != .at 853 || (edgeOk2 [] (c790 t) (c853 t) 25 l.S joinLim && wrote o0 536 4 (.lit 0) l.S &&
    wrote o0 544 4 (.lit 0) l.S && wrote o0 552 8 (.lit 0) l.S))

/-! ## The refuted stops -/

/-- `D`'s bits `112` are `48`: the walk from `c389` reaches 403 when this is false. -/
def d112eq : SBool := .cmp .eq .W32 (.bin .and .W32 (.un .trunc .W32 (.var 26)) (.lit 112)) (.lit 48)

/-- The `fours`' capacity (ghost 93) is `2^64 - 1`: the walk from `c505` reaches 536 when this is
true. -/
def capMax : SBool := .cmp .eq .W64 (.var 93) (.lit 18446744073709551615)

section
variable [Kraken.Labels]

/-- A leaf's first condition holds. -/
theorem condsOk_head {env : Env} {cs : List (SBool × Bool)} {c : SBool × Bool} (h : cs.head? = some c)
    (hc : CondsOk env cs) : c.1.eval env = c.2 := by
  cases cs with
  | nil => cases h
  | cons c' cs => cases h; exact hc.1

/-- **403 is refuted**: with `48 ≤ D < 64`, `D`'s bits `112` are `48`. -/
theorem stop403 {env : Env} {l : Leaf} (h : l.conds.head? = some (d112eq, false)) (hc : CondsOk env l.conds)
    (h48 : 48 ≤ (env.vars 26).toNat) (h64 : (env.vars 26).toNat < 64) : False := by
  have h1 := condsOk_head h hc
  obtain ⟨n, hn, hD⟩ : ∃ n, n = (env.vars 26).toNat ∧ env.vars 26 = BitVec.ofNat 64 n :=
    ⟨_, rfl, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]⟩
  rw [← hn] at h48 h64
  simp only [d112eq, SBool.eval, Sym.eval, hD] at h1
  revert h1
  interval_cases n <;> decide

/-- **536 is refuted**: a capacity below `2^63` is not `2^64 - 1`. -/
theorem stop536 {env : Env} {l : Leaf} (h : l.conds.head? = some (capMax, true)) (hc : CondsOk env l.conds)
    (hcap : (env.vars 93).toNat < 2 ^ 63) : False := by
  have h1 := condsOk_head h hc
  have h2 : env.vars 93 = BitVec.ofNat 64 18446744073709551615 := by
    simp only [capMax, SBool.eval, Sym.eval, CmpOp.apply, low, beq_iff_eq, Width.bits, BitVec.setWidth_eq] at h1
    exact h1
  rw [h2] at hcap
  exact absurd hcap (by decide)

end

end

end ProverAsm.Bus.X64.Products.BL
