module

public import Bridge.ProverAsm.Statement.Commit.X64
public import Bridge.ProverAsm.Statement.Whir.Layout
public import ProverAsm.Model.Ntt.Drivers.Rebuild
public import ProverX64V3Clmul.Runtime.AllocAbort

/-!
# `Rebuild::new`'s iterator: `next`'s contract

`Rebuild::new` (`crates/prover/pcs/src/ntt/openings.rs`) groups the queried sub-blocks `subs` by coset:
`subs.chunk_by(|a, b| a >> g == b >> g).map(|run| { let start = next; next += run.len(); (start..next, run[0] >> g,
run.iter().map(|&s| s & (rows - 1)).collect()) })`. `NextSpec` is the contract of that iterator's `next`, with
`rows = 2 ^ g`.

The iterator is 48 bytes: the rest of `subs` (pointer, length), a pointer to `g`, a pointer to the counter `next`, a
pointer to `g` again (the same address in `AdditiveNttF64::rows`), a pointer to `rows`. The item is 48 bytes: the range
`start..next`, the coset, and the group rows, a `Vec<usize>` (capacity, pointer, length). `None` is the capacity
`2 ^ 64 - 1`.

`IsRun` says which prefix of `subs` a call takes: the longest one of one coset. `blockRuns_isRun` links it to the
model's `blockRuns`.
-/

namespace ProverAsm.Commit.X64.RebuildNext

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Ntt
open ProverAsm.Statement.Whir (UsizesAt)

@[expose] public section

/-- `next` of `Rebuild::new`'s iterator. -/
def nextLabel : Label :=
  "_RNvXs0_NtNtNtCskADBYZwJmSU_4core4iter8adapters3mapINtB5_3MapINtNtNtBb_5slice4iter7ChunkByjNCN\
vMs_NtNtCs1Q7I9Pn6ABD_14pcs_x86v3clmul3ntt8openingsNtB1x_7Rebuild3new0ENCB1s_s_0ENtNtNtB9_6traits\
8iterator8Iterator4nextB1B_"

/-! ## The run a call takes -/

/-- **The first `r` elements of `subs` are its first run**: one coset, and the run ends there. -/
def IsRun (g : Nat) (subs : List Nat) (r : Nat) : Prop :=
  0 < r ∧ r ≤ subs.length ∧ (∀ i < r, subs.getD i 0 / 2 ^ g = subs.getD 0 0 / 2 ^ g) ∧
    (r < subs.length → subs.getD r 0 / 2 ^ g ≠ subs.getD 0 0 / 2 ^ g)

/-- **`blockRuns` takes the run**, then the runs of the rest. -/
theorem blockRuns_isRun (g : Nat) : ∀ (subs : List Nat) (r : Nat), IsRun g subs r →
    blockRuns (fun q ↦ q / 2 ^ g) subs =
      subs.take r :: blockRuns (fun q ↦ q / 2 ^ g) (subs.drop r)
  | [], r, h => by have := h.1; have := h.2.1; simp at this; omega
  | q :: rest, 0, h => absurd h.1 (by omega)
  | q :: [], r + 1, h => by
    have : r = 0 := by have := h.2.1; simp at this; omega
    subst this
    rfl
  | q :: q' :: rest, r + 1, ⟨_, hle, hin, hout⟩ => by
    simp only [List.length_cons] at hle hout
    by_cases hk : q' / 2 ^ g = q / 2 ^ g
    · have hr : 0 < r := by
        rcases Nat.eq_zero_or_pos r with rfl | h
        · exact absurd (by simpa using hk) (hout (by omega))
        · exact h
      have ih := blockRuns_isRun g (q' :: rest) r ⟨hr, by simp only [List.length_cons]; omega,
        fun i hi ↦ by
          have := hin (i + 1) (by omega)
          simp only [List.getD_cons_succ, List.getD_cons_zero] at this ⊢
          rw [this, hk],
        fun hlt ↦ by
          have := hout (by simp only [List.length_cons] at hlt; omega)
          simp only [List.getD_cons_succ, List.getD_cons_zero] at this ⊢
          rwa [hk]⟩
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      rw [blockRuns, ih]
      simp only [runKey, List.take_succ_cons, List.head?_cons, Option.map_some, Option.getD_some, List.drop_succ_cons]
      rw [ite_eq_left hk]
    · have hr : r = 0 := by
        rcases Nat.eq_zero_or_pos r with rfl | h
        · rfl
        · exact absurd (by simpa using hin 1 (by omega)) hk
      subst hr
      simp only [Nat.zero_add, List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
      rw [blockRuns]
      split
      · rename_i run runs hb
        have hkr : runKey (fun q ↦ q / 2 ^ g) run = q' / 2 ^ g := by
          have hm := map_runKey_blockRuns (fun q ↦ q / 2 ^ g) (q' :: rest)
          rw [hb] at hm
          simp only [List.map_cons, dedupConsec] at hm
          split at hm
          · split at hm
            · rename_i h1 h2; simp only [List.cons.injEq] at hm; rw [hm.1, h2]
            · simp only [List.cons.injEq] at hm; exact hm.1
          · simp only [List.cons.injEq] at hm; exact hm.1
        rw [ite_eq_right (by rw [hkr]; exact hk), hb]
      · rename_i hb
        have := flatten_blockRuns (fun q ↦ q / 2 ^ g) (q' :: rest)
        rw [hb] at this
        simp at this

/-! ## The contract -/

/-- The arguments: the item's address, the iterator's, the rest of `subs` (its address and its elements), the counter's
address and value, the addresses of `g`, of `g` again and of `rows`, and `g`. -/
structure NextArgs where
  out : BitVec 64
  it : BitVec 64
  p : BitVec 64
  subs : List Nat
  pn : BitVec 64
  n0 : Nat
  pg : BitVec 64
  pg' : BitVec 64
  pr : BitVec 64
  g : Nat

/-- The regions a call may write. -/
def NextArgs.rw (a : NextArgs) : List (BitVec 64 × Nat) := [(a.out, 48), (a.it, 48), (a.pn, 8)]

/-- The regions a call only reads. Two of them may overlap. -/
def NextArgs.ro (a : NextArgs) : List (BitVec 64 × Nat) :=
  [(a.p, 8 * a.subs.length), (a.pg, 8), (a.pg', 8), (a.pr, 8)]

/-- The bytes a call that gives an item writes: the item, the iterator's slice, the counter. -/
def NextMem (a : NextArgs) (x : BitVec 64) : Prop :=
  InRange a.out 48 x ∨ InRange a.it 16 x ∨ InRange a.pn 8 x

/-- `next`'s entry state, with `S` bytes of stack. -/
def NextPre [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (a : NextArgs) (m : MachineData) : Prop :=
  RtPre rt S σ m ∧ CallRule m ∧ reg m .rdi = a.out ∧ reg m .rsi = a.it ∧ Mapped m.dmem a.out 48 ∧
    UsizeAt m.dmem a.it a.p.toNat ∧ UsizeAt m.dmem (off a.it 8) a.subs.length ∧
    UsizeAt m.dmem (off a.it 16) a.pg.toNat ∧ UsizeAt m.dmem (off a.it 24) a.pn.toNat ∧
    UsizeAt m.dmem (off a.it 32) a.pg'.toNat ∧ UsizeAt m.dmem (off a.it 40) a.pr.toNat ∧
    UsizesAt m.dmem a.p a.subs ∧ UsizeAt m.dmem a.pn a.n0 ∧ UsizeAt m.dmem a.pg a.g ∧
    UsizeAt m.dmem a.pg' a.g ∧ UsizeAt m.dmem a.pr (2 ^ a.g) ∧ a.g < 64 ∧ a.n0 + a.subs.length < 2 ^ 64 ∧
    RegionsRo σ m S a.rw a.ro

/-- `next`'s return with no element left: the item's capacity word is `None`'s, and nothing else changes. -/
def NextNone [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (a : NextArgs) (m m' : MachineData) : Prop :=
  RtPost rt S σ σ (InRange (off a.out 24) 8) m m' ∧ UsizeAt m'.dmem (off a.out 24) (2 ^ 64 - 1)

/-- `next`'s return with an item, the run of `r` elements: the item, its group rows in the fresh block at `q`, the rest
of `subs` in the iterator, the counter. -/
def NextSome [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (a : NextArgs) (m m' : MachineData) (r : Nat)
    (σ' : RtState) (q : BitVec 64) : Prop :=
  IsRun a.g a.subs r ∧ RtPost rt S σ σ' (NextMem a) m m' ∧ NoGift σ σ' m ∧ σ'.live = (q, 8 * r) :: σ.live ∧
    Fresh S σ σ' m m' q (8 * r) ∧ q ≠ 0 ∧ q.toNat % 8 = 0 ∧
    UsizeAt m'.dmem a.out a.n0 ∧ UsizeAt m'.dmem (off a.out 8) (a.n0 + r) ∧
    UsizeAt m'.dmem (off a.out 16) (a.subs.getD 0 0 / 2 ^ a.g) ∧ UsizeAt m'.dmem (off a.out 24) r ∧
    UsizeAt m'.dmem (off a.out 32) q.toNat ∧ UsizeAt m'.dmem (off a.out 40) r ∧
    UsizeAt m'.dmem a.it (off a.p (8 * r)).toNat ∧ UsizeAt m'.dmem (off a.it 8) (a.subs.length - r) ∧
    UsizeAt m'.dmem a.pn (a.n0 + r) ∧ UsizesAt m'.dmem q ((a.subs.take r).map (· % 2 ^ a.g))

/-- `next`'s return; it maps no byte of the hole. -/
def NextPost [Kraken.Labels] (rt : Runtime) (S : Nat) (σ : RtState) (a : NextArgs) (m m' : MachineData) : Prop :=
  m'.df = false ∧ HoleKept m m' ∧ ((a.subs = [] ∧ NextNone rt S σ a m m') ∨
    ∃ r σ' q, NextSome rt S σ a m m' r σ' q)

/-- **`next`'s contract**: a run may stop only at a failed allocation. -/
def NextSpec [Host] (rt : Runtime) (S : Nat) : Prop :=
  ∀ σ a, ProverX64V3Clmul.Runtime.SpecOrAbort (Kraken.label! nextLabel) (NextPre rt S σ a) (NextPost rt S σ a)

end

end ProverAsm.Commit.X64.RebuildNext
