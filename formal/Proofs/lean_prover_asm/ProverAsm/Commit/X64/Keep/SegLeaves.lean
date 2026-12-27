module

public import ProverAsm.Commit.X64.Absorb.CX
public import ProverAsm.Commit.X64.Absorb.AW
public import ProverAsm.Commit.X64.LeafHash.Outer
public import ProverAsm.Commit.X64.Keep.ClimbNodes
public import ProverAsm.Commit.X64.Keep.SegAbsorb
public import ProverAsm.Commit.X64.Keep.SegSwap
import all ProverAsm.Commit.X64.Absorb.CX
import all ProverAsm.Commit.X64.LeafHash.Outer

/-!
# The accesses of a block from its claim to `complete`'s first `lock xadd`

`absorb` has claimed its block and is at `Absorb.cS`. It hashes the block's rows, calls `complete`, and `complete` gets
to its first `lock xadd`. This file has the access sets of this run, and its last part confined to them (`step0In`).

The sets, for `absorb` entered at `m0` with `S` bytes of stack, a block of `n` rows from row `first`:

- `Absorb.blockWr`: the stack, and the block's digests at the level `cut` of the tree: `32 * (n >> cut)` bytes from
  `32 * (first >> cut)` in the nodes' buffer. In an uncut tree these are the block's `n` leaf digests. A cut tree has
  its leaf digests on the stack only.
- `Absorb.blockRd`: `blockWr`, the builder's header without its `OnceLock`, the rows, the tables, the GOT
  slots of `memset` and `memcpy`. `Absorb.leaf_sets`: they hold the accesses of `LeafHasher::hash`.
- `segWr`: the stack and the whole nodes' buffer, since `completeWr` holds the whole buffer. `blockWr_seg`: `blockWr` is
  in it.
- `segWrN`, `segRdN`: the sets of the run with any set of the nodes' bytes. `blockSet` is the least one here, the nodes
  of the block's climb.

The run:

- `into_to_xaddN`: from `complete`'s entry (`Absorb.IntoTree`) to a stop, to the return of `complete`, or to the
  `lock xadd` (`AtXadd`), within `segRdN` and `segWrN`. The run returns without a `lock xadd` only if the block's group
  is the whole level.
- `complete_counts`: a group that is not the whole level changes a counter in the model. So the machine's climb of a
  whole level, which changes none, is not the call's.

The run to `complete`'s entry is not in this file. `Keep/SegLeavesInto.lean` confines it for an uncut tree and
`Keep/SegCutTree.lean` for both.

`AtXadd` names the call's builder, the block's hashed builder, and the bytes that are as at `absorb`'s entry.
`Keep/HashedMem.lean` derives from it that memory at `complete`'s entry represents that builder.

Not here: the `lock xadd` itself and the model's state.
-/

namespace ProverAsm.Commit.X64.Absorb

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle ProverAsm.Commit.X64.Finish
open ProverX64V3Clmul.Commit.MerkleBuilderAbsorb
open ProverAsm.Bus.X64.Coarsen (df_leaf)
open ProverAsm.Statement (tableRegions)
open ProverAsm.Statement.Keccak (LeafHashPre LeafHashPost leafHashStack leafHashSym hashManyTables)
open LeanVM.Parameters

@[expose] public section

/-! ## The sets of the block's leaves -/

/-- **What `absorb`, entered at `m0`, writes from `cS` to its call of `complete`**: its stack and return address, and
the block's digests at the level `cut` of the tree. -/
def blockWr (S : Nat) (m0 : MachineData) (st : Builder) (np : BitVec 64) (first : Nat) (xs : List K)
    (q : BitVec 64) : Prop :=
  scratchRet m0 S q ∨ InRange (np + BitVec.ofNat 64 (32 * (first >>> st.cut)))
    (32 * ((rowsOf st.leaves.rowBytes xs).length >>> st.cut)) q

/-- **What it reads there**: what it writes, the builder's header without its `OnceLock`, the rows, the tables, and the
GOT slots of `memset` and `memcpy`. -/
def blockRd [Kraken.Labels] (S : Nat) (m0 : MachineData) (st : Builder) (np : BitVec 64) (first : Nat) (xs : List K)
    (q : BitVec 64) : Prop :=
  blockWr S m0 st np first xs q ∨ headO (reg m0 .rdi) q ∨ InRange (reg m0 .rdx) (8 * xs.length) q ∨
    (∃ t ∈ tableRegions absorbTables, InRange t.1 t.2 q) ∨ InRange (gotAddr "memset") 8 q ∨
    InRange (gotAddr "memcpy") 8 q

/-- **The arguments of the uncut tree's call of `LeafHasher::hash`**, entered at `m`: the hasher (the builder), the
rows, the block's leaves in the nodes' buffer, their count. -/
def LeafArgs (m0 : MachineData) (st : Builder) (np : BitVec 64) (first : Nat) (xs : List K) (m : MachineData) : Prop :=
  rspOf m = rspOf m0 - BitVec.ofNat 64 fsz ∧ reg m .rdi = reg m0 .rdi ∧ reg m .rsi = reg m0 .rdx ∧
    (reg m .rdx).toNat = 8 * xs.length ∧ reg m .rcx = np + BitVec.ofNat 64 (32 * first) ∧
    (reg m .r8).toNat = (rowsOf st.leaves.rowBytes xs).length

section
variable [Kraken.Labels] {rt : Runtime} {S : Nat} {σ0 : RtState} {st : Builder} {np : BitVec 64} {first : Nat}
  {xs : List K} {m0 : MachineData}

/-- `absorb`'s own reads are among the block's. -/
theorem leadRd_block {q : BitVec 64} (hq : leadRdO S m0 q) : blockRd S m0 st np first xs q := by
  rcases hq with hq | hq | hq
  · exact .inl (.inl hq)
  · exact .inr (.inl hq)
  · exact .inr (.inr (.inr (.inr (.inr hq))))

/-- **The accesses of `LeafHasher::hash` are the block's**, called by `absorb` in an uncut tree. -/
theorem leaf_sets (hrt : RtPre rt S σ0 m0) {Sl : Nat} (hSl : leafHashStack Sl + fsz ≤ S) (hcut : st.cut = 0)
    {m : MachineData} (ha : LeafArgs m0 st np first xs m) :
    (∀ q, LeafHash.leafHashWr Sl m q → blockWr S m0 st np first xs q) ∧
      ∀ q, LeafHash.leafHashRd Sl m q → blockRd S m0 st np first xs q := by
  obtain ⟨hrsp, hrdi, hrsi, hrdx, hrcx, hr8⟩ := ha
  have hW : ∀ q, LeafHash.leafHashWr Sl m q → blockWr S m0 st np first xs q := fun q hq ↦ by
    rcases hq with hq | hq
    · exact .inl (callee_stack hrt hSl hrsp hq).1
    · refine .inr ?_
      rw [hrcx, hr8] at hq
      rwa [hcut, Nat.shiftRight_zero, Nat.shiftRight_zero]
  refine ⟨hW, fun q hq ↦ ?_⟩
  rcases hq with hq | hq | hq | ⟨t, ht, hq⟩ | hq | hq
  · exact .inl (hW q hq)
  · rw [hrdi] at hq
    exact .inr (.inl (headO_low hq (by decide)))
  · rw [hrsi, hrdx] at hq
    exact .inr (.inr (.inl hq))
  · exact .inr (.inr (.inr (.inl ⟨t, List.mem_cons_of_mem _ ht, hq⟩)))
  · exact .inr (.inr (.inr (.inr (.inl hq))))
  · exact .inr (.inr (.inr (.inr (.inr hq))))

end

/-! ## The run through the uncut tree's leaves -/

section
variable [Host] {k : Nat} {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder}
  {np up : BitVec 64} {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool}
  {first : Nat} {xs : List K} {m0 : MachineData}

/-- **`LeafHasher::hash`'s confined contract as a call of a caller's run** within `Rd` and `Wr`, which hold its
accesses. -/
theorem leafHash_specR {rt' : Runtime} {Rd Wr : BitVec 64 → Prop} {Sl : Nat} (h : LeafHash.LeafHashSpecIn Sl)
    (hb : rt'.budget ≤ Sl) :
    SpecR (step0In Host.exe rt' Rd Wr) (Kraken.label! leafHashSym)
      (fun m ↦ LeafHashPre Sl m ∧ (∀ q, LeafHash.leafHashRd Sl m q → Rd q) ∧ ∀ q, LeafHash.leafHashWr Sl m q → Wr q)
      (LeafHashPost Sl) :=
  fun m ⟨hpre, hRd, hWr⟩ ↦
    Eventually.of_imp (fun _ _ h ↦ ProverAsm.Keccak.X64.step0In_mono hRd hWr h) (h rt' hb m hpre)

end

end

end ProverAsm.Commit.X64.Absorb

namespace ProverAsm.Commit.X64.Keep

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Statement.Keccak
open ProverAsm.Keccak.X64 (HashManySpecIn)
open ProverAsm.Model.Merkle ProverAsm.Contract.Commit.Merkle
open ProverAsm.Commit.X64.Absorb (AbsorbPreW blockRd blockWr)
open LeanVM.Parameters

@[expose] public section

/-! ## The sets up to the `lock xadd` -/

/-- **What `absorb`, entered at `m0`, writes from `cS` to `complete`'s first `lock xadd`**: its stack and return
address, and the nodes' buffer. -/
def segWr (S : Nat) (m0 : MachineData) (st : Builder) (np : BitVec 64) (q : BitVec 64) : Prop :=
  scratchRet m0 S q ∨ InRange np (32 * ((2 * st.numLeaves) >>> st.cut - 1)) q

/-- `segWr` with any set `Nd` of the nodes' bytes in place of the whole buffer. -/
def segWrN (S : Nat) (m0 : MachineData) (Nd : BitVec 64 → Prop) (q : BitVec 64) : Prop :=
  scratchRet m0 S q ∨ Nd q

/-- **What the run reads**, `Nd` the set of the nodes' bytes: `segWrN`, `blockRd` and the outer box of the counters. -/
def segRdN [Kraken.Labels] (S : Nat) (m0 : MachineData) (st : Builder) (np up : BitVec 64) (ups : List (BitVec 64))
    (first : Nat) (xs : List K) (Nd : BitVec 64 → Prop) (q : BitVec 64) : Prop :=
  segWrN S m0 Nd q ∨ InRange up (16 * ups.length) q ∨ blockRd S m0 st np first xs q

/-- **The nodes of the climb of the block `xs`** from row `first` (`climbSet`): its nodes at the cut and their
ancestors, up to the block's first `lock xadd`. -/
abbrev blockSet (st : Builder) (np : BitVec 64) (first : Nat) (xs : List K) : BitVec 64 → Prop :=
  climbSet np st.numLeaves st.cut st.cut (first >>> st.cut) ((rowsOf st.leaves.rowBytes xs).length >>> st.cut)

/-- The block's digests are nodes of its climb. -/
theorem blockWr_segN [Kraken.Labels] {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
    {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}
    {m0 : MachineData} (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) {g : Nat → BitVec 64}
    (hsh : Absorb.Shape st xs g) (hbl : Absorb.Block st first g) {Nd : BitVec 64 → Prop}
    (hNd : ∀ q, blockSet st np first xs q → Nd q) {q : BitVec 64} (hq : blockWr S m0 st np first xs q) :
    segWrN S m0 Nd q := by
  rcases hq with hq | hq
  · exact .inl hq
  obtain ⟨-, -, hle⟩ := Absorb.cut_args h hsh hbl
  rw [← Absorb.rows_length hsh] at hle
  obtain ⟨-, ⟨e, hN, -⟩, -⟩ := Absorb.apre_b h
  refine .inr (hNd q (climbSet_range (t := 0) hN (Nat.le_refl _) hle (Nat.zero_le _) ?_))
  rw [Nat.add_zero, Nat.sub_self, Nat.zero_add, Nat.shiftRight_zero, Nat.shiftRight_zero]
  exact hq

/-- **The block's digests are in the nodes' buffer.** -/
theorem blockWr_seg [Kraken.Labels] {rt : Runtime} {S lanes : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
    {ups : List (BitVec 64)} {fp : Option (BitVec 64 × Nat)} {done : Nat → Bool} {first : Nat} {xs : List K}
    {m0 : MachineData} (h : AbsorbPreW rt S lanes σ0 st np up ups fp done first xs m0) {g : Nat → BitVec 64}
    (hsh : Absorb.Shape st xs g) (hbl : Absorb.Block st first g) {q : BitVec 64}
    (hq : blockWr S m0 st np first xs q) : segWr S m0 st np q := by
  rcases hq with hq | hq
  · exact .inl hq
  refine .inr ?_
  rw [Absorb.rows_length hsh] at hq
  obtain ⟨-, -, hle⟩ := Absorb.cut_args h hsh hbl
  obtain ⟨-, ⟨e, hN, -⟩, hcut, -, -, -, -, -, -, -, hnw, -⟩ := Absorb.apre_b h
  rw [hN, Nat.log2_two_pow] at hcut
  have h1 : (2 * st.numLeaves) >>> st.cut = 2 * (st.numLeaves >>> st.cut) := by
    rw [hN, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.mul_div_assoc _ (Nat.pow_dvd_pow 2 hcut)]
  have h2 : 0 < st.numLeaves >>> st.cut := by
    rw [hN, Nat.shiftRight_eq_div_pow, Nat.pow_div hcut (by decide)]; exact Nat.two_pow_pos _
  refine InRange.of_off hnw ?_ hq
  rw [h1]
  generalize st.numLeaves >>> st.cut = w at hle h2 ⊢
  generalize first >>> st.cut = a at hle ⊢
  generalize (g 20).toNat >>> st.cut = b at hle ⊢
  omega

/-! ## From `complete`'s entry -/

/-- **The call `c` of `complete` is at its first `lock xadd`**: `complete` is placed at `kq`, with `Sc` bytes of stack
and `hash_many_from_state_uninit`'s `S0`, called from `absorb`, which was entered at `m0` for the block `xs` from row
`first` of the builder `st`. -/
structure XaddCall [Host] (kq Sc S0 : Nat) (m0 : MachineData) (st : Builder) (np up : BitVec 64)
    (ups : List (BitVec 64)) (first : Nat) (xs : List K) (Ret : MachineState → Prop) (c : Complete.Call)
    (s : MachineState) : Prop where
  stack_eq : c.S = Sc
  hashStack_eq : c.S0 = S0
  /-- The call's builder is the block's hashed builder. -/
  st_eq : c.st = Absorb.hashedSt st first xs
  /-- The call's group is the block's nodes of the cut. -/
  level_eq : c.level = st.cut
  first_eq : c.first = first >>> st.cut
  n_eq : c.n = (rowsOf st.leaves.rowBytes xs).length >>> st.cut
  /-- The builder is pinned to the one at the entry. -/
  pin_eq : c.pin = (· = c.st)
  p_eq : c.p = reg m0 .rdi
  np_eq : c.np = np
  up_eq : c.up = up
  ups_eq : c.ups = ups
  /-- The callee's stack is below `absorb`'s frame. -/
  rsp_eq : rspOf c.m0 = rspOf m0 - BitVec.ofNat 64 Absorb.fsz
  /-- At the call's entry, a byte of the nodes or the counters that the hashed builder does not write is as at `m0`. -/
  keep : ∀ a, Absorb.Xn m0 st np up ups a →
    ¬BuilderWrites (reg m0 .rdi) np up ups (Absorb.hashedSt st first xs) a → c.m0.dmem.get? a = m0.dmem.get? a
  pre : Complete.PreC c
  /-- Every return in the call's contract goes on in `Ret`. -/
  ret : ∀ s2, c.Done s2 → Ret s2
  /-- The group's ghosts `20`, `21`, `22` are the call's `n`, `level` and `first`. -/
  at_xadd : ∃ g', At2 kq c.m0 Complete.fsz c.Out c.Hx Complete.cX c.PX g' s ∧
    (g' 20).toNat = c.n ∧ (g' 21).toNat = c.level ∧ (g' 22).toNat = c.first

/-- **At `complete`'s first `lock xadd`**, in some call of `complete` from `absorb` (`XaddCall`). -/
def AtXadd [Host] (kq Sc S0 : Nat) (m0 : MachineData) (st : Builder) (np up : BitVec 64) (ups : List (BitVec 64))
    (first : Nat) (xs : List K) (Ret : MachineState → Prop) (s : MachineState) : Prop :=
  ∃ c : Complete.Call, XaddCall kq Sc S0 m0 st np up ups first xs Ret c s

/-! ## A group that is not the whole level is counted -/

/-- **An arrival changes its unit's counter**, and what `complete` does after it does not change that counter again: on
the unit's last arrival it climbs from the unit's level, and counts only above it (`complete_units`). -/
theorem arrive_counts {st : Builder} (hl : st.lanes = 4) {fuel L u F m : Nat} (hm : 0 < m) :
    (if st.units L u + m = min unitNodes (st.width L) then
        Builder.complete LeanVM.Semantics.keccakF1600 fuel
          { st with units := fun l w ↦ if l = L ∧ w = u then st.units L u + m else st.units l w } L F
          (min unitNodes (st.width L))
      else { st with units := fun l w ↦ if l = L ∧ w = u then st.units L u + m else st.units l w }).units L u ≠
        st.units L u := by
  have h2 : (fun l w ↦ if l = L ∧ w = u then st.units L u + m else st.units l w) L u = st.units L u + m :=
    ite_eq_left ⟨rfl, rfl⟩
  by_cases hc : st.units L u + m = min unitNodes (st.width L)
  · rw [ite_eq_left hc, Builder.complete_units fuel _ L F (min unitNodes (st.width L)) L ?_]
    · intro he
      have h3 : st.units L u + m = st.units L u := h2.symm.trans he
      omega
    · by_cases hw : min unitNodes (st.width L) = st.width L
      · exact .inr hw
      · have hu : min unitNodes (st.width L) = 1024 := by
          have : unitNodes = 1024 := rfl
          omega
        have h8 : Builder.climbHeight 4 1024 = 8 := by
          unfold Builder.climbHeight
          rw [show max (1024 / 4) 1 = 2 ^ 8 from rfl, Nat.log2_two_pow]
        refine .inl ?_
        show L < L + Builder.climbHeight st.lanes (min unitNodes (st.width L))
        rw [hl, hu, h8]
        omega
  · rw [ite_eq_right hc]
    intro he
    have h3 : st.units L u + m = st.units L u := h2.symm.trans he
    omega

/-- **`complete` of a group that is not the whole level changes a counter.** -/
theorem complete_counts {st : Builder} (hl : st.lanes = 4) {fuel L F n : Nat} (hw : n ≠ st.width L)
    (hn : 0 < n >>> Nat.log2 (max (n / st.lanes) 1)) :
    (Builder.complete LeanVM.Semantics.keccakF1600 (fuel + 1) st L F n).units ≠ st.units := by
  intro he
  have hc := Builder.climb_with (π := LeanVM.Semantics.keccakF1600) st L F n (Nat.log2 (max (n / st.lanes) 1))
  have hl1 : (st.climb LeanVM.Semantics.keccakF1600 L F n (Nat.log2 (max (n / st.lanes) 1))).lanes = 4 :=
    (congrArg Builder.lanes hc).trans hl
  have hu1 : (st.climb LeanVM.Semantics.keccakF1600 L F n (Nat.log2 (max (n / st.lanes) 1))).units = st.units :=
    (congrArg Builder.units hc :)
  rw [Builder.complete, ite_eq_right hw] at he
  have h1 := arrive_counts hl1 (fuel := fuel) (L := L + Nat.log2 (max (n / st.lanes) 1))
    (u := (F >>> Nat.log2 (max (n / st.lanes) 1)) / min unitNodes
      ((st.climb LeanVM.Semantics.keccakF1600 L F n (Nat.log2 (max (n / st.lanes) 1))).width
        (L + Nat.log2 (max (n / st.lanes) 1))))
    (F := F >>> Nat.log2 (max (n / st.lanes) 1) - F >>> Nat.log2 (max (n / st.lanes) 1) % min unitNodes
      ((st.climb LeanVM.Semantics.keccakF1600 L F n (Nat.log2 (max (n / st.lanes) 1))).width
        (L + Nat.log2 (max (n / st.lanes) 1)))) hn
  exact h1 ((congrFun (congrFun he _) _).trans (congrFun (congrFun hu1 _) _).symm)

section
variable [Host] {rt rt' : Runtime} {S : Nat} {σ0 : RtState} {st : Builder} {np up : BitVec 64}
  {ups : List (BitVec 64)} {first : Nat} {xs : List K} {m0 : MachineData} {Rd Wr : BitVec 64 → Prop}

/-- **From `complete`'s entry to its first `lock xadd`, confined**: each step within `Rd` and `Wr`, which hold
`segRdN` and `segWrN`, the machine gets to a stop, to a return of `complete` (`Ret`), or to the `lock xadd`, which it
has not run. It returns without a `lock xadd` only if the block's nodes of the cut are the whole level. `complete`'s
cut for the climb of a whole level names no group (`Call.P2`), so this is a proof in the model: that climb changes no
counter, and the call's result has a changed one if the group is not the level (`complete_counts`).
`HashMany.hash_many_specIn` gives `hHM`. The sets have any set `Nd` of the nodes' bytes that holds the nodes of the
block's climb (`blockSet`). -/
theorem into_to_xaddN {Nd : BitVec 64 → Prop} {kq : Nat}
    (hpq : NativeRustcX64.Placed ProverX64V3Clmul.Commit.MerkleBuilderComplete.code kq)
    (hrt : RtPre rt S σ0 m0) {Sc S0 : Nat} (hSc : Sc + Absorb.fsz ≤ S) (hb : rt'.budget ≤ S0)
    (hHM : HashManySpecIn S0) (hS0 : Complete.fsz + hashManyStack S0 ≤ Sc)
    (hNd : ∀ q, blockSet st np first xs q → Nd q)
    (hRd : ∀ q, segRdN S m0 st np up ups first xs Nd q → Rd q) (hWr : ∀ q, segWrN S m0 Nd q → Wr q)
    {Ret : MachineState → Prop} {s : MachineState} (hs : Absorb.IntoTree Sc 4 m0 st np up ups first xs Ret s) :
    Eventually (step0In Host.exe rt' Rd Wr) (fun s ↦ AtStop s ∨
      (Ret s ∧ (rowsOf st.leaves.rowBytes xs).length >>> st.cut = st.numLeaves >>> st.cut) ∨
      AtXadd kq Sc S0 m0 st np up ups first xs Ret s) s := by
  obtain ⟨m, pc⟩ := s
  obtain ⟨hpc, hrsp, hrdi, hkeep, fp1, hP, hK⟩ := hs
  replace hpc : pc = Kraken.label! completeLabel := hpc
  let c : Complete.Call := ⟨Sc, S0, m, Absorb.hashedSt st first xs, np, up, ups, fp1, st.cut, first >>> st.cut,
    (rowsOf st.leaves.rowBytes xs).length >>> st.cut, (· = Absorb.hashedSt st first xs)⟩
  have hp : Complete.Pre c := Complete.Pre.of hP hS0 rfl
  -- the accesses of `complete`
  have hW : ∀ q, Complete.nodeWr c Nd q → segWrN S m0 Nd q := fun q hq ↦ by
    rcases hq with hq | hq
    · exact .inl (Finish.callee_stack hrt hSc hrsp hq).1
    · exact .inr hq
  have hR : ∀ q, Complete.nodeRd c Nd q → Rd q := fun q hq ↦ hRd q (by
    rcases hq with hq | hq | hq | hq | hq
    · exact .inl (hW q hq)
    · replace hq : InRange (reg m .rdi) 288 q := hq
      rw [hrdi] at hq
      exact .inr (.inr (.inr (.inl (Absorb.headO_low hq (Nat.le_refl _)))))
    · exact .inr (.inl hq)
    · exact .inr (.inr (.inr (.inr (.inr (.inl hq)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr hq)))))))
  have hW' : ∀ q, Complete.nodeWr c Nd q → Wr q := fun q hq ↦ hWr q (hW q hq)
  have hHMN : Complete.HashManyN c Nd (step0In Host.exe rt' Rd Wr) :=
    HashManySpecIn.toN hR hW' hb (show HashManySpecIn c.S0 from hHM)
  -- the nodes of the one climb
  obtain ⟨-, hin, hn0⟩ := hp.level_le
  have hset : ∀ H, H ≤ (if c.n = c.N >>> c.level then Nat.log2 c.n else Builder.climbHeight 4 c.n) →
      ∀ q, c.groupNd c.level c.first c.n H q → Nd q := fun H hH q hq ↦ by
    obtain ⟨e, hN, -⟩ := hp.toPreC.shape
    have h1 := climbSet_of hN hp.cutLe hin hH hq
    refine hNd q ?_
    show climbSet np st.numLeaves st.cut st.cut (first >>> st.cut) ((rowsOf st.leaves.rowBytes xs).length >>> st.cut) q
    have h1 : climbSet np (Absorb.hashedSt st first xs).numLeaves (Absorb.hashedSt st first xs).cut st.cut
      (first >>> st.cut) ((rowsOf st.leaves.rowBytes xs).length >>> st.cut) q := h1
    rwa [Absorb.hashedSt_numLeaves, Absorb.hashedSt_cut] at h1
  have hl : Kraken.label! completeLabel = Host.addrOf (kq + 0) := hpq.label (j := 0) rfl
  have hdone : ∀ s2, c.Done s2 → Ret s2 := fun s2 h ↦ hK s2 h.1 h.2.1 h.2.2.1
  rw [hpc, hl, Nat.add_zero]
  refine (Complete.entry_stepN (Complete.lift_step0InN hR hW') hpq hp).bindR fun s hs ↦ ?_
  rcases hs with ⟨g, hA, e20, e21, e22⟩ | ⟨g, hA, e20, e21⟩
  · -- a group below the whole level: no return before the `lock xadd`
    refine (to_xaddN (Complete.lift_step0InN hR hW') hpq hp.toPreC hHMN (j := 0) (by decide) hA
      (fun _ _ _ hK _ q hq ↦ hset _ (climbHeight_set hn0) q (by
        obtain ⟨k20, k21, -, k22⟩ := hK
        rwa [k20, k21, k22, e20, e21, e22] at hq)) fun _ _ _ _ h6 ↦ absurd h6 (by decide)).monoR fun s h ↦ ?_
    rcases h with ⟨h6, -⟩ | h | ⟨g', hX, -, h20, h21, -, h22⟩
    · exact absurd h6 (by decide)
    · exact .inl h
    · exact .inr (.inr ⟨c, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hrdi, rfl, rfl, rfl, hrsp, hkeep, hp.toPreC, hdone,
        g', hX, by rw [h20]; exact e20, by rw [h21]; exact e21, by rw [h22]; exact e22⟩)
  · -- the climb of a whole level: the call's group is that level
    have hwh : c.n = c.st.width c.level := Classical.byContradiction fun hne ↦ by
      obtain ⟨-, -, stc, -, -, hcl, -, -, -, -, hps⟩ := hA.p
      have hps : stc = c.st := hps
      rw [hps] at hcl
      have hlan : c.st.lanes = 4 := (hp.toPreC.shape.choose_spec).2.2.2
      have hpos : 0 < c.n >>> Nat.log2 (max (c.n / c.st.lanes) 1) := by
        obtain ⟨kk, hk⟩ := hp.pow
        have hle : Nat.log2 (max (c.n / c.st.lanes) 1) ≤ kk := by
          have h1 : Builder.climbHeight 4 c.n ≤ Nat.log2 c.n ∨ c.n = 0 := Complete.climbHeight_le c.n
          rw [hlan]
          rcases h1 with h1 | h1
          · have e : Nat.log2 c.n = kk := by rw [hk, Nat.log2_two_pow]
            exact Nat.le_trans h1 (Nat.le_of_eq e)
          · have := Nat.two_pow_pos kk
            omega
        rw [Nat.shiftRight_eq_div_pow]
        refine Nat.div_pos ?_ (Nat.two_pow_pos _)
        exact Nat.le_trans (Nat.pow_le_pow_right (by decide) hle) (Nat.le_of_eq hk.symm)
      refine complete_counts (st := c.st) hlan (fuel := 63) (L := c.level) (F := c.first) (n := c.n) hne hpos ?_
      have h1 : c.target.units = c.st.units := by
        rw [← hcl]
        rw [Builder.climb_with (π := LeanVM.Semantics.keccakF1600)]
      exact h1
    refine (to_xaddN (Complete.lift_step0InN hR hW') hpq hp.toPreC hHMN (j := 6) (by decide) hA
      (fun _ _ _ _ h4 ↦ absurd h4 (by decide)) fun _ _ _ hK _ q hq ↦ by
        have hwh' : c.n = c.N >>> c.level := hwh
        have h0 : c.first + c.n ≤ c.n := Nat.le_trans hin (Nat.le_of_eq hwh'.symm)
        have hf0 : c.first = 0 := by omega
        refine hset _ (Nat.le_of_eq (ite_eq_left hwh').symm) q ?_
        obtain ⟨k20, k21, -, -⟩ := hK
        rw [k20, k21, e20, e21] at hq
        rw [hf0]
        exact hq).monoR fun s h ↦ ?_
    rcases h with ⟨-, h⟩ | h | ⟨-, -, h4, -⟩
    · exact .inr (.inl ⟨hdone s h,
        hwh.trans (congrArg (· >>> st.cut) (Absorb.hashedSt_numLeaves st first xs))⟩)
    · exact .inl h
    · exact absurd h4 (by decide)

end

end

#guard_axioms Absorb.leaf_sets
#guard_axioms blockWr_seg
#guard_axioms complete_counts
#guard_axioms blockWr_segN
#guard_axioms into_to_xaddN

end ProverAsm.Commit.X64.Keep
