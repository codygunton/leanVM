module

public import ProverAsm.Layout.X64.Build.S2End
public import ProverAsm.Layout.X64.Build.PastL
public import ProverAsm.Layout.X64.Build.Front

/-!
# `split_stack` (S2): the steps' kit (x86-64)

From `c339` on a cut of the build has the dispatch's regions `rsD` and more past them, each the memory of a block
handed out along the
fragment, or read-only. `AtP … A X g st` is the machine at such a cut `A` with the facts `X` of the ghosts, the
runtime's state and the memory;
all cuts have the start's ghosts, `g_powers`' words and `Past` (`PA`).

- `FreshB`, `Blk`, `Blks`: a block of some byte handed out along the fragment; apart from `g_powers`' buffer and
8-aligned; pairwise apart.
- `walkP`: the facts across a walk that writes the frame, `IN_TASK` and such blocks.
- `edgeP`: an edge between two cuts.
-/

namespace ProverAsm.Layout.X64.Build

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Commit.X64.Keep (FreshK)
open ProverX64V3Clmul.Prove.CpuProveExecution

set_option Elab.async false

@[expose] public section

/-! ## Blocks -/

/-- **Two distinct live blocks share no byte.** -/
theorem live_disj {σ : RtState} {d : DataMem} (hla : LiveApart σ d) {x y : BitVec 64 × Nat} (hx : x ∈ σ.live)
    (hy : y ∈ σ.live) (hne : x ≠ y) {q : BitVec 64} (h1 : InRange x.1 x.2 q) (h2 : InRange y.1 y.2 q) : False :=
  Fragment.not_apart (hla.2.2 _ hx).2.1 (hla.2.2 _ hy).2.1 h1 h2 (live_apart hla.2.1 _ hx _ hy hne)

/-- **A block's address 8-aligned** when it has 8 bytes or more, as the allocators hand them out. -/
abbrev Al8 (x : BitVec 64 × Nat) : Prop := 8 ≤ x.2 → x.1.toNat % 8 = 0

/-- **A block of some byte handed out along the fragment.** -/
def FreshB (σs σ : RtState) (m0 : MachineData) (x : BitVec 64 × Nat)
    (d : MachineData) : Prop := FreshK σs σ m0 x d ∧ 0 < x.2

/-- **A block handed out along the fragment** (`FreshB`), apart from `g_powers`' buffer `gb`, 8-aligned (`Al8`). -/
def Blk (σs : RtState) (m0 : MachineData) (gb : BitVec 64 × Nat) (x : BitVec 64 × Nat) (σ : RtState)
    (d : MachineData) : Prop :=
  FreshB σs σ m0 x d ∧ BlockApart x gb ∧ Al8 x

section
variable {σs σ σ' σ'' : RtState} {m0 d d' d'' : MachineData} {gb x : BitVec 64 × Nat} {L : List (BitVec 64 × Nat)}

end

/-! ## The facts of a cut -/

section
variable [Host]

/-- **The facts of a cut of S2**: the start's ghosts, the thread's block, `TOPOLOGY`'s counts, `.LCPI325_0`'s place;
`g_powers`' words; and at one
state of the runtime `Past`, `g_powers`' buffer's block and `X`. -/
def PA (X : (Nat → BitVec 64) → RtState → MachineData → Prop) (cold : Option Nat) (rt : Runtime) (S : Nat)
    (σs : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (a : BuildArgs) (k : Nat) (tb it : BitVec 64) (m0 : MachineData) (g : Nat → BitVec 64)
        (d : MachineData) : Prop :=
  (PB k it m0 g d ∧ g 23 = tb ∧ (g 84).toNat + (g 85).toNat = threadsOf cold T ∧ g 87 = addrOf ".LCPI325_0") ∧
      Done g d (nOf g) ∧
    ∃ σ, PastAt cold rt S σs T pool wp cell sc a it m0 σ d ∧ (g 26 = 0 ∨ FreshK σs σ m0 (g 22, 8 * (g 26).toNat) d) ∧
        X g σ d

variable {rt₀ rt : Runtime} {S : Nat} {σs σ σ' : RtState} {T : Nat} {cold : Option Nat} {pool wp cell : BitVec 64}
    {sc : Scratches} {a : BuildArgs} {k : Nat}
  {tb it : BitVec 64} {m0 d d' : MachineData} {g g' : Nat → BitVec 64} {X X' : (Nat → BitVec 64) → RtState →
      MachineData → Prop}

end

/-! ## Bytes -/

section
variable [Kraken.Labels] {rt₀ rt : Runtime} {S Sr : Nat} {σs σ σ' : RtState} {T : Nat} {cold : Option Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches}
  {a : BuildArgs} {m0 d d1 d2 : MachineData} {g : Nat → BitVec 64}

/-- **A byte that the fragment's own code writes in S2**: the frame's, `IN_TASK`'s, or in a block handed out along the
fragment. -/
def Wr (σs σ : RtState) (it : BitVec 64) (m0 : MachineData) (g : Nat → BitVec 64) (d : MachineData)
    (q : BitVec 64) : Prop :=
  Fragment.InFrag m0 2888 q ∨ InRange it 1 q ∨ ∃ b, Blk σs m0 (gbOf g) b σ d ∧ InRange b.1 b.2 q

end

/-! ## At a cut -/

section
variable [Host] {k : Nat} {rt₀ rt : Runtime} {S Sr : Nat} {σs : RtState} {T : Nat} {cold : Option Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches}
  {a : BuildArgs} {m0 : MachineData} {Out : BitVec 64 → Prop} {H : (Nat → BitVec 64) → BitVec 64 → Prop} {rel : Option
      (BitVec 64 → Prop)}
  {A B : Cut2} {P : (Nat → BitVec 64) → MachineData → Prop} {g : Nat → BitVec 64} {st st1 : MachineState} {S' : SState}
  {X X' : (Nat → BitVec 64) → RtState → MachineData → Prop}

/-- **A byte of the dispatch's regions** at a cut that has them first is one of the start's regions. -/
theorem rsD_mem (hA : At2 k m0 8 Out H A P g st rel) {rest : List (Nat × Nat)} (hAr : A.rs = rsD ++ rest)
    (hAl : A.labels = labs1)
    (hg : g 18 = startG (tb + addrOf inTaskDtpoffLabel) m0 18 ∧ g 19 = startG (tb + addrOf inTaskDtpoffLabel) m0 19 ∧
      g 56 = tb + addrOf inTaskDtpoffLabel)
    (h87 : g 87 = addrOf ".LCPI325_0") {r : Nat} (hr : r < rD) {b : BitVec 64} {n : Nat}
    (hrb : (A.envAt k g st.data).regions[r]? = some (b, n)) {i : Nat} (hi : i < n) :
    InRegions (keptRegions (tb + addrOf inTaskDtpoffLabel) m0) (b + BitVec.ofNat 64 i) := by
  have hrb' : (A.regions g)[r]? = some (b, n) := hrb
  by_cases h19 : r < 19
  · obtain ⟨x, hx, hin⟩ := s1_regionOf (rest := [(87, 16)] ++ rest) hA
      (by rw [hAr, rsD, List.append_assoc]) hAl hg h19 hrb' hi
    exact ⟨x, List.mem_append_left _ hx, hin⟩
  · obtain rfl : r = 19 := by have : rD = 20 := rfl; omega
    rw [Cut.regions_get, hAr] at hrb'
    have hrb' : some (g 87, 16) = some (b, n) := hrb'
    rw [h87] at hrb'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hrb')
    exact ⟨_, List.mem_append_right _ List.mem_cons_self, inR _ hi⟩

end

end

end ProverAsm.Layout.X64.Build
