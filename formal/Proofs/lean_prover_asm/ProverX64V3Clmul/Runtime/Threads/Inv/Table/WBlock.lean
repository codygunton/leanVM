import ProverX64V3Clmul.Runtime.Threads.Inv.Table.WSym
import ProverAsm.Runtime.LibcWitness.Pool

/-!
# A block's place facts from its symbolic run: the generic block (W's loop)

A **block** (`Blk`) is a run of the loop's directives entered at one instruction `e` (its place's facts are the
loop's table, `lk`/`PlaceFact`, of kind `kind`), its places `e < j ≤ last` read through the run, its steps
`e ≤ J < stop`. At a place `j` the fact is **the symbolic executor's state after the block's first directives** from
the entry (`BFact`): registers and flags are terms over the entry's registers and the loads it kept of two regions,
the loop frame (region 0, private: `SmAg`; the block may store to it) and the array's pointer and length (region 1,
read-only: `RoAg`), over the entry's memory; the frame bytes it stored are the run's writes; the branches taken on the
way are its path conditions. The facts at `j + 1` follow from those at `j` by the executor alone (`bcore`).

Tables (`decide +kernel`, `blk_ok`): each step goes to the next place's state, keeps the entry's footprint
(`keep0`), stores only to frame bytes no fact reads (`unwr`), and each edge out of the block goes to a place whose
facts are the entry's (the same kind, a weaker one) or that a store establishes (`[rsp+64] := R13`, `FrR`), or is
ruled out by a named fact (`NF`, proved once: `nf_true`). `x64ClsB` reads the blocks' places through `BF`;
**`ev_blk`**: `Classified.ev` at every step of every block.

Named premises: `ev_load63`'s `hnl`; the layout's: the threads' regions apart (`LayoutApart`), a loop frame not
wrapping and off the array's pointer and length (`hstk`), those mapped at `S0` (`hm0`), a thread's private bytes off
the tracked ones (`hpt`).
-/

namespace ProverAsm.Threads.Inv

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Threads ProverAsm.Threads.X64
  ProverX64V3Clmul.Pool ProverX64V3Clmul.DispKit
open Gen (Ph)

/-! ## The blocks -/

/-- A named fact a block rules a branch out by, of its entry. -/
inductive NF where
  /-- The worker's number `[rsp+8]` is below the array's length (`LoopOk`). -/
  | below
  /-- The frame byte `[rsp+24]` is zero (the park's futex path from its stage 2, `ParkFact`). -/
  | f24
  /-- R12 is not below 2 (`idleC`: R12 the record's `+16`, above 2 by `LoopOk`). -/
  | nlt2
  /-- R12 is not 2 (likewise). -/
  | ne2
  deriving DecidableEq

/-- The fact's condition over the block's regions. -/
def NF.sb : NF → SBool
  | .below => .cmp .ult .W64 (.load 0 8 8) (.load 1 8 8)
  | .f24 => .cmp .eq .W8 (.load 0 24 1) (.lit 0)
  | .nlt2 => .not (.cmp .ult .W64 (.reg .r12) (.lit 2))
  | .ne2 => .not (.cmp .eq .W64 (.reg .r12) (.lit 2))

/-- The entry kinds whose facts give the fact. -/
def NF.on : NF → LK → Bool
  | .below, _ => true
  | .f24, .park k => 2 ≤ k
  | .nlt2, .idleC | .ne2, .idleC => true
  | _, _ => false

/-- The condition is false by one of the facts: it is one's negation, or one is its negation. -/
def off1 (fs : List NF) (c : SBool) : Bool := fs.any fun f ↦ c == .not f.sb || f.sb == .not c

/-- **A branch's condition ruled out by named facts**: false by one, or a disjunction of two such. -/
def offBy (fs : List NF) : SBool → Bool
  | .or a b => off1 fs a && off1 fs b
  | c => off1 fs c

/-- **A block**: its entry instruction `e` (the facts of kind `kind`), its places `e < j ≤ last`, its steps
`e ≤ J < stop`, the named facts its branches may be ruled out by. -/
structure Blk where
  e : Nat
  last : Nat
  stop : Nat
  kind : LK
  facts : List NF
  deriving DecidableEq

/-- The entry: the loop frame (region 0, at RSP, writable) and the array's pointer and length (region 1, R14 + 576,
read-only). -/
def bS0 : SState := initRo [1] [72, 16] [(.rsp, .ptr 0 0), (.r14, .ptr 1 (-576))]

/-- The run from `e`: the state and path conditions after `n` directives. -/
def bRun (e : Nat) : Nat → Option (SState × List (SBool × Bool))
  | 0 => some (bS0, [])
  | n + 1 => (bRun e n).bind fun (S, cs) ↦ match opAt wCode (e + n) S with
    | some (S', .fall) => some (S', cs)
    | some (S', .cond c _) => some (S', cs ++ [(c, false)])
    | _ => none

/-- The state at place `j` of the block. -/
def bS (b : Blk) (j : Nat) : SState := ((bRun b.e (j - b.e)).map (·.1)).getD bS0
/-- The path conditions at place `j`. -/
def bC (b : Blk) (j : Nat) : List (SBool × Bool) := ((bRun b.e (j - b.e)).map (·.2)).getD []

/-- The registers and flags the facts of kind `K` read, as at the entry. -/
def keep0 (K : LK) (S : SState) : Bool :=
  K.regs.all (fun r ↦ S.reg r == bS0.reg r) && K.fls.all (fun f ↦ f.of S == f.of bS0)

/-- The frame words a place's facts read besides `LoopOk`'s and `LoopTh`'s (8, 16, 56): `[rsp+64]` (`FrR`, the
park's remembered generation), `[rsp+24]` and `[rsp+0]` on the park's futex path. -/
def LK.fro : LK → List Nat
  | .idleR | .idleGR | .idleC | .idleC2 | .idleH | .idleRZ | .idleZ => [64]
  | .park k => [64] ++ (if 2 ≤ k then [24] else []) ++ (if 6 ≤ k then [0] else [])
  | _ => []

/-- The class of the remembered generation's reading (`loopRem`): R13, the frame word, R12 or R13 by the load, R12;
`0` for none. -/
def LK.remC : LK → Nat
  | .idle | .idleR | .idleC | .idleC2 | .idleH | .idleRZ | .stopIS => 1
  | .park _ | .idleZ => 2
  | .idleG | .idleGR => 3
  | .idle12 | .gated | .gatedS | .gatedA | .gatedJ | .gatedT | .take | .exit => 4
  | _ => 0

/-- No write of `S` covers a byte of the frame words at the offsets `os`. -/
def unwr (S : SState) (os : List Nat) : Bool :=
  os.all fun o ↦ (List.range 8).all fun j ↦ (findWrite 0 (o + j) S.mem).isNone

/-- The store of R13 to `[rsp+64]` (57): the frame word's 8 bytes R13's. -/
def frEst (S : SState) : Bool := (List.range 8).all fun j ↦ findWrite 0 (64 + j) S.mem == some (.reg .r13, j)

/-- The registers `rs` as at the entry. -/
def keepR (rs : List Reg64) (S : SState) : Bool := rs.all fun r ↦ S.reg r == bS0.reg r

/-- The registers `LoopOk` reads besides R12 and R13. -/
def baseR : List Reg64 := [.r14, .r15, .rbx, .rbp, .rsp]

/-- The futex arguments at the park's `syscall` (173): R8 `0` by the frame byte `[rsp+24]` (`cmovnz` at 165), RDI
202, RSI R13, RDX 137, the 4 bytes at RSP all ones (166). -/
def parkEst (S : SState) : Bool :=
  S.reg .r8 == some (.ite (.not NF.f24.sb) (.reg .r15) (.lit 0)) && S.reg .rdi == some (.lit 202) &&
    S.reg .rsi == some (.reg .r13) && S.reg .rdx == some (.lit 137) &&
    (List.range 4).all fun j ↦ findWrite 0 j S.mem == some (.lit 4294967295, j)

/-- **An exit that establishes the facts of the place it goes to**, from a block of kind `K` (its state `S'`, its
path conditions `cs`) to a place of kind `K'`. -/
inductive XR where
  /-- `idle` → `idleR`: `[rsp+64] := R13` (57). -/
  | frR
  /-- `idleC2` → `idleH`: `R12 := R12 - 16`, the record (85). -/
  | recd
  /-- `park 0` → `park 1`: `R13 := R12 + 40`, the parker word (148). -/
  | pw
  /-- `park 2` → `park 9`: the futex arguments (163-172, `parkEst`). -/
  | park9
  /-- `idle12` → `idle`: `R13 := R12` (190, 206). -/
  | r13
  /-- `gated` → `gatedJ`: RAX not closed (SF, its sign, clear on the path: 198-199), `RCX := RAX + 1` (200). -/
  | join
  /-- `gated` → `idle12` (no fact): the entry word closed (199 to 190), the phase `idle`. -/
  | toIdle
  /-- `idleZ` → `idleRZ`: `R13 := [rsp+64]`, `FrR` (90). -/
  | frLd
  /-- `park 1` → `park 2`: `[rsp+24] := 0` (157). -/
  | z24
  deriving DecidableEq

/-- The rule's check. -/
def XR.ok : XR → LK → SState → List (SBool × Bool) → LK → Bool
  | .frR, K, S', _, K' => K == .idle && K' == .idleR && keep0 .idle S' && frEst S'
  | .recd, K, S', _, K' => K == .idleC2 && K' == .idleH && keepR [.r13] S' && unwr S' [64] &&
      S'.reg .r12 == some (.bin .add .W64 (.lit 18446744073709551600) (.reg .r12))
  | .pw, K, S', _, K' => K == .park 0 && K' == .park 1 && keepR [.r12] S' && unwr S' [64] &&
      S'.reg .r13 == some (.bin .add .W64 (.reg .r12) (.lit 40))
  | .park9, K, S', _, K' => K == .park 2 && K' == .park 9 && keep0 (.park 2) S' && unwr S' [64, 24] && parkEst S'
  | .r13, K, S', _, K' => K == .idle12 && K' == .idle && S'.reg .r13 == some (.reg .r12)
  | .join, K, S', cs, K' => K == .gated && K' == .gatedJ && keepR [.r12, .rax] S' &&
      S'.reg .rcx == some (.bin .add .W64 (.reg .rax) (.lit 1)) &&
      cs.contains (.msb .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)), false)
  | .toIdle, K, S', _, K' => K == .gated && K' == .idle12 && keepR [.r12] S'
  | .frLd, K, S', _, K' => K == .idleZ && K' == .idleRZ && S'.reg .r13 == some (.load 0 64 8) &&
      S'.flags.zf == some .flagZF && unwr S' [64]
  | .z24, K, S', _, K' => K == .park 1 && K' == .park 2 && keepR [.r12, .r13] S' && unwr S' [64] &&
      (List.range 8).all fun j ↦ findWrite 0 (24 + j) S'.mem == some (.lit 0, j)

/-- The rules. -/
def XR.all : List XR := [.frR, .recd, .pw, .park9, .r13, .join, .toIdle, .frLd, .z24]

/-- **The atoms of the place an exit goes to, set by the run**: RAX the frame word `[rsp+16]` (79), RAX or RCX the
array's pointer, RDX or RSI the frame word `[rsp+56]` (74, 101). -/
def uxEst (as : List Atom) (S : SState) : Bool :=
  as.all fun a ↦ match a with
    | .raxF16 => S.reg .rax == some (.load 0 16 8) && unwr S [16]
    | .rdxF56 => S.reg .rdx == some (.load 0 56 8) && unwr S [56]
    | .rsiF56 => S.reg .rsi == some (.load 0 56 8) && unwr S [56]
    | .raxWp => S.reg .rax == some (.load 1 0 8)
    | .rcxWp => S.reg .rcx == some (.load 1 0 8)
    | _ => false

/-- The blocks of the loop. -/
def wBlocks : List Blk :=
  [⟨56, 58, 59, .idle, []⟩, ⟨67, 74, 75, .idleR, [.below]⟩, ⟨81, 82, 83, .idleC, [.nlt2, .ne2]⟩,
   ⟨85, 85, 86, .idleC2, []⟩, ⟨95, 101, 102, .idleR, [.below]⟩, ⟨148, 148, 149, .park 0, []⟩,
   ⟨163, 172, 173, .park 2, [.f24]⟩, ⟨190, 190, 191, .idle12, []⟩, ⟨198, 200, 201, .gated, []⟩,
   ⟨206, 206, 207, .idle12, []⟩, ⟨79, 79, 80, .idleR, []⟩, ⟨90, 90, 91, .idleZ, []⟩, ⟨157, 157, 158, .park 1, []⟩]

/-- The block whose places hold `j`. -/
def blkAt (j : Nat) : Option Blk := wBlocks.find? fun b ↦ decide (b.e < j ∧ j ≤ b.last)

/-- The block's sizes and read-only regions. -/
def shapeOk (S : SState) : Bool := S.regions == [72, 16] && S.roRegions == [1]

/-- An edge out of a block of kind `K`, its state `S'` and path conditions `cs`, to `J'`: a place outside the
blocks with no atoms, whose kind is `K` or weaker with the footprints kept and its frame words unwritten, or whose
facts an exit rule establishes (`XR`). -/
def bExit (K : LK) (S' : SState) (cs : List (SBool × Bool)) (J' : Nat) : Bool :=
  decide (J' < wCode.length) && uxEst (ux J') S' && (blkAt J').isNone && symOk S' && keepR baseR S' &&
    shapeOk S' && unwr S' [8, 16, 56] &&
    ((lk J' == K || K.weak (lk J')) && keep0 K S' && keep0 (lk J') S' && unwr S' (lk J').fro ||
      XR.all.any fun x ↦ x.ok K S' cs (lk J'))

/-- **A step `J` of the block**: to the next place's state (the writes grow, the footprint kept), or out by an edge
`exitOk`; a branch's other edge likewise, or ruled out by a named fact. -/
def bStepOk (b : Blk) (J : Nat) : Bool :=
  let K := b.kind
  let S := bS b J
  let inner (S' : SState) : Bool :=
    S' == bS b (J + 1) && symOk S' && keep0 K S' && shapeOk S' && unwr S' (8 :: 16 :: 56 :: K.fro)
  let next (S' : SState) (cs : List (SBool × Bool)) : Bool :=
    if J + 1 ≤ b.last then inner S' && bC b (J + 1) == cs else bExit K S' cs (J + 1)
  let out (S' : SState) (cs : List (SBool × Bool)) (l : Label) : Bool := match labelIdx l with
    | some J' => bExit K S' cs J'
    | none => false
  match opAt wCode J S with
    | some (S', x) => S.mem.isSuffixOf S'.mem && match x with
      | .fall => next S' (bC b J)
      | .jump l => out S' (bC b J) l
      | .cond c l => sbSafe [72, 16] S.mem c && next S' (bC b J ++ [(c, false)]) &&
          (offBy b.facts c || out S' (bC b J ++ [(c, true)]) l)
      | _ => false
    | none => false

/-- **Each block's entry**: an instruction at a place of kind `kind` read through facts, outside the blocks, its
named facts its kind's. -/
theorem blk_heads : ∀ b ∈ wBlocks, b.kind.isF = true ∧ lk b.e = b.kind ∧ instrAt wCode b.e = true ∧
    blkAt b.e = none ∧ b.e < b.stop ∧ b.stop ≤ b.last + 1 ∧ b.last < wCode.length ∧
    b.facts.all (·.on b.kind) = true := by decide +kernel

/-- **Each block's places**: its own, after an instruction, of its kind's class; their states `symOk`, of the
block's shape, keeping the footprint, the frame words the facts read unwritten. -/
theorem blk_places : ∀ b ∈ wBlocks, ∀ j < b.last + 1, b.e < j → blkAt j = some b ∧
    instrAt wCode (j - 1) = true ∧ (lk j).remC = b.kind.remC ∧ symOk (bS b j) = true ∧ shapeOk (bS b j) = true ∧
    keep0 b.kind (bS b j) = true ∧ unwr (bS b j) (8 :: 16 :: 56 :: b.kind.fro) = true := by decide +kernel

/-- **Each block's steps.** -/
theorem blk_steps : ∀ b ∈ wBlocks, ∀ J < b.stop, b.e ≤ J → bStepOk b J = true := by decide +kernel

theorem bS0_ok : symOk bS0 = true ∧ shapeOk bS0 = true ∧ keep0 .idle bS0 = true := by decide +kernel

theorem blk_head {b : Blk} (hb : b ∈ wBlocks) : b.kind.isF = true ∧ lk b.e = b.kind ∧ instrAt wCode b.e = true ∧
    blkAt b.e = none ∧ b.e < b.stop ∧ b.stop ≤ b.last + 1 ∧ b.last < wCode.length ∧
    b.facts.all (·.on b.kind) = true := blk_heads b hb
theorem blk_place {b : Blk} (hb : b ∈ wBlocks) {j : Nat} (h1 : b.e < j) (h2 : j ≤ b.last) : blkAt j = some b ∧
    instrAt wCode (j - 1) = true ∧ (lk j).remC = b.kind.remC ∧ symOk (bS b j) = true ∧ shapeOk (bS b j) = true ∧
    keep0 b.kind (bS b j) = true ∧ unwr (bS b j) (8 :: 16 :: 56 :: b.kind.fro) = true :=
  blk_places b hb j (by omega) h1
theorem blk_step {b : Blk} (hb : b ∈ wBlocks) {J : Nat} (h1 : b.e ≤ J) (h2 : J < b.stop) : bStepOk b J = true :=
  blk_steps b hb J h2 h1

/-- The blocks' places are instructions of their kind. -/
theorem blkAt_ok : ∀ j < wCode.length, ∀ b, blkAt j = some b → instrAt wCode j = true ∧
    (lk j).remC = b.kind.remC ∧ b.kind.remC ≠ 0 := by
  decide +kernel

/-- Kinds of one class read the remembered generation alike. -/
theorem loopRem_of_remC {K K' : LK} (h : K.remC = K'.remC) (h0 : K.remC ≠ 0) (x : MachineState) :
    loopRem K x = loopRem K' x := by
  cases K <;> cases K' <;> simp_all [LK.remC, loopRem]

/-! ## The block's facts -/

/-- The block's environment over `d`: the frame at its RSP, the array's pointer and length. -/
def bE (L : PoolLayout) (d : MachineData) : Env :=
  { Env.ofMachine d [(rspOf d, 72), (L.p + BitVec.ofNat 64 poolWorkers, 16)] with roRegions := [1] }

/-- The array's pointer and length in `d` are `m0`'s. -/
def RoArr (L : PoolLayout) (m0 d : DataMem) : Prop :=
  ∀ x, InRange (L.p + BitVec.ofNat 64 poolWorkers) 16 x → d.get? x = m0.get? x

/-- A loop frame at `sp`: it does not wrap and is off the array's pointer and length. -/
def FrOk (L : PoolLayout) (sp : BitVec 64) : Prop :=
  sp.toNat + 72 ≤ 2 ^ 64 ∧ (sp.toNat + 72 ≤ (L.p + BitVec.ofNat 64 poolWorkers).toNat ∨
    (L.p + BitVec.ofNat 64 poolWorkers).toNat + 16 ≤ sp.toNat)

/-- **The place fact at `j` of the block `b`**, thread `tb`'s, from the entry `s0` (its registers, flags and memory
at the entry): the entry's facts, the run's state and path conditions at `j`, the thread's private bytes off the
frame as at the entry. -/
structure BFact [Host] (L : PoolLayout) (m0 : DataMem) (b : Blk) (j : Nat) (tb : BitVec 64)
    (l s0 : MachineState) : Prop where
  ok : LoopOk L m0 s0
  cnt : CntFact L b.kind s0
  pf : PlaceFact L b.kind s0
  ro : RoArr L m0 s0.data.dmem
  fr : FrOk L (rspOf s0.data)
  th0 : LoopTh L tb s0
  th : LoopTh L tb l
  e0 : BM (bE L s0.data) bS0 s0.data
  ej : BM (bE L s0.data) (bS b j) l.data
  cs : ∀ c ∈ bC b j, c.1.eval (bE L s0.data) = c.2
  pv : ∀ q, x64Pv L tb q → ¬ InRange (rspOf s0.data) 72 q → l.data.dmem.get? q = s0.data.dmem.get? q

/-- The place fact at `j` of the block `b`. -/
def BF [Host] (L : PoolLayout) (m0 : DataMem) (b : Blk) (j : Nat) (l : MachineState) : Prop :=
  ∃ tb s0, BFact L m0 b j tb l s0

open Classical in
/-- **`x64ClsT` whose blocks' places read the blocks' facts.** -/
noncomputable def x64ClsB [Host] (L : PoolLayout) (k : Nat) (m0 : DataMem) (Rx : BitVec 64 → Prop)
    (O : Gen.Cls MachineState) : Gen.Cls MachineState :=
  { x64ClsT L k m0 Rx O with
    ph := fun l ↦ match loopIdx k l.pc with
      | some j => match blkAt j with
        | some b => if BF L m0 b j l then phOf b.kind l else none
        | none => loopPhT L m0 j l
      | none => O.ph l }

section
variable [Host] {L : PoolLayout} {k : Nat} {m0 : DataMem} {Rx : BitVec 64 → Prop} {O : Gen.Cls MachineState}

omit [Host] in
theorem blkAt_mem {j : Nat} {b : Blk} (h : blkAt j = some b) : b ∈ wBlocks ∧ b.e < j ∧ j ≤ b.last := by
  have := List.find?_some h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using this⟩

open Classical in
/-- **How `x64ClsB` reads a place of the loop**: a block's place its facts, elsewhere `x64ClsT`. -/
theorem ph_atB (hp : Placed wCode k) {J : Nat} (hJ : J < wCode.length) {l : MachineState}
    (hpc : l.pc = Host.addrOf (k + J)) :
    (x64ClsB L k m0 Rx O).ph l = (match blkAt J with
      | some b => if BF L m0 b J l then phOf b.kind l else none
      | none => loopPhT L m0 J l) ∧ (x64ClsB L k m0 Rx O).rem l = loopRem (lk J) l ∧
      (x64ClsB L k m0 Rx O).wk l = true ∧
      ∀ tb, (x64ClsB L k m0 Rx O).th tb l → lk J ≠ .start → lk J ≠ .none → LoopTh L tb l := by
  obtain ⟨-, -, -, hT4⟩ := ph_atT (L := L) (m0 := m0) (Rx := Rx) (O := O) hp hJ hpc
  obtain ⟨j0, hf, hle, hno⟩ := loopIdx_at hp hJ
  refine ⟨?_, ?_, ?_, ?_⟩
  rotate_left
  · simp only [x64ClsB, x64ClsT, x64Cls, hpc, hf, tab_first lk_steady hp hJ hf]
  · simp only [x64ClsB, x64ClsT, x64Cls, hpc, hf]
  · unfold x64ClsB; exact hT4
  have hx : (x64ClsB L k m0 Rx O).ph l = (match blkAt j0 with
      | some b => if BF L m0 b j0 l then phOf b.kind l else none
      | none => loopPhT L m0 j0 l) := by
    unfold x64ClsB; dsimp only; rw [hpc, hf]
  rw [hx]
  rcases Nat.eq_or_lt_of_le hle with rfl | hlt
  · rfl
  · have hj0 : blkAt j0 = none := by
      cases h : blkAt j0 with
      | none => rfl
      | some b =>
        have := (blkAt_ok j0 (by omega) b h).1
        rw [hno j0 le_rfl hlt] at this; cases this
    cases hb : blkAt J with
    | none =>
      simp only [hj0]
      exact loopPhT_congr (tab_first ux_steady hp hJ hf) (tab_first lk_steady hp hJ hf) l
    | some b =>
      obtain ⟨hbm, he, hl⟩ := blkAt_mem hb
      have := (blk_place hbm he hl).2.1
      rw [hno (J - 1) (by omega) (by omega)] at this
      cases this

omit [Host] in
/-- A byte `i < n` past `a` is in the `n` bytes at `a`. -/
theorem inRange_add (a : BitVec 64) {i n : Nat} (hi : i < n) (hn : n ≤ 2 ^ 64) :
    InRange a n (a + BitVec.ofNat 64 i) := by
  have e : a + BitVec.ofNat 64 i - a = BitVec.ofNat 64 i := by rw [BitVec.add_comm, BitVec.add_sub_cancel]
  simp only [InRange, e, BitVec.toNat_ofNat]; omega

omit [Host] in
/-- A frame byte is the thread's private byte. -/
theorem frame_pv {tb : BitVec 64} {s : MachineState} (hth : LoopTh L tb s) {i : Nat} (hi : i < 72) :
    x64Pv L tb (rspOf s.data + BitVec.ofNat 64 i) := by
  obtain ⟨i', -, hi', htb, hst, -⟩ := hth
  exact ⟨i', hi', htb, .inr (.inr (.inl (hst _ (inRange_add _ hi (by omega)))))⟩

omit [Host] in
/-- A byte in the `n ≤ 72` bytes at RSP is the frame's `i`-th. -/
theorem inRange_frame {sp q : BitVec 64} (h : InRange sp 72 q) : ∃ i < 72, q = sp + BitVec.ofNat 64 i :=
  ⟨(q - sp).toNat, h, by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega⟩

omit [Host] in
/-- The two regions of `bE`. -/
theorem bE_regions {d : MachineData} {r : Nat} {b : BitVec 64} {n : Nat} (h : (bE L d).regions[r]? = some (b, n)) :
    r = 0 ∧ b = rspOf d ∧ n = 72 ∨ r = 1 ∧ b = L.p + BitVec.ofNat 64 poolWorkers ∧ n = 16 := by
  match r, h with
  | 0, h => simp [bE, Env.ofMachine] at h; exact .inl ⟨rfl, h.1.symm, h.2.symm⟩
  | 1, h => simp [bE, Env.ofMachine] at h; exact .inr ⟨rfl, h.1.symm, h.2.symm⟩
  | _ + 2, h => simp [bE, Env.ofMachine] at h

omit [Host] in
/-- **The block's environment over a memory `d'` is well formed**: the frame mapped, the array's words `m0`'s. Its
writable bytes are the frame's. -/
theorem bE_wf (hnw : NoWrap L.p poolBytes) (hm0 : Mapped m0 (L.p + BitVec.ofNat 64 poolWorkers) 16)
    {d : MachineData} {d' : DataMem} (hfo : FrOk L (rspOf d)) (hfm : Mapped d' (rspOf d) 72) (hro : RoArr L m0 d') :
    ({ bE L d with mem0 := d' } : Env).WFRo ∧
      ∀ q, ({ bE L d with mem0 := d' } : Env).Wr q → ∃ i < 72, q = rspOf d + BitVec.ofNat 64 i := by
  refine ⟨⟨fun r b n h ↦ ?_, fun r b n h i hi ↦ ?_, fun r r' b b' n n' hr hne h h' ↦ ?_⟩,
    fun q ⟨r, b, n, h, hr, i, hi, hq⟩ ↦ ?_⟩
  · rcases bE_regions h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · exact hfo.1
    · unfold NoWrap poolBytes at hnw; unfold poolWorkers; bv_omega
  · rcases bE_regions h with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩
    · exact hfm i hi
    · show (d'.get? _).isSome
      rw [hro _ (inRange_add _ hi (by omega))]; exact hm0 i hi
  · rcases bE_regions h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, -, -⟩
    · rcases bE_regions h' with ⟨rfl, -, -⟩ | ⟨-, rfl, rfl⟩
      · exact absurd rfl hne
      · exact hfo.2
    · simp [bE] at hr
  · rcases bE_regions h with ⟨-, rfl, rfl⟩ | ⟨rfl, -, -⟩
    · exact ⟨i, hi, hq⟩
    · simp [bE] at hr

omit [Host] in
/-- The low byte of a zero word. -/
theorem wordAt_one_zero {d : DataMem} {a : BitVec 64} (h : WordAt d a 8 0) : WordAt d a 1 0 :=
  wordAt_of_digits (by decide) fun i hi ↦ by
    have hi0 : i = 0 := by omega
    subst hi0
    simpa using h.byte (i := 0) (by omega)

/-- **The named facts hold** at the entry's facts, of a kind they are on. -/
theorem nf_true {K : LK} {d : MachineData} {pc : Int64} (hok : LoopOk L m0 ⟨d, pc⟩) (hpf : PlaceFact L K ⟨d, pc⟩)
    (hro : RoArr L m0 d.dmem) (f : NF) (hf : f.on K = true) : f.sb.eval (bE L d) = true := by
  have hb0 : (bE L d).base 0 = rspOf d := rfl
  have hmm : (bE L d).mem0 = d.dmem := rfl
  have hr12 : (bE L d).regs .r12 = reg d .r12 := rfl
  cases f with
  | f24 =>
    cases K <;> simp only [NF.on, decide_eq_true_eq, reduceCtorEq] at hf
    have hw := wordAt_one_zero (hpf.2.2.1 hf)
    have h1 : (bE L d).load 0 24 1 = 0#64 := DrainWalk.load_word (by rw [hb0, hmm]; exact hw)
    simp [NF.sb, SBool.eval, Sym.eval, h1, CmpOp.apply]
  | nlt2 =>
    cases K <;> simp only [NF.on, reduceCtorEq] at hf
    obtain ⟨-, h12⟩ := hpf
    obtain ⟨-, -, -, -, -, -, ⟨a, -, -, h2⟩⟩ := hok
    simp only [NF.sb, SBool.eval, Sym.eval, hr12, CmpOp.apply, BitVec.ult, Bool.not_eq_eq_eq_not, Bool.not_true,
      decide_eq_false_iff_not, not_lt]
    show 2 ≤ (low .W64 (reg d .r12)).toNat
    rw [h12]; simp only [low, BitVec.setWidth_eq]; exact Nat.le_of_lt h2
  | ne2 =>
    cases K <;> simp only [NF.on, reduceCtorEq] at hf
    obtain ⟨-, h12⟩ := hpf
    obtain ⟨-, -, -, -, -, -, ⟨a, -, -, h2⟩⟩ := hok
    simp only [NF.sb, SBool.eval, Sym.eval, hr12, CmpOp.apply, Bool.not_eq_eq_eq_not, Bool.not_true,
      beq_eq_false_iff_ne]
    intro he
    simp only [low, BitVec.setWidth_eq] at he
    rw [h12] at he
    rw [he] at h2
    exact absurd h2 (by decide)
  | below =>
    obtain ⟨-, -, -, -, -, ⟨n, len, hn, hlen, hlt⟩, -⟩ := hok
    have hb1 : (bE L d).base 1 = L.p + BitVec.ofNat 64 poolWorkers := rfl
    have h0 : (bE L d).load 0 8 8 = BitVec.ofNat 64 n := DrainWalk.load_word (by rw [hb0, hmm]; exact hn)
    have e : ∀ j, L.p + BitVec.ofNat 64 poolWorkers + 8#64 + BitVec.ofNat 64 j =
        L.p + BitVec.ofNat 64 poolWorkers + BitVec.ofNat 64 (8 + j) := fun j ↦ by
      rw [BitVec.add_assoc, BitVec.ofNat_add]
    have hin : ∀ j < 8, d.dmem.get? (L.p + BitVec.ofNat 64 poolWorkers + 8#64 + BitVec.ofNat 64 j) =
        m0.get? (L.p + BitVec.ofNat 64 poolWorkers + 8#64 + BitVec.ofNat 64 j) := fun j hj ↦ by
      rw [e]; exact hro _ (inRange_add _ (by omega) (by omega))
    have h1 : (bE L d).load 1 8 8 = BitVec.ofNat 64 len := DrainWalk.load_word (by
      rw [hb1, hmm]
      refine ⟨fun j hj ↦ ?_, ?_⟩
      · rw [hin j hj]; exact hlen.1 j hj
      · rw [← hlen.2]; exact wordOf_congr fun j hj ↦ hin j hj)
    have hl : len < 2 ^ 64 := hlen.2 ▸ (wordOf_lt_pow _ _ 8).trans_eq (by norm_num)
    simp only [NF.sb, SBool.eval, Sym.eval, h0, h1, CmpOp.apply, Pool.low64, BitVec.ult, BitVec.toNat_ofNat,
      decide_eq_true_eq]
    have hw : Width.W64.bits = 64 := rfl
    simp only [hw]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hl]; exact hlt

/-- **A condition ruled out by named facts that hold is false.** -/
theorem offBy_sound {env : Env} {fs : List NF} (h : ∀ f ∈ fs, f.sb.eval env = true) {c : SBool}
    (hc : offBy fs c = true) : c.eval env = false := by
  have h1 : ∀ c, off1 fs c = true → c.eval env = false := fun c hc ↦ by
    obtain ⟨f, hf, he⟩ := List.any_eq_true.1 hc
    have := h f hf
    rcases Bool.or_eq_true_iff.1 he with he | he
    · rw [beq_iff_eq.1 he]; simp [SBool.eval, this]
    · rw [beq_iff_eq.1 he] at this; simpa [SBool.eval] using this
  unfold offBy at hc
  split at hc
  · simp only [Bool.and_eq_true] at hc
    simp [SBool.eval, h1 _ hc.1, h1 _ hc.2]
  · exact h1 _ hc

/-! ## What a `BM` state gives -/

omit [Host] in
theorem bE_reg0 (d : MachineData) : (bE L d).regions[0]? = some (rspOf d, 72) := rfl

/-- **A frame word no write covers is the entry's.** -/
theorem bm_word {d x : MachineData} {S : SState} (hb : BM (bE L d) S x) {o : Nat} (ho : o + 8 ≤ 72)
    (hu : unwr S [o] = true) : ∀ j < 8, x.dmem.get? (rspOf d + BitVec.ofNat 64 o + BitVec.ofNat 64 j) =
      d.dmem.get? (rspOf d + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := fun j hj ↦ by
  simp only [unwr, List.all_cons, List.all_nil, Bool.and_true, List.all_eq_true, List.mem_range,
    Option.isNone_iff_eq_none] at hu
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, hb.mem 0 _ 72 (bE_reg0 d) (o + j) (by omega)]
  simp only [memByte, hu j hj]; rfl

/-- **The frame stays mapped**: a written byte has a value, an unwritten one is the entry's. -/
theorem bm_mapped {d x : MachineData} {S : SState} (hb : BM (bE L d) S x) (hm : Mapped d.dmem (rspOf d) 72) :
    Mapped x.dmem (rspOf d) 72 := fun i hi ↦ by
  rw [hb.mem 0 _ 72 (bE_reg0 d) i hi]
  unfold memByte
  split
  · rfl
  · exact hm i hi

/-- A flag of a `BM` state that the symbolic state knows. -/
theorem bm_flag {env : Env} {S : SState} {x : MachineData} (hb : BM env S x) {f : Fl} {c : SBool}
    (h : f.of S = some c) : f.get ⟨x, 0⟩ = c.eval env := by
  obtain ⟨h1, h2, h3, -⟩ := hb.flags
  cases f
  · exact h1 c h
  · exact h2 c h
  · exact h3 c h

/-- **A state that keeps the footprint of `K` has the entry's registers and flags there.** -/
theorem bkeepBM {d x : MachineData} {S : SState} {K : LK} {pc pc' : Int64} (he0 : BM (bE L d) bS0 d)
    (hk : keep0 K S = true) (hb : BM (bE L d) S x) :
    (∀ r ∈ K.regs, reg x r = reg d r) ∧ ∀ f ∈ K.fls, f.get ⟨x, pc⟩ = f.get ⟨d, pc'⟩ := by
  simp only [keep0, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hk
  refine ⟨fun r hr ↦ ?_, fun f hf ↦ ?_⟩
  · obtain ⟨v, hv⟩ : ∃ v, bS0.reg r = some v := by cases r <;> exact ⟨_, rfl⟩
    exact (hb.regs r v ((hk.1 r hr).trans hv)).trans (he0.regs r v hv).symm
  · obtain ⟨c, hc⟩ : ∃ c, f.of bS0 = some c := by cases f <;> exact ⟨_, rfl⟩
    exact (bm_flag hb ((hk.2 f hf).trans hc)).trans (bm_flag he0 hc).symm

omit [Host] in
/-- **A loop state's binding carries over** to a state with the same RSP and frame words 8, 16 and 56. -/
theorem loopTh_words {tb : BitVec 64} {s : MachineState} {d : MachineData} {pc : Int64} (hth : LoopTh L tb s)
    (hsp : rspOf d = rspOf s.data)
    (hw : ∀ o ∈ [8, 16, 56], ∀ j < 8, d.dmem.get? (rspOf s.data + BitVec.ofNat 64 o + BitVec.ofNat 64 j) =
      s.data.dmem.get? (rspOf s.data + BitVec.ofNat 64 o + BitVec.ofNat 64 j)) : LoopTh L tb ⟨d, pc⟩ := by
  obtain ⟨i, h0, hi, htb, hst, htl, h8, h56⟩ := hth
  refine ⟨i, h0, hi, htb, by rw [hsp]; exact hst, fun a ha ↦ htl a ?_, ?_, ?_⟩ <;> simp only [hsp] at *
  · exact wordAt_of_agree (fun j hj ↦ (hw 16 (by simp) j hj).symm) ha
  · exact wordAt_of_agree (fun j hj ↦ hw 8 (by simp) j hj) h8
  · exact wordAt_of_agree (fun j hj ↦ hw 56 (by simp) j hj) h56

omit [Host] in
/-- Two loop states with the same RSP and frame word 8 are one thread's. -/
theorem loopTh_uniq {tb tb' : BitVec 64} {s : MachineState} (h : LoopTh L tb s) (h' : LoopTh L tb' s) : tb = tb' := by
  obtain ⟨i, -, -, rfl, -, -, h8, -⟩ := h
  obtain ⟨i', -, -, rfl, -, -, h8', -⟩ := h'
  have : i = i' := h8.2.symm.trans h8'.2
  rw [this]

/-- **`LoopOk`, the record and its counts carry over across frame stores**: to a state with the same R14, R15, RBX,
RBP and RSP, the same private bytes off the frame, the frame words 8 and 16, and the frame mapped (the threads'
regions apart, `LayoutApart`). -/
theorem ok_keepP {tb : BitVec 64} {s l : MachineState} (hlay : LayoutApart L) (hth : LoopTh L tb s)
    (hr : ∀ r ∈ baseR, reg l.data r = reg s.data r) {X : BitVec 64 → Prop}
    (hoff : ∀ q, x64Pv L tb q → ¬ InRange (rspOf s.data) 72 q → ¬ X q → l.data.dmem.get? q = s.data.dmem.get? q)
    (hXt : ∀ i < L.T, L.tb i = tb → ∀ q, X q → ¬ InRange (L.tls i).1 (L.tls i).2 q)
    (hfw : ∀ o ∈ [8, 16], ∀ j < 8, l.data.dmem.get? (rspOf s.data + BitVec.ofNat 64 o + BitVec.ofNat 64 j) =
      s.data.dmem.get? (rspOf s.data + BitVec.ofNat 64 o + BitVec.ofNat 64 j))
    (hmap : Mapped l.data.dmem (rspOf l.data) 72) (hok : LoopOk L m0 s) :
    LoopOk L m0 l ∧ recOf L l = recOf L s ∧ ((∀ i < L.T, L.tb i = tb → ∀ q, X q → ¬ InRange (L.record i) 8 q) →
      ∀ {lo hi'}, CntIn L lo hi' s → CntIn L lo hi' l) := by
  have hsp : rspOf l.data = rspOf s.data := hr .rsp (by simp [baseR])
  obtain ⟨i, h0, hi, htb, hst, htl, h8, -⟩ := hth
  have hfr : ∀ q, InRange (rspOf s.data) 72 q → InRange (L.stack i).1 (L.stack i).2 q := hst
  -- the thread-locals and the record are off the frame
  have hapart : ∀ a b : Nat, a ≠ 3 → ∀ r, (L.regions i)[a]? = some r → ∀ q, InRange r.1 r.2 q →
      ¬ InRange (rspOf s.data) 72 q := fun a b ha r hr' q hq hq' ↦
    hlay.2 i hi i hi a 3 (by simp [ha]) r (L.stack i) hr' rfl q hq (hfr q hq')
  have hrec : recOf L l = recOf L s := by
    unfold recOf; rw [hsp, wordOf_congr fun j hj ↦ hfw 8 (by simp) j hj]
  have hri : recOf L s = L.record i := by unfold recOf; rw [h8.2]
  refine ⟨?_, hrec, fun hXc _ _ ⟨c, hw, h1, h2⟩ ↦ ⟨c, ?_, h1, h2⟩⟩
  · obtain ⟨h14s, h15s, hbxs, hbps, -, ⟨n, len, hn, hlen, hlt⟩, ⟨a, ha, hcur, h2⟩⟩ := hok
    refine ⟨(hr _ (by simp [baseR])).trans h14s, by rw [hr _ (by simp [baseR]), hsp]; exact h15s,
      (hr _ (by simp [baseR])).trans hbxs, (hr _ (by simp [baseR])).trans hbps, hmap,
      ⟨n, len, by rw [hsp]; exact wordAt_of_agree (fun j hj ↦ hfw 8 (by simp) j hj) hn, hlen, hlt⟩,
      ⟨a, by rw [hsp]; exact wordAt_of_agree (fun j hj ↦ hfw 16 (by simp) j hj) ha, ?_, by rw [hrec]; exact h2⟩⟩
    rw [hrec]
    refine wordAt_of_agree (fun j hj ↦ ?_) hcur
    have htq := htl a ha _ (inRange_add _ hj (by omega))
    exact hoff _ ⟨i, hi, htb, .inl htq⟩ (hapart 0 0 (by decide) _ rfl _ htq) (fun hx ↦ hXt i hi htb _ hx htq)
  · rw [hrec, hri]; rw [hri] at hw
    exact wordAt_of_agree (fun j hj ↦ hoff _ ⟨i, hi, htb, .inr (.inr (.inr ⟨h0, inRange_add _ (by omega) (by omega)⟩))⟩
      (hapart 4 0 (by decide) _ rfl _ (inRange_add _ (by unfold threadBytes; omega) (by unfold threadBytes; omega)))
      (fun hx ↦ hXc i hi htb _ hx (inRange_add _ hj (by omega)))) hw

omit [Host] in
theorem baseR_sub {K : LK} : ∀ r ∈ baseR, r ∈ K.regs := by
  intro r hr; simp only [baseR, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl <;> simp [LK.regs]

omit [Host] in
/-- **A place's facts besides `LoopOk` and the count's, its phase and remembered generation carry over** to a state
with the same registers and flags of its footprint, RSP, the frame words it reads and the record. -/
theorem place_keep {K : LK} {s l : MachineState} (hr : ∀ r ∈ K.regs, reg l.data r = reg s.data r)
    (hf : ∀ f ∈ K.fls, f.get l = f.get s)
    (hfw : ∀ o ∈ K.fro, ∀ j < 8, l.data.dmem.get? (rspOf s.data + BitVec.ofNat 64 o + BitVec.ofNat 64 j) =
      s.data.dmem.get? (rspOf s.data + BitVec.ofNat 64 o + BitVec.ofNat 64 j))
    (hrec : recOf L l = recOf L s) (hpf : PlaceFact L K s) :
    PlaceFact L K l ∧ phOf K l = phOf K s ∧ loopRem K l = loopRem K s := by
  have h12 := hr .r12 (by simp [LK.regs])
  have h13 := hr .r13 (by simp [LK.regs])
  have hsp : rspOf l.data = rspOf s.data := hr .rsp (by simp [LK.regs])
  have hrem : 64 ∈ K.fro → frRem l = frRem s := fun h ↦ by
    unfold frRem; rw [hsp]; exact wordOf_congr fun j hj ↦ hfw 64 h j hj
  have hfrR : 64 ∈ K.fro → FrR s → FrR l := fun h hx ↦ by
    unfold FrR; rw [hsp, h13]; exact wordAt_of_agree (fun j hj ↦ hfw 64 h j hj) hx
  refine ⟨?_, ?_, ?_⟩
  · cases K with
    | idleR => exact hfrR (by simp [LK.fro]) hpf
    | idleGR => exact fun h ↦ hfrR (by simp [LK.fro]) (hpf (by rw [← h12, ← h13]; exact h))
    | idleC => exact ⟨hfrR (by simp [LK.fro]) hpf.1, by rw [h12, hrec]; exact hpf.2⟩
    | idleC2 => exact ⟨hfrR (by simp [LK.fro]) hpf.1, by rw [h12, hrec]; exact hpf.2⟩
    | idleH => exact ⟨hfrR (by simp [LK.fro]) hpf.1, by rw [h12, hrec]; exact hpf.2⟩
    | park n =>
      obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9⟩ := hpf
      refine ⟨by rw [h12, hrec]; exact p1, fun h ↦ by rw [h13, hrec]; exact p2 h, fun h ↦ ?_, fun h ↦ ?_,
        fun h ↦ by rw [hr .r8 (by simp [LK.regs, h])]; exact p5 h, fun h j hj ↦ ?_,
        fun h ↦ by rw [hr .rdi (by simp [LK.regs, h])]; exact p7 h,
        fun h ↦ by rw [hr .rsi (by simp [LK.regs, h]), h13]; exact p8 h,
        fun h ↦ by rw [hr .rdx (by simp [LK.regs, h])]; exact p9 h⟩
      · rw [hsp]; exact wordAt_of_agree (fun j hj ↦ hfw 24 (by simp [LK.fro, h]) j hj) (p3 h)
      · have := hf .zf (by simp [LK.fls, h]); simp only [Fl.get] at this
        rw [this]; exact p4 h
      · have e := hfw 0 (by simp [LK.fro, h]) j (by omega)
        simp only [BitVec.add_zero] at e
        rw [hsp, e]; exact p6 h j hj
    | idleZ =>
      have := hf .zf (by simp [LK.fls]); simp only [Fl.get] at this
      exact this.trans hpf
    | idleRZ =>
      have := hf .zf (by simp [LK.fls]); simp only [Fl.get] at this
      exact ⟨hfrR (by simp [LK.fro]) hpf.1, this.trans hpf.2⟩
    | gatedS =>
      have := hf .sf (by simp [LK.fls]); simp only [Fl.get] at this
      show _ = _; rw [this, hr .rax (by simp [LK.regs])]; exact hpf
    | gatedA => show _ < _; rw [hr .rax (by simp [LK.regs])]; exact hpf
    | gatedJ => exact ⟨by rw [hr .rax (by simp [LK.regs])]; exact hpf.1,
        by rw [hr .rax (by simp [LK.regs]), hr .rcx (by simp [LK.regs])]; exact hpf.2⟩
    | _ => trivial
  · cases K <;> simp only [phOf, h12, h13]
    have := hf .zf (by simp [LK.fls]); simp only [Fl.get] at this
    rw [this]
  · cases K <;> simp only [loopRem, h12, h13] <;> exact hrem (by simp [LK.fro])

/-- **A place's facts, phase and remembered generation carry over across frame stores**: to a state with the same
registers and flags of their footprint, the same private bytes off the frame, the frame words the facts read, and
the frame mapped (the threads' regions apart, `LayoutApart`). -/
theorem facts_keepP {K : LK} {tb : BitVec 64} {s l : MachineState} (hlay : LayoutApart L) (hth : LoopTh L tb s)
    (hr : ∀ r ∈ K.regs, reg l.data r = reg s.data r) (hf : ∀ f ∈ K.fls, f.get l = f.get s)
    (hoff : ∀ q, x64Pv L tb q → ¬ InRange (rspOf s.data) 72 q → l.data.dmem.get? q = s.data.dmem.get? q)
    (hfw : ∀ o ∈ 8 :: 16 :: K.fro, ∀ j < 8, l.data.dmem.get? (rspOf s.data + BitVec.ofNat 64 o + BitVec.ofNat 64 j) =
      s.data.dmem.get? (rspOf s.data + BitVec.ofNat 64 o + BitVec.ofNat 64 j))
    (hmap : Mapped l.data.dmem (rspOf l.data) 72)
    (hok : LoopOk L m0 s) (hc : CntFact L K s) (hpf : PlaceFact L K s) :
    LoopOk L m0 l ∧ CntFact L K l ∧ PlaceFact L K l ∧ phOf K l = phOf K s ∧ loopRem K l = loopRem K s := by
  obtain ⟨hokl, hrec, hcnt⟩ := ok_keepP (X := fun _ ↦ False) hlay hth (fun r h ↦ hr r (baseR_sub r h))
    (fun q hq hf _ ↦ hoff q hq hf) (fun _ _ _ _ h ↦ h.elim) (fun o ho ↦ hfw o (by simp at ho ⊢; omega)) hmap hok
  obtain ⟨k1, k2, k3⟩ := place_keep hr hf (fun o ho ↦ hfw o (by simp [ho])) hrec hpf
  refine ⟨hokl, ?_, k1, k2, k3⟩
  unfold CntFact at hc ⊢
  split <;> (rename_i h; simp only [h] at hc; exact hcnt (fun _ _ _ _ h ↦ h.elim) hc)

omit [Host] in
theorem unwr_of {S : SState} {os : List Nat} (h : unwr S os = true) {o : Nat} (ho : o ∈ os) : unwr S [o] = true := by
  simp only [unwr, List.all_eq_true] at h ⊢
  intro o' ho'; rw [List.mem_singleton.1 ho']; exact h o ho

omit [Host] in
theorem shape_regions {S : SState} (h : shapeOk S = true) {d : MachineData} :
    (bE L d).regions.map (·.2) = S.regions ∧ S.roRegions = (bE L d).roRegions := by
  simp only [shapeOk, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1, h.2]; exact ⟨rfl, rfl⟩

omit [Host] in
theorem shape_rg {S : SState} (h : shapeOk S = true) {d : MachineData} {m : DataMem} :
    ∀ (r n : Nat), S.regions[r]? = some n → ∃ b, ({ bE L d with mem0 := m } : Env).regions[r]? = some (b, n) := by
  simp only [shapeOk, Bool.and_eq_true, beq_iff_eq] at h
  intro r n hr; rw [h.1] at hr
  match r, hr with
  | 0, hr => cases hr; exact ⟨_, rfl⟩
  | 1, hr => cases hr; exact ⟨_, rfl⟩

omit [Host] in
/-- **A byte a block's write covers is a frame byte.** -/
theorem written_frame {d : MachineData} {m : DataMem} {S : SState} (hok : symOk S = true) (hsh : shapeOk S = true)
    (hfo : FrOk L (rspOf d)) {a : BitVec 64} (h : Written { bE L d with mem0 := m } S a) :
    ∃ i < 72, a = rspOf d + BitVec.ofNat 64 i := by
  obtain ⟨w, hw, b, sz, hr, h1, h2⟩ := h
  obtain ⟨⟨h0, hn⟩, -⟩ := (symOk_terms hok).2.2.1 w hw
  simp only [shapeOk, Bool.and_eq_true, beq_iff_eq] at hsh
  rw [hsh.1] at hn
  rw [h0] at hr
  simp only [bE, Env.ofMachine, List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hr
  obtain ⟨rfl, rfl⟩ := hr
  have := hfo.1
  refine ⟨a.toNat - (rspOf d).toNat, by simp at hn; omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  have : a.toNat - (rspOf d).toNat < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt this]; omega

/-! ## The exits that establish facts (`XR`) -/

omit [Host] in
theorem add64 (a b : BitVec 64) : BinOp.apply .add .W64 a b = a + b := by simp [BinOp.apply, low, ext]

omit [Host] in
theorem and64 (a b : BitVec 64) : BinOp.apply .and .W64 a b = a &&& b := by simp [BinOp.apply, low, ext]

/-- The phase after an exit: the entry's, or `idle` from `gated` (the entry word closed: 199 to 190). -/
def PhStep (p q : Option Ph) : Prop := q = p ∨ p = some .gated ∧ q = some .idle

/-- **What an exit of a block of kind `K` from the entry `d0` to `l` gives** (its state `S'` over the view `m`, its
path conditions `cs`). -/
structure XIn (L : PoolLayout) (m0 : DataMem) (K : LK) (tb : BitVec 64) (d0 : MachineData) (pc0 : Int64)
    (m : DataMem) (S' : SState) (cs : List (SBool × Bool)) (l : MachineState) : Prop where
  th0 : LoopTh L tb ⟨d0, pc0⟩
  ok : LoopOk L m0 ⟨d0, pc0⟩
  cnt : CntFact L K ⟨d0, pc0⟩
  pf : PlaceFact L K ⟨d0, pc0⟩
  ro : RoArr L m0 d0.dmem
  e0 : BM (bE L d0) bS0 d0
  ej : BM (bE L d0) S' l.data
  mt : Match { bE L d0 with mem0 := m } S' l.data
  cs : ∀ c ∈ cs, c.1.eval (bE L d0) = c.2
  base : keepR baseR S' = true
  u : unwr S' [8, 16, 56] = true
  pv : ∀ q, x64Pv L tb q → ¬ InRange (rspOf d0) 72 q → l.data.dmem.get? q = d0.dmem.get? q

/-- **The facts an exit to a place of kind `K'` gives**: of the kind, the phase a step from the entry `s0`'s, the
remembered generation the entry's. -/
def XOut (L : PoolLayout) (m0 : DataMem) (K K' : LK) (s0 l : MachineState) : Prop :=
  K'.isF = true ∧ LoopOk L m0 l ∧ CntFact L K' l ∧ PlaceFact L K' l ∧ PhStep (phOf K s0) (phOf K' l) ∧
    loopRem K' l = loopRem K s0

section XIn
variable {K : LK} {tb : BitVec 64} {d0 : MachineData} {pc0 : Int64} {m : DataMem} {S' : SState}
  {cs : List (SBool × Bool)} {l : MachineState}

theorem XIn.ev (h : XIn L m0 K tb d0 pc0 m S' cs l) {r : Reg64} {t : Sym} (hr : S'.reg r = some t) :
    reg l.data r = t.eval (bE L d0) := h.ej.regs r t hr

/-- Registers as at the entry. -/
theorem XIn.keep (h : XIn L m0 K tb d0 pc0 m S' cs l) {rs : List Reg64} (hk : keepR rs S' = true) :
    ∀ r ∈ rs, reg l.data r = reg d0 r := fun r hr ↦ by
  simp only [keepR, List.all_eq_true, beq_iff_eq] at hk
  obtain ⟨v, hv⟩ : ∃ v, bS0.reg r = some v := by cases r <;> exact ⟨_, rfl⟩
  exact (h.ej.regs r v ((hk r hr).trans hv)).trans (h.e0.regs r v hv).symm

theorem XIn.sp (h : XIn L m0 K tb d0 pc0 m S' cs l) : rspOf l.data = rspOf d0 :=
  h.keep h.base .rsp (by simp [baseR])

/-- A frame word no write covers is the entry's. -/
theorem XIn.word (h : XIn L m0 K tb d0 pc0 m S' cs l) {o : Nat} (ho : o + 8 ≤ 72) (hu : unwr S' [o] = true) :
    ∀ j < 8, l.data.dmem.get? (rspOf d0 + BitVec.ofNat 64 o + BitVec.ofNat 64 j) =
      d0.dmem.get? (rspOf d0 + BitVec.ofNat 64 o + BitVec.ofNat 64 j) :=
  bm_word h.ej ho hu

/-- **`LoopOk`, the record and its counts at the exit.** -/
theorem XIn.base_ok (hlay : LayoutApart L) (h : XIn L m0 K tb d0 pc0 m S' cs l) :
    LoopOk L m0 l ∧ recOf L l = recOf L ⟨d0, pc0⟩ ∧ ∀ {lo hi'}, CntIn L lo hi' ⟨d0, pc0⟩ → CntIn L lo hi' l :=
  have hk := ok_keepP (X := fun _ ↦ False) hlay h.th0 (h.keep h.base) (fun q hq hf _ ↦ h.pv q hq hf)
    (fun _ _ _ _ h ↦ h.elim) (fun o ho j hj ↦ h.word (by simp at ho; omega)
    (unwr_of h.u (by simp at ho ⊢; omega)) j hj) (h.sp ▸ bm_mapped h.ej h.ok.2.2.2.2.1) h.ok
  ⟨hk.1, hk.2.1, hk.2.2 fun _ _ _ _ h ↦ h.elim⟩

/-- The frame word `[rsp+64]` unwritten: the remembered generation of the park. -/
theorem XIn.rem64 (h : XIn L m0 K tb d0 pc0 m S' cs l) (hu : unwr S' [64] = true) :
    frRem l = frRem ⟨d0, pc0⟩ := by
  unfold frRem; rw [h.sp]; exact wordOf_congr fun j hj ↦ h.word (by omega) hu j hj

/-- **A frame word the run loaded** is the entry's word there. -/
theorem XIn.load (h : XIn L m0 K tb d0 pc0 m S' cs l) {o : Nat} (ho : o + 8 ≤ 72) :
    (Sym.load 0 o 8).eval (bE L d0) = BitVec.ofNat 64 (wordOf d0.dmem (rspOf d0 + BitVec.ofNat 64 o) 8) :=
  DrainWalk.load_word ⟨fun j hj ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; exact h.ok.2.2.2.2.1 (o + j) (by omega), rfl⟩

/-- **A register the run loaded from an unwritten frame word holds it at the exit.** -/
theorem XIn.loaded (h : XIn L m0 K tb d0 pc0 m S' cs l) {r : Reg64} {o : Nat} (ho : o + 8 ≤ 72)
    (hr : S'.reg r = some (.load 0 o 8)) (hu : unwr S' [o] = true) :
    WordAt l.data.dmem (rspOf l.data + BitVec.ofNat 64 o) 8 (reg l.data r).toNat := by
  rw [h.ev hr, h.load ho, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ((wordOf_lt_pow _ _ 8).trans_eq (by norm_num)), h.sp]
  refine ⟨fun j hj ↦ ?_, (wordOf_congr fun j hj ↦ h.word ho hu j hj)⟩
  rw [h.word ho hu j hj, BitVec.add_assoc, ← BitVec.ofNat_add]; exact h.ok.2.2.2.2.1 (o + j) (by omega)

/-- **The atoms the run sets hold at the exit**, the array's pointer `m0`'s word (`hwp`). -/
theorem XIn.ux (hwp : WordAt m0 (L.p + BitVec.ofNat 64 poolWorkers) 8 L.wp.toNat)
    (h : XIn L m0 K tb d0 pc0 m S' cs l) {as : List Atom} (hx : uxEst as S' = true) :
    ∀ a ∈ as, a.holds L m0 l := fun a ha ↦ by
  have := List.all_eq_true.1 hx a ha
  have hw1 : (Sym.load 1 0 8).eval (bE L d0) = L.wp := by
    refine (DrainWalk.load_word (env := bE L d0) (r := 1) (o := 0) ?_).trans
      (by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq])
    show WordAt d0.dmem (L.p + BitVec.ofNat 64 poolWorkers + BitVec.ofNat 64 0) 8 L.wp.toNat
    rw [BitVec.add_zero]
    exact wordAt_of_agree (fun j hj ↦ h.ro _ (inRange_add _ (by omega) (by omega))) hwp
  cases a with
  | raxWp => simp only [beq_iff_eq] at this; exact (h.ev this).trans hw1
  | rcxWp => simp only [beq_iff_eq] at this; exact (h.ev this).trans hw1
  | rdxF56 => simp only [Bool.and_eq_true, beq_iff_eq] at this; exact h.loaded (by omega) this.1 this.2
  | rsiF56 => simp only [Bool.and_eq_true, beq_iff_eq] at this; exact h.loaded (by omega) this.1 this.2
  | raxF16 => simp only [Bool.and_eq_true, beq_iff_eq] at this; exact h.loaded (by omega) this.1 this.2
  | _ => simp at this

/-- `FrR` kept with R13 and `[rsp+64]`. -/
theorem XIn.fr64 (h : XIn L m0 K tb d0 pc0 m S' cs l) (hu : unwr S' [64] = true)
    (h13 : reg l.data .r13 = reg d0 .r13) (hf : FrR ⟨d0, pc0⟩) : FrR l := by
  unfold FrR; rw [h.sp, h13]; exact wordAt_of_agree (fun j hj ↦ h.word (by omega) hu j hj) hf

end XIn

omit [Host] in
/-- The count's facts of two kinds alike in their references. -/
theorem cnt_of {K K' : LK} (he : K.inc = K'.inc) {s l : MachineState} (hc : CntFact L K s)
    (ht : ∀ {lo hi'}, CntIn L lo hi' s → CntIn L lo hi' l) : CntFact L K' l := by
  unfold CntFact at hc ⊢
  rw [← he]
  split <;> (rename_i h; simp only [h] at hc; exact ht hc)

section XR
variable {tb : BitVec 64} {d0 : MachineData} {pc0 : Int64} {m : DataMem} {S' : SState} {cs : List (SBool × Bool)}
  {l : MachineState}

/-- `idle` → `idleR` (57): `[rsp+64] := R13`. -/
theorem xr_frR (hlay : LayoutApart L) (h : XIn L m0 .idle tb d0 pc0 m S' cs l) (hk : keep0 .idle S' = true)
    (hfe : frEst S' = true) : XOut L m0 .idle .idleR ⟨d0, pc0⟩ l := by
  obtain ⟨hok, -, hcnt⟩ := h.base_ok hlay
  have h13 := h.keep (rs := LK.regs .idle) (by simp only [keep0, Bool.and_eq_true] at hk; exact hk.1) .r13
    (by simp [LK.regs])
  have hw : WordAt l.data.dmem (rspOf d0 + BitVec.ofNat 64 64) 8 (reg l.data .r13).toNat := by
    simp only [frEst, List.all_eq_true, List.mem_range, beq_iff_eq] at hfe
    refine LibcWitness.wordAt_of_write h.mt (bE_reg0 d0) (by omega) (v := .reg .r13) (fun i hi ↦ hfe i hi) ?_
    have e : ((Sym.reg .r13).eval ({ bE L d0 with mem0 := m } : Env)) = reg d0 .r13 := rfl
    rw [e, ← h13]; exact Nat.mod_eq_of_lt (by have := (reg l.data .r13).isLt; simpa using this)
  refine ⟨rfl, hok, cnt_of rfl h.cnt hcnt, ?_, .inl rfl, by simp only [loopRem, h13]⟩
  show FrR l; unfold FrR; rw [h.sp]; exact hw

/-- `idleC2` → `idleH` (85): `R12 := R12 - 16`, the record. -/
theorem xr_recd (hlay : LayoutApart L) (h : XIn L m0 .idleC2 tb d0 pc0 m S' cs l) (hk : keepR [.r13] S' = true)
    (hu : unwr S' [64] = true) (h12 : S'.reg .r12 = some (.bin .add .W64 (.lit 18446744073709551600) (.reg .r12))) :
    XOut L m0 .idleC2 .idleH ⟨d0, pc0⟩ l := by
  obtain ⟨hok, hrec, hcnt⟩ := h.base_ok hlay
  have e13 := h.keep hk .r13 (by simp)
  have e12 : reg l.data .r12 = BitVec.ofNat 64 18446744073709551600 + reg d0 .r12 := by
    rw [h.ev h12]; simp only [Sym.eval, add64]; rfl
  obtain ⟨hfr, hr12⟩ := h.pf
  refine ⟨rfl, hok, cnt_of rfl h.cnt hcnt, ⟨h.fr64 hu e13 hfr, ?_⟩, .inl rfl, by simp only [loopRem, e13]⟩
  rw [e12, hrec]
  rw [hr12]; bv_omega

/-- `park 0` → `park 1` (148): `R13 := R12 + 40`, the parker word. -/
theorem xr_pw (hlay : LayoutApart L) (h : XIn L m0 (.park 0) tb d0 pc0 m S' cs l) (hk : keepR [.r12] S' = true)
    (hu : unwr S' [64] = true) (h13 : S'.reg .r13 = some (.bin .add .W64 (.reg .r12) (.lit 40))) :
    XOut L m0 (.park 0) (.park 1) ⟨d0, pc0⟩ l := by
  obtain ⟨hok, hrec, hcnt⟩ := h.base_ok hlay
  have e12 := h.keep hk .r12 (by simp)
  have e13 : reg l.data .r13 = reg d0 .r12 + 40#64 := by rw [h.ev h13]; simp only [Sym.eval, add64]; rfl
  have p1 : reg d0 .r12 = recOf L ⟨d0, pc0⟩ := h.pf.1
  refine ⟨rfl, hok, cnt_of rfl h.cnt hcnt, ⟨by rw [e12, hrec]; exact p1, fun _ ↦ by rw [e13, hrec, p1],
    by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩, .inl rfl, ?_⟩
  exact h.rem64 hu

/-- `idle12` → `idle` (190, 206): `R13 := R12`. -/
theorem xr_r13 (hlay : LayoutApart L) (h : XIn L m0 .idle12 tb d0 pc0 m S' cs l)
    (h13 : S'.reg .r13 = some (.reg .r12)) : XOut L m0 .idle12 .idle ⟨d0, pc0⟩ l := by
  obtain ⟨hok, -, hcnt⟩ := h.base_ok hlay
  have e13 : reg l.data .r13 = reg d0 .r12 := h.ev h13
  exact ⟨rfl, hok, cnt_of rfl h.cnt hcnt, trivial, .inl rfl, by simp only [loopRem, e13]⟩

/-- `gated` → `gatedJ` (198-200): RAX not closed (its sign clear on the path), `RCX := RAX + 1`. -/
theorem xr_join (hlay : LayoutApart L) (h : XIn L m0 .gated tb d0 pc0 m S' cs l) (hk : keepR [.r12, .rax] S' = true)
    (hcx : S'.reg .rcx = some (.bin .add .W64 (.reg .rax) (.lit 1)))
    (hcs : cs.contains (.msb .W64 (.bin .and .W64 (.reg .rax) (.reg .rax)), false) = true) :
    XOut L m0 .gated .gatedJ ⟨d0, pc0⟩ l := by
  obtain ⟨hok, -, hcnt⟩ := h.base_ok hlay
  have e12 := h.keep hk .r12 (by simp)
  have eax := h.keep hk .rax (by simp)
  have ecx : reg l.data .rcx = reg d0 .rax + 1#64 := by rw [h.ev hcx]; simp only [Sym.eval, add64]; rfl
  have hs := h.cs _ (List.elem_iff.1 hcs)
  have hms : (reg d0 .rax).msb = false := by
    simp only [SBool.eval, Sym.eval, and64, BitVec.and_self] at hs; exact hs
  refine ⟨rfl, hok, cnt_of rfl h.cnt hcnt, ⟨?_, by rw [ecx, eax]⟩, .inl rfl, by simp only [loopRem, e12]⟩
  rw [eax]
  have := BitVec.msb_eq_false_iff_two_mul_lt.1 hms
  unfold Gen.closedBit; omega

/-- `gated` → `idle12` (199 to 190): the entry word closed, the phase `idle`. -/
theorem xr_toIdle (hlay : LayoutApart L) (h : XIn L m0 .gated tb d0 pc0 m S' cs l) (hk : keepR [.r12] S' = true) :
    XOut L m0 .gated .idle12 ⟨d0, pc0⟩ l := by
  obtain ⟨hok, -, hcnt⟩ := h.base_ok hlay
  have e12 := h.keep hk .r12 (by simp)
  exact ⟨rfl, hok, cnt_of rfl h.cnt hcnt, trivial, .inr ⟨rfl, rfl⟩, by simp only [loopRem, e12]⟩

/-- `park 2` → `park 9` (163-172): the futex arguments (`parkEst`). -/
theorem xr_park9 (hlay : LayoutApart L) (h : XIn L m0 (.park 2) tb d0 pc0 m S' cs l)
    (hk : keep0 (.park 2) S' = true) (hu : unwr S' [64, 24] = true) (hp : parkEst S' = true) :
    XOut L m0 (.park 2) (.park 9) ⟨d0, pc0⟩ l := by
  obtain ⟨hok, hrec, hcnt⟩ := h.base_ok hlay
  have hk' : keepR (LK.regs (.park 2)) S' = true := by simp only [keep0, Bool.and_eq_true] at hk; exact hk.1
  have e12 := h.keep hk' .r12 (by simp [LK.regs])
  have e13 := h.keep hk' .r13 (by simp [LK.regs])
  simp only [parkEst, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range] at hp
  obtain ⟨⟨⟨⟨h8, hdi⟩, hsi⟩, hdx⟩, hfw⟩ := hp
  obtain ⟨p1, p2, p3, -⟩ := h.pf
  have hf24 := nf_true (K := .park 2) h.ok h.pf h.ro .f24 rfl
  refine ⟨rfl, hok, cnt_of rfl h.cnt hcnt, ⟨by rw [e12, hrec]; exact p1, fun _ ↦ by rw [e13, hrec]; exact p2 (by omega),
    fun _ ↦ ?_, by omega, fun _ ↦ ?_, fun _ j hj ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩, .inl rfl, ?_⟩
  · rw [h.sp]; exact wordAt_of_agree (fun j hj ↦ h.word (by omega) (unwr_of hu (by simp)) j hj) (p3 (by omega))
  · rw [h.ev h8]; simp [Sym.eval, SBool.eval, hf24]
  · rw [h.sp, h.ej.mem 0 _ 72 (bE_reg0 d0) j (by omega)]
    simp only [memByte, hfw j hj]
    interval_cases j <;> simp only [Sym.eval] <;> decide
  · rw [h.ev hdi]; rfl
  · rw [h.ev hsi, e13]; rfl
  · rw [h.ev hdx]; rfl
  · exact h.rem64 (unwr_of hu (by simp))

/-- `idleZ` → `idleRZ` (90): `R13 := [rsp+64]`. -/
theorem xr_frLd (hlay : LayoutApart L) (h : XIn L m0 .idleZ tb d0 pc0 m S' cs l)
    (h13 : S'.reg .r13 = some (.load 0 64 8)) (hz : S'.flags.zf = some .flagZF) (hu : unwr S' [64] = true) :
    XOut L m0 .idleZ .idleRZ ⟨d0, pc0⟩ l := by
  obtain ⟨hok, -, hcnt⟩ := h.base_ok hlay
  have hzf : l.data.status.zf = d0.status.zf := by
    have := bm_flag (f := .zf) h.ej hz; simpa [Fl.get, SBool.eval, bE, Env.ofMachine] using this
  have hw := h.loaded (by omega) h13 hu
  refine ⟨rfl, hok, cnt_of rfl h.cnt hcnt, ⟨hw, hzf.trans h.pf⟩, .inl rfl, ?_⟩
  simp only [loopRem]
  rw [← hw.2]; exact h.rem64 hu

/-- `park 1` → `park 2` (157): `[rsp+24] := 0`. -/
theorem xr_z24 (hlay : LayoutApart L) (h : XIn L m0 (.park 1) tb d0 pc0 m S' cs l)
    (hk : keepR [.r12, .r13] S' = true) (hu : unwr S' [64] = true)
    (hz : ∀ j < 8, findWrite 0 (24 + j) S'.mem = some (.lit 0, j)) :
    XOut L m0 (.park 1) (.park 2) ⟨d0, pc0⟩ l := by
  obtain ⟨hok, hrec, hcnt⟩ := h.base_ok hlay
  have e12 := h.keep hk .r12 (by simp)
  have e13 := h.keep hk .r13 (by simp)
  obtain ⟨p1, p2, -⟩ := h.pf
  have hw : WordAt l.data.dmem (rspOf d0 + BitVec.ofNat 64 24) 8 0 :=
    LibcWitness.wordAt_of_write h.mt (bE_reg0 d0) (by omega) (v := .lit 0) hz (by simp [Sym.eval])
  refine ⟨rfl, hok, cnt_of rfl h.cnt hcnt, ⟨by rw [e12, hrec]; exact p1, fun _ ↦ by rw [e13, hrec]; exact p2 le_rfl,
    fun _ ↦ by rw [h.sp]; exact hw, by omega, by omega, by omega, by omega, by omega, by omega⟩, .inl rfl, ?_⟩
  exact h.rem64 hu

/-- **An exit rule's check gives the facts of the place it goes to.** -/
theorem xr_sound (hlay : LayoutApart L) {K K' : LK} (x : XR) (hx : x.ok K S' cs K' = true)
    (h : XIn L m0 K tb d0 pc0 m S' cs l) : XOut L m0 K K' ⟨d0, pc0⟩ l := by
  cases x <;> simp only [XR.ok, Bool.and_eq_true, beq_iff_eq] at hx
  · obtain ⟨⟨⟨rfl, rfl⟩, hk⟩, hfe⟩ := hx; exact xr_frR hlay h hk hfe
  · obtain ⟨⟨⟨⟨rfl, rfl⟩, hk⟩, hu⟩, h12⟩ := hx; exact xr_recd hlay h hk hu h12
  · obtain ⟨⟨⟨⟨rfl, rfl⟩, hk⟩, hu⟩, h13⟩ := hx; exact xr_pw hlay h hk hu h13
  · obtain ⟨⟨⟨⟨rfl, rfl⟩, hk⟩, hu⟩, hp⟩ := hx; exact xr_park9 hlay h hk hu hp
  · obtain ⟨⟨rfl, rfl⟩, h13⟩ := hx; exact xr_r13 hlay h h13
  · obtain ⟨⟨⟨⟨rfl, rfl⟩, hk⟩, hcx⟩, hcs⟩ := hx; exact xr_join hlay h hk hcx hcs
  · obtain ⟨⟨rfl, rfl⟩, hk⟩ := hx; exact xr_toIdle hlay h hk
  · obtain ⟨⟨⟨⟨rfl, rfl⟩, h13⟩, hz⟩, hu⟩ := hx; exact xr_frLd hlay h h13 hz hu
  · simp only [List.all_eq_true, List.mem_range, beq_iff_eq] at hx
    obtain ⟨⟨⟨⟨rfl, rfl⟩, hk⟩, hu⟩, hz⟩ := hx; exact xr_z24 hlay h hk hu hz

end XR

variable {lib : Int64 → Prop} {G : Type} {Call : LibCalls G}
  {Spawn : BitVec 64 → G → MachineState → G → MachineState → Option (Thr MachineState) → Prop}

/-- **Where a block's step lands**: at a place of the block with its fact, or out at a place outside the blocks with
no atoms, with the facts of its kind, the phase a step from the entry `s0`'s and its remembered generation. -/
def BOut (L : PoolLayout) (m0 : DataMem) (k : Nat) (b : Blk) (tb : BitVec 64) (l s0 : MachineState) : Prop :=
  (∃ J', b.e < J' ∧ J' ≤ b.last ∧ l.pc = Host.addrOf (k + J') ∧ BFact L m0 b J' tb l s0) ∨
    ∃ J', J' < wCode.length ∧ l.pc = Host.addrOf (k + J') ∧ UX L m0 J' l ∧ blkAt J' = none ∧
      XOut L m0 b.kind (lk J') s0 l

/-- **A move on `X64.arch` the executor steps**, its writes in `F`: its end as the executor says, memory off `F` as
it was, its entries on `F`. -/
theorem sym_movesW (hp : Placed wCode k) {J : Nat} {S S' : SState} {x : Exit} (hq : opAt wCode J S = some (S', x))
    (hx : ∀ l, x ≠ .call l) {env : Env} (hwf : env.WFRo) {F : BitVec 64 → Prop} (hWF : ∀ q, env.Wr q → F q)
    (hWr : ∀ a, Written env S' a → F a) {s : MachineState} {m : DataMem} (hm0 : env.mem0 = m)
    (hm : Match env S { s.data with dmem := m }) (hpc : s.pc = Host.addrOf (k + J)) (hnl : ¬ lib s.pc)
    {tb : BitVec 64} {g g' : G} {l : MachineState} {es : List Ent}
    (hmv : Moves (arch lib Call Spawn) tb g (s, m) g' (l, es)) :
    Match env S' l.data ∧ PcOk env x (Host.addrOf (k + J + 1)) l ∧ (∀ a, ¬ F a → l.data.dmem.get? a = m.get? a) ∧
      ∀ e ∈ es, ∀ y ∈ e.bytes, F y.1 := by
  have hst := stepS_of_step1Acc (opStep hp hq hwf hm fun l h ↦ absurd h (hx l))
  have hv : view s m = ⟨{ s.data with dmem := m }, Host.addrOf (k + J)⟩ := by simp [view, hpc]
  have h1 : stepS Host.exe (view s m) fun st _ ws ↦ (Match env S' st.data ∧
      PcOk env x (Host.addrOf (k + J + 1)) st) ∧ ∀ sp ∈ ws, ∀ a ∈ addrs sp, F a := by
    rw [hv]; exact stepS.mono (fun _ _ ws h ↦ ⟨h.1, fun sp hsp a ha ↦
      hWF a (h.2 sp hsp a (mem_addrs ha).1 (mem_addrs ha).2)⟩) hst
  obtain ⟨hm', hpc'⟩ := hmv.2 (fun _ y ↦ Match env S' y.1.data ∧ PcOk env x (Host.addrOf (k + J + 1)) y.1)
    (.inr ⟨hnl, by change stepS Host.exe (view s m) _; exact stepS.mono (fun st _ _ h _ _ ↦ h.1) h1⟩)
  have hd : ∀ st : MachineState, Match env S' st.data → ∀ a, ¬ F a → st.data.dmem.get? a = m.get? a :=
    fun st h a ha ↦ (Sym.Match.get?_mem0_ro h hwf fun hw ↦ ha (hWr a hw)).trans (by rw [hm0])
  have hq' := quiet_moves (Trk := fun a ↦ ¬ F a) hnl (stepS.mono (fun st _ ws h ↦
    ⟨fun sp hsp a ha hn ↦ hn (h.2 sp hsp a ha), fun a ha ↦ hd st h.1.1 a ha⟩) h1) hmv
  exact ⟨hm', hpc', hd l hm', fun e he y hy ↦ Classical.byContradiction (hq' e he y hy)⟩

/-- **One step `J` of the block `b` from its entry `d0`**, the view `m` (its writes as the state's, its reads the
entry's): the entries on the frame; to the next place with its fact, or out to a place with the facts of its kind,
the phase and the remembered generation of the entry. -/
theorem bcore (hp : Placed wCode k) (hnw : NoWrap L.p poolBytes)
    (hm0 : Mapped m0 (L.p + BitVec.ofNat 64 poolWorkers) 16)
    (hwp : WordAt m0 (L.p + BitVec.ofNat 64 poolWorkers) 8 L.wp.toNat) (hlay : LayoutApart L) {b : Blk} (hb : b ∈ wBlocks)
    {J : Nat} (hJ1 : b.e ≤ J) (hJ2 : J < b.stop) {tb : BitVec 64} {s : MachineState} {m : DataMem}
    {d0 : MachineData} {pc0 : Int64} (hth0 : LoopTh L tb ⟨d0, pc0⟩) (hok : LoopOk L m0 ⟨d0, pc0⟩)
    (hc : CntFact L b.kind ⟨d0, pc0⟩) (hpf : PlaceFact L b.kind ⟨d0, pc0⟩) (hro : RoArr L m0 d0.dmem)
    (hfo : FrOk L (rspOf d0)) (he0 : BM (bE L d0) bS0 d0)
    (hpre : Match { bE L d0 with mem0 := m } (bS b J) { s.data with dmem := m })
    (hag : MemAgW (bE L d0) m (bS b J).mem) (hcs : ∀ c ∈ bC b J, c.1.eval (bE L d0) = c.2)
    (hmr : RoArr L m0 m) (hmf : Mapped m (rspOf d0) 72)
    (hpv : ∀ q, x64Pv L tb q → ¬ InRange (rspOf d0) 72 q → m.get? q = d0.dmem.get? q)
    (hpc : s.pc = Host.addrOf (k + J)) (hnl : ¬ lib s.pc) {g g' : G} {l : MachineState} {es : List Ent}
    (hmv : Moves (arch lib Call Spawn) tb g (s, m) g' (l, es)) :
    (∀ e ∈ es, ∀ y ∈ e.bytes, ∃ i < 72, y.1 = rspOf d0 + BitVec.ofNat 64 i) ∧ BOut L m0 k b tb l ⟨d0, pc0⟩ := by
  obtain ⟨hF, -, -, -, -, -, -, -⟩ := blk_head hb
  have hst := blk_step hb hJ1 hJ2
  obtain ⟨hwf, hWF⟩ := bE_wf hnw hm0 hfo hmf hmr
  have hfr : ∀ q, InRange (rspOf d0) 72 q ↔ ∃ i < 72, q = rspOf d0 + BitVec.ofNat 64 i := fun q ↦
    ⟨inRange_frame, fun ⟨i, hi, hq⟩ ↦ hq ▸ inRange_add _ hi (by omega)⟩
  -- the step, its writes on the frame
  have hgo : ∀ {S' : SState} {x : Exit}, opAt wCode J (bS b J) = some (S', x) → (∀ l, x ≠ .call l) →
      symOk S' = true → shapeOk S' = true →
      Match { bE L d0 with mem0 := m } S' l.data ∧ PcOk { bE L d0 with mem0 := m } x (Host.addrOf (k + J + 1)) l ∧
        (∀ a, ¬ InRange (rspOf d0) 72 a → l.data.dmem.get? a = m.get? a) ∧
        ∀ e ∈ es, ∀ y ∈ e.bytes, ∃ i < 72, y.1 = rspOf d0 + BitVec.ofNat 64 i := fun hq hx hok' hsh ↦ by
    obtain ⟨h1, h2, h3, h4⟩ := sym_movesW (F := fun q ↦ ∃ i < 72, q = rspOf d0 + BitVec.ofNat 64 i) hp hq hx hwf hWF
      (fun a h ↦ written_frame hok' hsh hfo h) rfl hpre hpc hnl hmv
    exact ⟨h1, h2, fun a ha ↦ h3 a fun h ↦ ha ((hfr a).2 h), h4⟩
  -- the state after it over the entry's memory
  have hbm : ∀ {S' : SState}, Match { bE L d0 with mem0 := m } S' l.data → (bS b J).mem <:+ S'.mem →
      symOk S' = true → shapeOk S' = true → BM (bE L d0) S' l.data := fun hm hsuf hok' hsh ↦
    match_bm hm hag hsuf hok' (shape_regions hsh).1
  have hrsp : ∀ {S' : SState} {K : LK}, keep0 K S' = true → BM (bE L d0) S' l.data →
      rspOf l.data = rspOf d0 := fun {S' K} hk hb' ↦ by
    simp only [keep0, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hk
    have h := hb'.regs .rsp (.ptr 0 0) (hk.1 .rsp (by simp [LK.regs]))
    simp [Sym.eval, Env.base, bE, Env.ofMachine] at h
    exact h
  have hoff : ∀ (hl : ∀ a, ¬ InRange (rspOf d0) 72 a → l.data.dmem.get? a = m.get? a),
      ∀ q, x64Pv L tb q → ¬ InRange (rspOf d0) 72 q → l.data.dmem.get? q = d0.dmem.get? q :=
    fun hl q hq hnf ↦ (hl q hnf).trans (hpv q hq hnf)
  -- into the block
  have hin : ∀ {S' : SState}, S' = bS b (J + 1) → J + 1 ≤ b.last → (bS b J).mem <:+ S'.mem →
      Match { bE L d0 with mem0 := m } S' l.data → (∀ a, ¬ InRange (rspOf d0) 72 a → l.data.dmem.get? a = m.get? a) →
      (∀ c ∈ bC b (J + 1), c.1.eval (bE L d0) = c.2) → BFact L m0 b (J + 1) tb l ⟨d0, pc0⟩ :=
    fun hS hJ hsuf hm hl hc' ↦ by
      subst hS
      obtain ⟨-, -, -, hok', hsh, hk, hu⟩ := blk_place hb (j := J + 1) (by omega) hJ
      have hb' := hbm hm hsuf hok' hsh
      have hsp := hrsp hk hb'
      refine ⟨hok, hc, hpf, hro, hfo, hth0, loopTh_words hth0 hsp fun o ho j hj ↦ ?_, he0, hb', hc', hoff hl⟩
      have hu' := unwr_of hu (o := o) (by simp at ho ⊢; omega)
      exact bm_word hb' (by simp at ho; omega) hu' j hj
  -- out of the block
  have hout : ∀ {S' : SState} {J' : Nat} {cs : List (SBool × Bool)}, bExit b.kind S' cs J' = true →
      (bS b J).mem <:+ S'.mem → Match { bE L d0 with mem0 := m } S' l.data →
      (∀ a, ¬ InRange (rspOf d0) 72 a → l.data.dmem.get? a = m.get? a) → (∀ c ∈ cs, c.1.eval (bE L d0) = c.2) →
      l.pc = Host.addrOf (k + J') → ∃ J', J' < wCode.length ∧ l.pc = Host.addrOf (k + J') ∧ UX L m0 J' l ∧
        blkAt J' = none ∧ XOut L m0 b.kind (lk J') ⟨d0, pc0⟩ l := by
    intro S' J' cs hx hsuf hm hl hcs' hpcl
    simp only [bExit, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Option.isNone_iff_eq_none,
      Bool.or_eq_true] at hx
    obtain ⟨⟨⟨⟨⟨⟨⟨hJ', hux⟩, hbl⟩, hok'⟩, hkb⟩, hsh⟩, hu⟩, hcase⟩ := hx
    have hb' := hbm hm hsuf hok' hsh
    have hX : XIn L m0 b.kind tb d0 pc0 m S' cs l :=
      ⟨hth0, hok, hc, hpf, hro, he0, hb', hm, hcs', hkb, hu, hoff hl⟩
    refine ⟨J', hJ', hpcl, hX.ux hwp hux, hbl, ?_⟩
    rcases hcase with ⟨⟨⟨hK, hk⟩, hk'⟩, hu'⟩ | hx
    · obtain ⟨hr, hf⟩ := bkeepBM (pc := l.pc) (pc' := pc0) he0 hk' hb'
      -- the facts of `lk J'` at the entry
      obtain ⟨hc', hpf', hpo, hrm, hF'⟩ : CntFact L (lk J') ⟨d0, pc0⟩ ∧ PlaceFact L (lk J') ⟨d0, pc0⟩ ∧
          phOf (lk J') ⟨d0, pc0⟩ = phOf b.kind ⟨d0, pc0⟩ ∧ loopRem (lk J') ⟨d0, pc0⟩ = loopRem b.kind ⟨d0, pc0⟩ ∧
          (lk J').isF := by
        rcases hK with h | h
        · rw [h]; exact ⟨hc, hpf, rfl, rfl, hF⟩
        · obtain ⟨a1, a2, a3, a4⟩ := facts_weak h hc hpf
          refine ⟨a1, a2, a3, a4, ?_⟩
          rcases LK.weak_iff h with ⟨-, h'⟩ | ⟨-, h'⟩ | ⟨a, b, -, h', -⟩ <;> rw [h'] <;> rfl
      have hw' : ∀ o ∈ 8 :: 16 :: (lk J').fro, ∀ j < 8,
          l.data.dmem.get? (rspOf d0 + BitVec.ofNat 64 o + BitVec.ofNat 64 j) =
            d0.dmem.get? (rspOf d0 + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := fun o ho j hj ↦ by
        simp only [List.mem_cons] at ho
        rcases ho with rfl | rfl | ho
        · exact hX.word (by omega) (unwr_of hu (by simp)) j hj
        · exact hX.word (by omega) (unwr_of hu (by simp)) j hj
        · have : o + 8 ≤ 72 := by
            cases h : lk J' <;> rw [h] at ho <;> simp [LK.fro] at ho <;> omega
          exact hX.word this (unwr_of hu' ho) j hj
      obtain ⟨k1, k2, k3, k4, k5⟩ := facts_keepP (K := lk J') (s := ⟨d0, pc0⟩) (l := l) hlay hth0 hr hf
        (hoff hl) hw' (hX.sp ▸ bm_mapped hb' hok.2.2.2.2.1) hok hc' hpf'
      exact ⟨hF', k1, k2, k3, .inl (k4.trans hpo), k5.trans hrm⟩
    · obtain ⟨x, -, hx⟩ := List.any_eq_true.1 hx
      exact xr_sound hlay x hx hX
  have hxok : ∀ {S' : SState} {J' : Nat} {cs : List (SBool × Bool)}, bExit b.kind S' cs J' = true →
      symOk S' = true ∧ shapeOk S' = true :=
    fun h ↦ by simp only [bExit, Bool.and_eq_true] at h; exact ⟨h.1.1.1.1.2, h.1.1.2⟩
  -- the next place after the fall-through: in the block or out
  have hnext : ∀ {S' : SState} {x : Exit} (cs : List (SBool × Bool)), opAt wCode J (bS b J) = some (S', x) →
      (∀ l, x ≠ .call l) → (bS b J).mem <:+ S'.mem →
      (if J + 1 ≤ b.last then (S' == bS b (J + 1) && symOk S' && keep0 b.kind S' && shapeOk S' &&
          unwr S' (8 :: 16 :: 56 :: b.kind.fro)) && bC b (J + 1) == cs else bExit b.kind S' cs (J + 1)) = true →
      (∀ c ∈ cs, c.1.eval (bE L d0) = c.2) →
      (∀ st : MachineState, PcOk { bE L d0 with mem0 := m } x (Host.addrOf (k + J + 1)) st →
        st.pc = Host.addrOf (k + J + 1)) →
      (∀ e ∈ es, ∀ y ∈ e.bytes, ∃ i < 72, y.1 = rspOf d0 + BitVec.ofNat 64 i) ∧ BOut L m0 k b tb l ⟨d0, pc0⟩ :=
      fun cs hq hx hsuf hn hcs' hpf1 ↦ by
    split at hn
    · rename_i hJ
      simp only [Bool.and_eq_true, beq_iff_eq] at hn
      obtain ⟨⟨⟨⟨⟨hS, hok'⟩, -⟩, hsh⟩, -⟩, hC⟩ := hn
      obtain ⟨hm, hpcl, hl, hes⟩ := hgo hq hx hok' hsh
      exact ⟨hes, .inl ⟨J + 1, by omega, hJ, hpf1 l hpcl, hin hS hJ hsuf hm hl (hC ▸ hcs')⟩⟩
    · obtain ⟨hm, hpcl, hl, hes⟩ := hgo hq hx (hxok hn).1 (hxok hn).2
      exact ⟨hes, .inr (hout hn hsuf hm hl hcs' (hpf1 l hpcl))⟩
  -- an edge out to a label
  have hlab : ∀ {S' : SState} {x : Exit} {lab : Label} (cs : List (SBool × Bool)),
      opAt wCode J (bS b J) = some (S', x) → (∀ l, x ≠ .call l) → (bS b J).mem <:+ S'.mem →
      (match labelIdx lab with | some J' => bExit b.kind S' cs J' | none => false) = true →
      (∀ c ∈ cs, c.1.eval (bE L d0) = c.2) →
      (∀ st : MachineState, PcOk { bE L d0 with mem0 := m } x (Host.addrOf (k + J + 1)) st →
        st.pc = Kraken.label! lab) →
      (∀ e ∈ es, ∀ y ∈ e.bytes, ∃ i < 72, y.1 = rspOf d0 + BitVec.ofNat 64 i) ∧ BOut L m0 k b tb l ⟨d0, pc0⟩ :=
      fun cs hq hx hsuf hn hcs' hpf1 ↦ by
    split at hn
    · rename_i J' hlj
      obtain ⟨hm, hpcl, hl, hes⟩ := hgo hq hx (hxok hn).1 (hxok hn).2
      exact ⟨hes, .inr (hout hn hsuf hm hl hcs' ((hpf1 l hpcl).trans (Placed.label hp (labelIdx_spec hlj))))⟩
    · cases hn
  simp only [bStepOk] at hst
  split at hst
  · rename_i S' x hq
    simp only [Bool.and_eq_true, List.isSuffixOf_iff_suffix] at hst
    obtain ⟨hsuf, hst⟩ := hst
    cases x with
    | fall => exact hnext _ hq (fun _ h ↦ by cases h) hsuf hst hcs fun st h ↦ h
    | jump lab => exact hlab _ hq (fun _ h ↦ by cases h) hsuf hst hcs fun st h ↦ h
    | cond c lab =>
      simp only [Bool.and_eq_true, Bool.or_eq_true] at hst
      obtain ⟨⟨hsafe, hn⟩, hwhy⟩ := hst
      have hsw : c.eval { bE L d0 with mem0 := m } = c.eval (bE L d0) := sbeval_swap hag c hsafe
      by_cases hce : c.eval (bE L d0) = true
      · have hcs' : ∀ c' ∈ bC b J ++ [(c, true)], c'.1.eval (bE L d0) = c'.2 := fun c' hc' ↦ by
          rcases List.mem_append.1 hc' with h | h
          · exact hcs c' h
          · simp only [List.mem_singleton] at h; subst h; exact hce
        rcases hwhy with hoffc | hout'
        · have hnf : ∀ f ∈ b.facts, f.sb.eval (bE L d0) = true := fun f hf ↦
            nf_true hok hpf hro f (List.all_eq_true.1 (blk_head hb).2.2.2.2.2.2.2 f hf)
          rw [offBy_sound hnf hoffc] at hce; cases hce
        · exact hlab _ hq (fun _ h ↦ by cases h) hsuf hout' hcs' fun st h ↦ by
            simp only [PcOk, hsw, hce, ↓reduceIte] at h; exact h
      · refine hnext _ hq (fun _ h ↦ by cases h) hsuf hn (fun c' hc' ↦ ?_) fun st h ↦ by
          simp only [PcOk, hsw, hce, Bool.false_eq_true, ↓reduceIte] at h; exact h
        rcases List.mem_append.1 hc' with h | h
        · exact hcs c' h
        · simp only [List.mem_singleton] at h; subst h; simpa using hce
    | call _ => simp at hst
    | ret _ => simp at hst
  · simp at hst

/-- A state of the run keeps RSP if it keeps the footprint. -/
theorem bm_rsp {d x : MachineData} {S : SState} {K : LK} (hk : keep0 K S = true) (hb : BM (bE L d) S x) :
    rspOf x = rspOf d := by
  simp only [keep0, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at hk
  have h := hb.regs .rsp (.ptr 0 0) (hk.1 .rsp (by simp [LK.regs]))
  simp [Sym.eval, Env.base, bE, Env.ofMachine] at h
  exact h

theorem bm_of_match {env : Env} {S : SState} {x : MachineData} (h : Match env S x) : BM env S x :=
  ⟨h.regs, h.flags, h.mem, h.df⟩

omit [Host] in
/-- No write of a block's state is in region 1. -/
theorem findWrite_one {S : SState} (hok : symOk S = true) (i : Nat) : findWrite 1 i S.mem = none := by
  have hw : ∀ w ∈ S.mem, w.r = 0 := fun w h ↦ ((symOk_terms hok).2.2.1 w h).1.1
  generalize S.mem = W at hw
  induction W with
  | nil => rfl
  | cons w W ih =>
    have h0 := hw w List.mem_cons_self
    simp only [findWrite, h0, show (0 : Nat) ≠ 1 by decide, false_and, ↓reduceIte]
    exact ih fun w' hw' ↦ hw w' (List.mem_cons_of_mem _ hw')

omit [Host] in
theorem fro_le {K : LK} {o : Nat} (h : o ∈ 8 :: 16 :: 56 :: K.fro) : o + 8 ≤ 72 := by
  simp only [List.mem_cons] at h
  rcases h with rfl | rfl | rfl | h
  · omega
  · omega
  · omega
  · cases K <;> simp [LK.fro] at h <;> omega

/-- **The phase and remembered generation at a block's place are the entry's.** -/
theorem bf_ph (hlay : LayoutApart L) {b : Blk} (hb : b ∈ wBlocks) {j : Nat} (h1 : b.e < j) (h2 : j ≤ b.last)
    {tb : BitVec 64} {l s0 : MachineState} (h : BFact L m0 b j tb l s0) :
    phOf b.kind l = phOf b.kind s0 ∧ loopRem b.kind l = loopRem b.kind s0 := by
  obtain ⟨-, -, -, -, -, hk, hu⟩ := blk_place hb h1 h2
  have hrf : (∀ r ∈ b.kind.regs, reg l.data r = reg s0.data r) ∧
      ∀ f ∈ b.kind.fls, f.get ⟨l.data, l.pc⟩ = f.get ⟨s0.data, s0.pc⟩ := bkeepBM h.e0 hk h.ej
  have hsp : rspOf l.data = rspOf s0.data := bm_rsp hk h.ej
  have hfw : ∀ o ∈ 8 :: 16 :: b.kind.fro, ∀ j < 8,
      l.data.dmem.get? (rspOf s0.data + BitVec.ofNat 64 o + BitVec.ofNat 64 j) =
        s0.data.dmem.get? (rspOf s0.data + BitVec.ofNat 64 o + BitVec.ofNat 64 j) := fun o ho j hj ↦ by
    have ho' : o ∈ 8 :: 16 :: 56 :: b.kind.fro := by simp only [List.mem_cons] at ho ⊢; tauto
    exact bm_word h.ej (fro_le ho') (unwr_of hu ho') j hj
  exact (facts_keepP (s := s0) hlay h.th0 hrf.1 hrf.2 h.pv hfw (hsp ▸ bm_mapped h.ej h.ok.2.2.2.2.1)
    h.ok h.cnt h.pf).2.2.2

omit [Host] in
theorem LK.remC_ne {K : LK} (h : K.isF = true) : K.remC ≠ 0 := by cases K <;> simp_all [LK.isF, LK.remC]

/-- **The array's pointer and length in a view at any phase are `m0`'s** (`RoAg` of the phase's read-only bytes). -/
theorem roArr_of {p : Ph} {m : DataMem}
    (hro : Gen.RoAg x64Rd (x64ClsB L k m0 Rx O) ((x64ClsB L k m0 Rx O).roOf p) m) : RoArr L m0 m := fun x hx ↦ by
  refine hro x ?_
  unfold Gen.Cls.roOf
  split
  · exact .inl hx
  · exact .inl (.inl (.inl hx))

/-- **`Classified.ev` at every step of every block** on `x64ClsB`: the block's facts carry the step by the
executor alone. -/
theorem ev_blk (hp : Placed wCode k) (hnw : NoWrap L.p poolBytes)
    (hm0 : Mapped m0 (L.p + BitVec.ofNat 64 poolWorkers) 16)
    (hwp : WordAt m0 (L.p + BitVec.ofNat 64 poolWorkers) 8 L.wp.toNat) (hlay : LayoutApart L) {b : Blk} (hb : b ∈ wBlocks)
    {J : Nat} (hJ1 : b.e ≤ J) (hJ2 : J < b.stop) {P : Gen.Site} {tb : BitVec 64} {g g' : G} {s l : MachineState}
    {m : DataMem} {es : List Ent} {p : Ph}
    (hstk : ∀ s : MachineState, LoopTh L tb s → FrOk L (rspOf s.data)) (hpt : ∀ x, x64Pv L tb x → ¬ P.Trk x)
    (hpc : s.pc = Host.addrOf (k + J)) (hnl : ¬ lib s.pc) (hph : (x64ClsB L k m0 Rx O).ph s = some p)
    (hsm : Gen.SmAg x64Rd (x64ClsB L k m0 Rx O) tb m s)
    (hro : Gen.RoAg x64Rd (x64ClsB L k m0 Rx O) ((x64ClsB L k m0 Rx O).roOf p) m)
    (hmv : Moves (arch lib Call Spawn) tb g (s, m) g' (l, es)) :
    Gen.Ev (arch lib Call Spawn) x64Rd (x64ClsB L k m0 Rx O) P p s m l es := by
  obtain ⟨hF, hlkE, -, hbE, -, hsl, hll, -⟩ := blk_head hb
  have hJl : J < wCode.length := by omega
  obtain ⟨hph1, hrem1, hwk1, hth1⟩ := ph_atB (m0 := m0) (Rx := Rx) (O := O) hp hJl hpc
  have hlkc : (lk J).remC = b.kind.remC := by
    rcases Nat.eq_or_lt_of_le hJ1 with rfl | h
    · rw [hlkE]
    · exact (blk_place hb h (by omega)).2.2.1
  have hne : ∀ K : LK, K.remC ≠ 0 → K ≠ .start ∧ K ≠ .none := fun K h ↦ ⟨by rintro rfl; exact h rfl,
    by rintro rfl; exact h rfl⟩
  have hth : LoopTh L tb s := hth1 tb (hsm.1 (by rw [hph]; simp))
    (hne _ (hlkc ▸ LK.remC_ne hF)).1 (hne _ (hlkc ▸ LK.remC_ne hF)).2
  have hag : ∀ q, x64Pv L tb q → m.get? q = s.data.dmem.get? q := hsm.2
  have hmr : RoArr L m0 m := roArr_of hro
  -- the entry's facts, the state before the step as the run's
  obtain ⟨d0, pc0, hth0, hok0, hc0, hpf0, hro0, hfo, he0, hpre, hag0, hcs, hmf, hpv, hps, hpe, hre⟩ :
      ∃ (d0 : MachineData) (pc0 : Int64), LoopTh L tb ⟨d0, pc0⟩ ∧ LoopOk L m0 ⟨d0, pc0⟩ ∧
        CntFact L b.kind ⟨d0, pc0⟩ ∧ PlaceFact L b.kind ⟨d0, pc0⟩ ∧ RoArr L m0 d0.dmem ∧ FrOk L (rspOf d0) ∧
        BM (bE L d0) bS0 d0 ∧ Match { bE L d0 with mem0 := m } (bS b J) { s.data with dmem := m } ∧
        MemAgW (bE L d0) m (bS b J).mem ∧ (∀ c ∈ bC b J, c.1.eval (bE L d0) = c.2) ∧
        Mapped m (rspOf d0) 72 ∧
        (∀ q, x64Pv L tb q → ¬ InRange (rspOf d0) 72 q → m.get? q = d0.dmem.get? q) ∧
        phOf b.kind s = some p ∧ phOf b.kind s = phOf b.kind ⟨d0, pc0⟩ ∧
        loopRem b.kind s = loopRem b.kind ⟨d0, pc0⟩ := by
    rcases Nat.eq_or_lt_of_le hJ1 with rfl | hJ
    · -- the entry: its place's facts
      simp only [hbE] at hph1
      rw [hph1] at hph
      obtain ⟨-, h1, h2, h3, h4⟩ := facts_of (hlkE ▸ hF) hph
      rw [hlkE] at h2 h3 h4
      obtain ⟨k1, k2, k3, k4, k5⟩ := facts_keep (l := ⟨{ s.data with dmem := m }, s.pc⟩) (K := b.kind) hth
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) hag h1 h2 h3
      have e0 : Match (bE L { s.data with dmem := m }) bS0 { s.data with dmem := m } :=
        match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨by simp [Sym.eval, Env.base, Env.ofMachine, rspOf], by
          show reg s.data .r14 = L.p + BitVec.ofNat 64 poolWorkers + BitVec.ofInt 64 (-576)
          rw [h1.1, BitVec.add_assoc, show BitVec.ofNat 64 poolWorkers + BitVec.ofInt 64 (-576) = 0#64 by decide,
            BitVec.add_zero], trivial⟩ trivial trivial trivial
      have hS0 : bS b b.e = bS0 := by simp [bS, bRun]
      have hC0 : bC b b.e = [] := by simp [bC, bRun]
      refine ⟨{ s.data with dmem := m }, s.pc, loopTh_words hth rfl fun o ho j hj ↦ ?_, k1, k2, k3, hmr,
        hstk s hth, bm_of_match e0, by rw [hS0]; exact e0, fun _ _ _ _ _ _ _ ↦ rfl,
        fun c hc ↦ (by rw [hC0] at hc; cases hc), k1.2.2.2.2.1, fun _ _ _ ↦ rfl, h4, k4.symm, k5.symm⟩
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact hag _ (frame_pv hth (by simp at ho; omega))
    · -- a place of the block: its fact
      obtain ⟨hbl, -, -, hok', hsh, hk, hu⟩ := blk_place hb hJ (by omega)
      simp only [hbl] at hph1
      rw [hph1] at hph
      split at hph
      · next hbf =>
        obtain ⟨tb', s0, hf⟩ := hbf
        obtain rfl := loopTh_uniq hth hf.th
        have hsp : rspOf s.data = rspOf s0.data := bm_rsp hk hf.ej
        have hMA : MemAgW (bE L s0.data) m (bS b J).mem := fun r bb n hr i hi hn ↦ by
          rcases bE_regions hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · rw [hag _ (hsp ▸ frame_pv hth hi), hf.ej.mem 0 _ 72 (bE_reg0 _) i hi]
            simp only [memByte, hn]
          · rw [hmr _ (inRange_add _ hi (by omega))]
            exact (hf.ro _ (inRange_add _ hi (by omega))).symm
        have hw : ∀ (r : Nat) (bb : BitVec 64) (n : Nat), (bE L s0.data).regions[r]? = some (bb, n) → ∀ i < n,
            m.get? (bb + BitVec.ofNat 64 i) = s.data.dmem.get? (bb + BitVec.ofNat 64 i) := fun r bb n hr i hi ↦ by
          rcases bE_regions hr with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
          · exact hag _ (hsp ▸ frame_pv hth hi)
          · rw [hMA 1 _ 16 rfl i hi (findWrite_one hok' i), hf.ej.mem 1 _ 16 rfl i hi]
            simp only [memByte, findWrite_one hok' i]
        obtain ⟨hph2, hrm2⟩ := bf_ph hlay hb hJ (by omega) hf
        refine ⟨s0.data, s0.pc, hf.th0, hf.ok, hf.cnt, hf.pf, hf.ro, hf.fr, hf.e0,
          bm_match hf.ej hMA hw hok' (shape_regions hsh).1 (shape_rg hsh) (shape_regions hsh).2, hMA, hf.cs,
          fun i hi ↦ by rw [hag _ (hsp ▸ frame_pv hth hi)]; exact bm_mapped hf.ej hf.ok.2.2.2.2.1 i hi,
          fun q hq hnf ↦ (hag q hq).trans (hf.pv q hq hnf), hph, hph2, hrm2⟩
      · cases hph
  obtain ⟨hes, hout⟩ := bcore hp hnw hm0 hwp hlay hb hJ1 hJ2 hth0 hok0 hc0 hpf0 hro0 hfo he0 hpre hag0 hcs hmr hmf hpv
    hpc hnl hmv
  have hoff : Gen.Off x64Rd P.Trk es := fun e he x ⟨y, hy, hyx⟩ ↦ by
    obtain ⟨i, hi, hq⟩ := hes e he y hy
    rw [← hyx, hq]; exact hpt _ (frame_pv hth0 hi)
  have hremS : (x64ClsB L k m0 Rx O).rem s = loopRem b.kind ⟨d0, pc0⟩ := by
    rw [hrem1, loopRem_of_remC hlkc (hlkc ▸ LK.remC_ne hF), hre]
  -- the place after it: a step from the entry's phase, the entry's remembered generation
  obtain ⟨J', hJ'l, hpcl, q, hphl, hq, hreml⟩ : ∃ J', J' < wCode.length ∧ l.pc = Host.addrOf (k + J') ∧
      ∃ q, (x64ClsB L k m0 Rx O).ph l = q ∧ PhStep (phOf b.kind ⟨d0, pc0⟩) q ∧
        loopRem (lk J') l = loopRem b.kind ⟨d0, pc0⟩ := by
    rcases hout with ⟨J', h1, h2, hpcl, hbf⟩ | ⟨J', hJ'l, hpcl, hux, hbl', hF', k1, k2, k3, k4, k5⟩
    · have hJ'l : J' < wCode.length := by omega
      obtain ⟨hbl, -, hrc, -⟩ := blk_place hb h1 h2
      obtain ⟨hph', -, -, -⟩ := ph_atB (m0 := m0) (Rx := Rx) (O := O) hp hJ'l hpcl
      obtain ⟨e1, e2⟩ := bf_ph hlay hb h1 h2 hbf
      refine ⟨J', hJ'l, hpcl, _, rfl, .inl ?_, by rw [loopRem_of_remC hrc (hrc ▸ LK.remC_ne hF), e2]⟩
      rw [hph', hbl]
      simp only [show BF L m0 b J' l from ⟨tb, _, hbf⟩, ↓reduceIte, e1]
    · obtain ⟨hph', -, -, -⟩ := ph_atB (m0 := m0) (Rx := Rx) (O := O) hp hJ'l hpcl
      refine ⟨J', hJ'l, hpcl, _, rfl, ?_, k5⟩
      rw [hph', hbl']
      simp only [loopPhT, show UX L m0 J' l from hux, ↓reduceIte]
      rw [loopPh_of (LK.factual_of hF') ⟨k1, k2, k3⟩]
      exact k4
  obtain ⟨-, hrem2, hwk2, -⟩ := ph_atB (m0 := m0) (Rx := Rx) (O := O) hp hJ'l hpcl
  rw [← hpe, hps] at hq
  rcases hq with rfl | ⟨he, rfl⟩
  · exact ev_stay (phOf_cases hps) hphl (by rw [hrem2, hremS, hreml]) (by rw [hwk2, hwk1]) hoff
  · cases he
    exact ⟨⟨by rw [hrem2, hremS, hreml], by rw [hwk2, hwk1]⟩, .inl ⟨.inr hphl, .inl hoff⟩⟩

end

end ProverAsm.Threads.Inv
