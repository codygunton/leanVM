module

public import ProverAsm.Contract.Commit.TransformJobs
public import ProverAsm.Runtime.LocalJob
public import ProverAsm.Runtime.ThereOf
public import ProverAsm.Bus.X64.ProductsInto.Facts
public import ProverAsm.Commit.X64.RunLayers.Kit
public import ProverX64V3Clmul.Ntt.GatheredRun.SrcEffect
import ProverAsm.Heavy

/-!
# `GatheredPass::run`'s job: what its claims read and write

`GJob` names a gathered pass of a source `SrcKind`: a lane-major message, which it stages in batches of 8 residues, as
`transform`'s first pass can do; or the window, in tasks of one residue. `GJob` alone is a pass of the lanes. These are
the facts on its claims' bytes that `LocalJob` asks of a job. They are arithmetic: no code is run.

- `GJob.R`: the bytes that every claim reads and none writes: the environment, the pass, the window's record, the word
  with the window's address, the message or the jump table on the source's tag, the NTT's table, the tables, the
  `tls_index` of `SCRATCH`, and the GOT slots that the closure calls through.
- `GJob.W`: the window's bytes that a claim writes: the rows of its tasks.
- `GJob.claim_apart` (`LocalJob.apart`): a claim writes no byte that a claim on another range writes or reads.
- `GJob.Q`: what a claim leaves: no heap block, and in its rows what `gatheredEff` writes. `GJob.Q.frame` is
  `LocalJob.frame`.
- `GJob.eff_local`: what a claim writes in its bytes depends only on these bytes. For the lanes it does not depend on
  memory (`GJob.eff_in`).
- `GJob.eff_out`: elsewhere it writes nothing, where the window is data memory.
- `GJob.Inv.agree`: what the closure needs of memory depends on the shared bytes, and on the window being mapped.
- `GJob.runClaims_eff`: claims on ranges apart, run one after the other, each write what they write alone.

**`Confined` is false of `gatheredEff`**: `writeWin` writes the window's `held` rows whole. Where a byte of another row
is not data memory it writes `0` there, and `Confined` speaks of every memory. So `eff_out` and `runClaims_eff` ask for
the window as data memory, and take `Confined`'s place.
-/

namespace ProverX64V3Clmul.Ntt.GatheredRun

open NativeRustcX64 LeanVM.Parameters ProverAsm.Runtime
open ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs ProverAsm.Model.Ntt

set_option Elab.async false

@[expose] public section

/-- **Where a gathered pass's rows come from**: a lane-major message; copies of one block of rows, which is a row-major
message (`apart`) or the window's first block; or the window's own rows. -/
inductive SrcKind where
  | lanes
  | copy (apart : Bool)
  | replicas

/-- Copies of the window's first block. -/
@[match_pattern] abbrev SrcKind.inPlace : SrcKind := .copy false

/-- Copies of a row-major message apart from the window. -/
@[match_pattern] abbrev SrcKind.rows : SrcKind := .copy true

/-- A gathered pass of the source `κ`: the geometry, the message and its place, the lanes, whether it streams, and the
addresses of the environment, the pass, the window's record, the table, the word with the window's address, the window's
words, and the table's buffers. The message counts only for `SrcKind.lanes` and `SrcKind.rows`. -/
structure GJob (κ : SrcKind := .lanes) where
  gp : Gathered
  msg : Array K
  msgPtr : BitVec 64
  len : Nat
  nLanes : Nat
  stream : Bool
  env : BitVec 64
  pass : BitVec 64
  win : BitVec 64
  ntt : BitVec 64
  basep : BitVec 64
  w : BitVec 64
  ev : BitVec 64
  tb : BitVec 64

/-- The jump table on the source's tag. -/
def srcTable : Label := ".LJTI627_0"

/-- Its targets, by the tag. -/
def srcArm (i : Nat) : Label :=
  [".LRunClosure0_20", ".LRunClosure0_56", ".LRunClosure0_55", ".LRunClosure0_20"].getD i ""

/-- **The jump table in memory**: four words of 32 bits, each its target's offset from the table. -/
def SrcTableAt [Kraken.Labels] (d : DataMem) : Prop :=
  NoWrap (addrOf srcTable) 16 ∧ ∀ i < 4, ∃ v, WordAt d (addrOf srcTable + BitVec.ofNat 64 (4 * i)) 4 v ∧
    (BitVec.ofNat 32 v).signExtend 64 + addrOf srcTable = addrOf (srcArm i)

namespace GJob

variable {κ : SrcKind}

/-- The pass's source. -/
@[reducible] def src (y : GJob κ) : GSrc :=
  match κ with
  | .lanes => .lanes y.msgPtr y.len y.nLanes
  | .inPlace => .inPlace
  | .rows => .rows y.msgPtr y.len y.gp.numNtts
  | .replicas => .replicas

/-- The residues that a task takes. -/
@[reducible] def batch (_y : GJob κ) : Nat :=
  match κ with
  | .lanes => 8
  | _ => 1

/-- The bytes of the window's words. -/
def winLen (y : GJob κ) : Nat := 8 * (y.gp.held * y.gp.numNtts)

/-- The row of the window's byte `b`. -/
def row (y : GJob κ) (b : Nat) : Nat := y.gp.firstRow + b / 8 / y.gp.numNtts

/-- The task that owns the window's byte `b`. -/
def task (y : GJob κ) (b : Nat) : Nat := y.row b % y.gp.step / y.batch

/-- **The bytes that claim `c` writes**: the window's, in the rows of its tasks. -/
def W (y : GJob κ) (c : Claim) (q : BitVec 64) : Prop :=
  ∃ b < y.winLen, q = y.w + BitVec.ofNat 64 b ∧ c.start ≤ y.task b ∧ y.task b < c.stop

/-- A claim of the pass (`gatheredEff`). -/
def eff (y : GJob κ) (c : Claim) (d : DataMem) : DataMem :=
  gatheredEff y.gp (y.src.model y.msg) y.batch y.w c d

/-- The rows that a pass leaves that stages a lane-major message: its layers on the message's replicas. -/
def out (y : GJob) : Buf := gatheredG y.gp (y.src.model y.msg) fun _ _ => 0

/-- **What claim `c` leaves**, from the memory `d`: no heap block, and in its rows what `gatheredEff` writes. -/
def Q (y : GJob κ) (d : DataMem) (c : Claim) (bs : List (BitVec 64 × Nat)) (M : DataMem) : Prop :=
  bs = [] ∧ ∀ q, y.W c q → M.get? q = (y.eff c d).get? q

/-- The C library's functions that the closure calls through their GOT slots. -/
def gotSyms : List Label := ["memcpy", "memset", "posix_memalign", "free", "__cxa_thread_atexit_impl"]

section
variable [Kraken.Labels]

/-- The regions that every claim reads and none writes. A source in the window has no message. Its code reads the jump
table. -/
def reads (y : GJob κ) : List (BitVec 64 × Nat) :=
  match κ with
  | .lanes => [(y.env, 32), (y.pass, 193), (y.win, windowBytes), (y.basep, 8), (y.msgPtr, 8 * y.len),
      (addrOf scratchTlsIndexLabel, 16)] ++ (nttRegions y.ntt y.ev y.tb y.gp.D ++ tableRegions transformTables)
  | .rows => [(y.env, 32), (y.pass, 193), (y.win, windowBytes), (y.basep, 8), (addrOf srcTable, 16),
      (addrOf scratchTlsIndexLabel, 16), (y.msgPtr, 8 * y.len)] ++
        (nttRegions y.ntt y.ev y.tb y.gp.D ++ tableRegions transformTables)
  | _ => [(y.env, 32), (y.pass, 193), (y.win, windowBytes), (y.basep, 8), (addrOf srcTable, 16),
      (addrOf scratchTlsIndexLabel, 16)] ++ (nttRegions y.ntt y.ev y.tb y.gp.D ++ tableRegions transformTables)

/-- **The bytes that every claim reads and none writes.** -/
def R (y : GJob κ) (q : BitVec 64) : Prop := InRegions y.reads q ∨ ∃ l ∈ gotSyms, InRange (gotAddr l) 8 q

/-- What the source needs of memory: the lane-major message, or the jump table. A row-major message is one block. -/
@[reducible] def SrcInv (y : GJob κ) (d : DataMem) : Prop :=
  match κ with
  | .lanes => KsAt d y.msgPtr y.msg.toList ∧ y.msg.size = y.len
  | .rows => SrcTableAt d ∧ KsAt d y.msgPtr y.msg.toList ∧ y.msg.size = y.len ∧ y.len = y.gp.B * y.gp.numNtts
  | _ => SrcTableAt d

/-- **What the closure needs of memory**: the environment, the pass and the window's record (`GEnvAt`), the table, the
read-only tables, and what the source needs. -/
def Inv (y : GJob κ) (d : DataMem) : Prop :=
  GEnvAt d y.env y.pass y.win y.ntt y.basep y.w y.gp y.src y.stream ∧ NttAt d y.ntt y.ev y.tb y.gp.D ∧
    (∀ t ∈ transformTables, BytesAt d (addrOf t.1) t.2) ∧ y.SrcInv d

end

end GJob

end

public section

variable {κ : SrcKind} {y : GJob κ}

/-! ## The claims' bytes -/

section
variable [Kraken.Labels]

theorem GJob.env_reads (y : GJob κ) : (y.env, 32) ∈ y.reads := by
  rcases κ with _ | (_ | _) | _ <;> exact List.mem_append_left _ List.mem_cons_self

theorem GJob.pass_reads (y : GJob κ) : (y.pass, 193) ∈ y.reads := by
  rcases κ with _ | (_ | _) | _ <;> exact List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self)

theorem GJob.win_reads (y : GJob κ) : (y.win, windowBytes) ∈ y.reads := by
  rcases κ with _ | (_ | _) | _ <;> exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))

theorem GJob.basep_reads (y : GJob κ) : (y.basep, 8) ∈ y.reads := by
  rcases κ with _ | (_ | _) | _ <;> exact List.mem_append_left _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))

theorem GJob.tls_reads (y : GJob κ) : (addrOf scratchTlsIndexLabel, 16) ∈ y.reads := by
  rcases κ with _ | (_ | _) | _ <;> exact List.mem_append_left _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))

/-- The table's regions, and those of the read-only tables. -/
theorem GJob.rest_reads (y : GJob κ) {r : BitVec 64 × Nat}
    (h : r ∈ nttRegions y.ntt y.ev y.tb y.gp.D ++ tableRegions transformTables) : r ∈ y.reads := by
  rcases κ with _ | (_ | _) | _ <;> exact List.mem_append_right _ h

end

/-- A claim's bytes are the window's. -/
theorem GJob.W.win {c : Claim} {q : BitVec 64} (h : y.W c q) : InRange y.w y.winLen q := by
  obtain ⟨b, hb, rfl, -⟩ := h
  exact ProverAsm.Runtime.inRange_ofLt hb

/-- The offset of a byte of the window. -/
theorem win_offset {a : BitVec 64} {b n : Nat} (hb : b < n) (hn : n ≤ 2 ^ 64) :
    (a + BitVec.ofNat 64 b - a).toNat = b := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- **Two claims on ranges apart write no byte in common.** -/
theorem GJob.W.apart (hn : y.winLen ≤ 2 ^ 64) {c c' : Claim} (h : RangesApart c c') {q : BitVec 64} (hq : y.W c q) :
    ¬ y.W c' q := by
  rintro ⟨b', hb', e', h1', h2'⟩
  obtain ⟨b, hb, e, h1, h2⟩ := hq
  have hbb : b = b' := by
    rw [← win_offset (a := y.w) hb hn, ← win_offset (a := y.w) hb' hn, ← e, ← e']
  subst hbb
  unfold RangesApart at h
  omega

/-- **`LocalJob.apart`**, for a window apart from what the claims read. -/
theorem GJob.claim_apart [Kraken.Labels] (hn : y.winLen ≤ 2 ^ 64) (hoff : ∀ q, InRange y.w y.winLen q → ¬ y.R q)
    {c c' : Claim} (h : RangesApart c c') {q : BitVec 64} (hq : y.W c q) : ¬ y.W c' q ∧ ¬ y.R q :=
  ⟨hq.apart hn h, hoff q hq.win⟩

/-- **`LocalJob.frame`**: what a claim leaves depends on its own bytes only. -/
theorem GJob.Q.frame {d M M' : DataMem} {c : Claim} {bs : List (BitVec 64 × Nat)} (h : y.Q d c bs M)
    (hag : ∀ q, y.W c q → M'.get? q = M.get? q) : y.Q d c bs M' :=
  ⟨h.1, fun q hq => (hag q hq).trans (h.2 q hq)⟩

/-- **What the closure needs of memory holds** where memory agrees on the shared regions and maps the window. -/
theorem GJob.Inv.agree [Kraken.Labels] {d d' : DataMem} (h : y.Inv d)
    (hs : ∀ q, InRegions y.reads q → d'.get? q = d.get? q) (hw : Mapped d' y.w y.winLen) : y.Inv d' := by
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, w1, w2, w3, w4, w5, w6, w7, -⟩, hN, hT, hS⟩ := h
  -- a region's bytes, and a word in it
  have reg : ∀ {r : BitVec 64 × Nat}, r ∈ y.reads → ∀ i < r.2,
      d'.get? (r.1 + BitVec.ofNat 64 i) = d.get? (r.1 + BitVec.ofNat 64 i) := fun hr i hi =>
    hs _ ⟨_, hr, ProverAsm.Runtime.inRange_ofLt hi⟩
  have word : ∀ {a : BitVec 64} {n o v : Nat}, (a, n) ∈ y.reads → o + 8 ≤ n → UsizeAt d (off a o) v →
      UsizeAt d' (off a o) v := fun {a n o v} hr ho hu => ProverAsm.Bus.X64.UsizeAt.of_eq hu fun i hi => by
    show d'.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i) = d.get? (a + BitVec.ofNat 64 o + BitVec.ofNat 64 i)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact reg hr (o + i) (by simp only; omega)
  have word0 : ∀ {a : BitVec 64} {n v : Nat}, (a, n) ∈ y.reads → 8 ≤ n → UsizeAt d a v → UsizeAt d' a v :=
    fun {a n v} hr hn hu => ProverAsm.Bus.X64.UsizeAt.of_eq hu fun i hi => reg hr i (by simp only; omega)
  have mE := y.env_reads
  have mP := y.pass_reads
  have mW := y.win_reads
  have mB := y.basep_reads
  refine ⟨⟨word0 mE (by decide) h1, word mE (by decide) h2, word mE (by decide) h3, word mE (by decide) h4,
    word0 mB (by decide) h5, fun w hm => word mP ?_ (h6 w hm), fun i hi => ?_, word0 mW (by decide) w1,
    word mW (by decide) w2, word mW (by decide) w3, word mW (by decide) w4, fun i hi => ?_, w6, w7, hw⟩,
    hN.agree fun r hr => ?_, fun t ht => ?_, ?_⟩
  · -- the pass's words are in its record
    have hall : ∀ o ∈ (gpassWords y.gp y.src y.stream).map (·.1), o + 8 ≤ 193 := by
      rcases κ with _ | (_ | _) | _
      · have e : (gpassWords y.gp y.src y.stream).map (·.1) = [0, 56, 64, 72, 80, 88, 96, 104, 112, 120, 128, 136,
            144, 152, 160, 168, 176, 184, 8, 16, 24, 32, 40, 48] := rfl
        rw [e]
        decide
      · have e : (gpassWords y.gp y.src y.stream).map (·.1) = [0, 56, 64, 72, 80, 88, 96, 104, 112, 120, 128, 136,
            144, 152, 160, 168, 176, 184, 32] := rfl
        rw [e]
        decide
      · have e : (gpassWords y.gp y.src y.stream).map (·.1) = [0, 56, 64, 72, 80, 88, 96, 104, 112, 120, 128, 136,
            144, 152, 160, 168, 176, 184, 32, 8, 16] := rfl
        rw [e]
        decide
      · have e : (gpassWords y.gp y.src y.stream).map (·.1) = [0, 56, 64, 72, 80, 88, 96, 104, 112, 120, 128, 136,
            144, 152, 160, 168, 176, 184, 32] := rfl
        rw [e]
        decide
    exact hall _ (List.mem_map_of_mem hm)
  · have hi1 : i < 1 := hi
    refine Eq.trans ?_ (h7 i hi)
    show d'.get? (y.pass + BitVec.ofNat 64 192 + BitVec.ofNat 64 i) =
      d.get? (y.pass + BitVec.ofNat 64 192 + BitVec.ofNat 64 i)
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact reg mP (192 + i) (by simp only; omega)
  · have h' := w5 i hi
    have e : d'.get? (y.win + BitVec.ofNat 64 32 + BitVec.ofNat 64 i) =
        d.get? (y.win + BitVec.ofNat 64 32 + BitVec.ofNat 64 i) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact reg mW (32 + i) (by simp only [windowBytes]; omega)
    show (d'.get? (y.win + BitVec.ofNat 64 32 + BitVec.ofNat 64 i)).isSome
    rw [e]
    exact h'
  · exact reg (y.rest_reads (List.mem_append_left _ hr))
  · exact (hT t ht).agree (reg (r := (addrOf t.1, t.2.length))
      (y.rest_reads (List.mem_append_right _ (List.mem_map.mpr ⟨t, ht, rfl⟩))))
  · -- the message, or the jump table
    have table : (addrOf srcTable, 16) ∈ y.reads → SrcTableAt d → SrcTableAt d' := fun hr ⟨t1, t2⟩ =>
      ⟨t1, fun i hi => by
        obtain ⟨v, hv, e⟩ := t2 i hi
        refine ⟨v, hv.of_agree fun j hj => ?_, e⟩
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact reg hr (4 * i + j) (by simp only; omega)⟩
    have m4 : ∀ {a b c e r : BitVec 64 × Nat} {l l' : List (BitVec 64 × Nat)}, r ∈ (a :: b :: c :: e :: r :: l) ++ l' :=
      List.mem_append_left _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
          List.mem_cons_self))))
    have words : (y.msgPtr, 8 * y.len) ∈ y.reads → KsAt d y.msgPtr y.msg.toList → y.msg.size = y.len →
        KsAt d' y.msgPtr y.msg.toList := fun hr hK hl => by
      refine ⟨hK.1, hK.2.agree ?_⟩
      rw [ProverAsm.Commit.X64.RunLayers.length_flatMap_toBytes, show y.msg.toList.length = y.len from hl]
      exact reg hr
    rcases κ with _ | (_ | _) | _
    · exact ⟨words m4 hS.1 hS.2, hS.2⟩
    · exact table m4 hS
    · exact ⟨table m4 hS.1, words (List.mem_append_left _ (List.mem_of_getElem? (i := 6) rfl)) hS.2.1 hS.2.2.1, hS.2.2⟩
    · exact table m4 hS

/-! ## The effect of a claim, byte by byte -/

/-- A task of `l` that owns no slot `p` leaves it. -/
theorem foldl_own_out {β : Type} {own : Nat → Option Nat} {G : Nat → β} {p : Nat} : ∀ (l : List Nat) (v : Nat → β),
    (∀ t ∈ l, own p ≠ some t) → l.foldl (fun d i => ownEff own (fun _ => G) i d) v p = v p
  | [], _, _ => rfl
  | a :: l, v, h => by
    rw [List.foldl_cons, foldl_own_out l _ fun t ht => h t (List.mem_cons_of_mem _ ht)]
    show (if own p = some a then G p else v p) = v p
    exact ite_eq_right (h a List.mem_cons_self)

/-- The task of `l` that owns the slot `p` writes it. -/
theorem foldl_own_in {β : Type} {own : Nat → Option Nat} {G : Nat → β} {p t : Nat} (hp : own p = some t) :
    ∀ (l : List Nat) (v : Nat → β), t ∈ l → l.foldl (fun d i => ownEff own (fun _ => G) i d) v p = G p
  | [], _, h => absurd h List.not_mem_nil
  | a :: l, v, h => by
    rw [List.foldl_cons]
    by_cases ht : t ∈ l
    · exact foldl_own_in hp l _ ht
    · have e : a = t := ((List.mem_cons.mp h).resolve_right ht).symm
      subst e
      rw [foldl_own_out l _ fun t' ht' e => ht (by rw [hp] at e; cases e; exact ht')]
      show (if own p = some _ then G p else v p) = G p
      exact ite_eq_left hp

/-- A claim that holds the owner of the slot `p` writes it. -/
theorem loopEff_in {β : Type} {own : Nat → Option Nat} {G : Nat → β} {p t : Nat} {c : Claim} (v : Nat → β)
    (hp : own p = some t) (h1 : c.start ≤ t) (h2 : t < c.stop) : loopEff (ownEff own fun _ => G) c v p = G p :=
  foldl_own_in hp _ v (List.mem_range'_1.mpr ⟨h1, by omega⟩)

/-- A list of tasks that own no slot `p` leaves it, whatever the tasks read. -/
theorem foldl_own_skip {β : Type} {own : Nat → Option Nat} {G : (Nat → β) → Nat → β} {p : Nat} :
    ∀ (l : List Nat) (v : Nat → β), (∀ t ∈ l, own p ≠ some t) → l.foldl (fun d i => ownEff own G i d) v p = v p
  | [], _, _ => rfl
  | a :: l, v, h => by
    rw [List.foldl_cons, foldl_own_skip l _ fun t ht => h t (List.mem_cons_of_mem _ ht)]
    show (if own p = some a then G v p else v p) = v p
    exact ite_eq_right (h a List.mem_cons_self)

/-- A byte of the window is in one of its rows. -/
theorem GJob.row_lt {b : Nat} (hb : b < y.winLen) : y.row b < y.gp.firstRow + y.gp.held := by
  have h8 : b / 8 < y.gp.held * y.gp.numNtts := by
    unfold GJob.winLen at hb
    omega
  have : b / 8 / y.gp.numNtts < y.gp.held := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  unfold GJob.row
  omega

/-- The owner of the window's byte `b`. -/
theorem GJob.own_byte (hgp : y.gp.Ok) {b : Nat} (hb : b < y.winLen) :
    gatheredOwnOf y.gp y.batch (y.row b) = some (y.task b) :=
  own_window hgp _ (Nat.le_add_right _ _) (GJob.row_lt hb)

/-- The owner of the window's byte `b`, in batches of 8 residues. -/
theorem GJob.own_lane {y : GJob} (hgp : y.gp.Ok) {b : Nat} (hb : b < y.winLen) :
    gatheredOwnOf y.gp 8 (y.row b) = some (y.task b) := GJob.own_byte hgp hb

/-- **The effect**, with the lanes' layers a constant: the message gives the replicas, not the window. -/
theorem GJob.eff_eq (y : GJob) (c : Claim) (d : DataMem) :
    y.eff c d = writeWin d y.w y.gp.numNtts y.gp.firstRow y.gp.held
      (loopEff (ownEff (gatheredOwnOf y.gp 8) fun _ => y.out) c (winBuf d y.w y.gp.numNtts y.gp.firstRow)) := by
  unfold GJob.eff gatheredEff
  rfl

/-- A byte of the window after the effect. -/
theorem GJob.eff_byte {y : GJob} (hn : y.winLen ≤ 2 ^ 64) (c : Claim) (d : DataMem) {b : Nat} (hb : b < y.winLen) :
    (y.eff c d).get? (y.w + BitVec.ofNat 64 b) =
      some ((loopEff (ownEff (gatheredOwnOf y.gp 8) fun _ => y.out) c (winBuf d y.w y.gp.numNtts y.gp.firstRow)
        (y.row b) (b / 8 % y.gp.numNtts)).toBytes.getD (b % 8) 0) := by
  have hn8 : 8 * (y.gp.held * y.gp.numNtts) ≤ 2 ^ 64 := hn
  rw [GJob.eff_eq]
  unfold writeWin
  rw [get?_writeBytes _ _ _ _ _ hn8, win_offset hb hn, ite_eq_left (show b < 8 * (y.gp.held * y.gp.numNtts) from hb)]
  rfl

/-- **In a claim's bytes the effect does not depend on memory**, for a pass that stages a lane-major message. -/
theorem GJob.eff_in {y : GJob} (hgp : y.gp.Ok) (hn : y.winLen ≤ 2 ^ 64) {c : Claim} {q : BitVec 64} (h : y.W c q) :
    ∃ v, ∀ d, (y.eff c d).get? q = some v := by
  obtain ⟨b, hb, rfl, h1, h2⟩ := h
  refine ⟨((y.out (y.row b)) (b / 8 % y.gp.numNtts)).toBytes.getD (b % 8) 0, fun d => ?_⟩
  rw [GJob.eff_byte hn c d hb, loopEff_in _ (GJob.own_lane hgp hb) h1 h2]

/-- **Two memories that agree on a claim's bytes** have the same bytes there after the claim, for each source. -/
theorem GJob.eff_local (hgp : y.gp.Ok) (hn : y.winLen ≤ 2 ^ 64) {c : Claim} {d d' : DataMem}
    (h : ∀ q, y.W c q → d'.get? q = d.get? q) {q : BitVec 64} (hq : y.W c q) :
    (y.eff c d').get? q = (y.eff c d).get? q := by
  rcases κ with _ | (_ | _) | _
  · obtain ⟨v, hv⟩ := GJob.eff_in hgp hn hq
    exact (hv d').trans (hv d).symm
  · exact gatheredEff_local (src := .inPlace) (batch := 1) hgp (.inr (.inl rfl)) hn h hq
  · exact gatheredEff_local (batch := 1) hgp (.inr (.inr ⟨_, rfl⟩)) hn h hq
  · exact gatheredEff_local (src := .replicas) (batch := 1) hgp (.inl rfl) hn h hq

/-- A byte of the window after the effect, for each source. -/
theorem GJob.eff_at (hn : y.winLen ≤ 2 ^ 64) (c : Claim) (d : DataMem) {b : Nat} (hb : b < y.winLen) :
    (y.eff c d).get? (y.w + BitVec.ofNat 64 b) =
      some ((loopEff (ownEff (gatheredOwnOf y.gp y.batch) fun f p => gatheredG y.gp (y.src.model y.msg) f p) c
        (winBuf d y.w y.gp.numNtts y.gp.firstRow) (y.row b) (b / 8 % y.gp.numNtts)).toBytes.getD (b % 8) 0) := by
  have hn8 : 8 * (y.gp.held * y.gp.numNtts) ≤ 2 ^ 64 := hn
  unfold GJob.eff gatheredEff writeWin
  rw [get?_writeBytes _ _ _ _ _ hn8, win_offset hb hn, ite_eq_left (show b < 8 * (y.gp.held * y.gp.numNtts) from hb)]
  rfl

/-- A byte of a word, as the byte of the field element that the model reads there. -/
theorem lane_byte {d : DataMem} {a : BitVec 64} (hm : Mapped d a 8) {j : Nat} (hj : j < 8) :
    d.get? (a + BitVec.ofNat 64 j) = some ((K.ofLane (UInt64.ofNat (wordOf d a 8))).toBytes.getD j 0) := by
  have hw : wordOf d a 8 < 2 ^ 64 := wordOf_lt_pow d a 8
  rw [WordAt.byte (v := wordOf d a 8) ⟨hm, rfl⟩ hj, List.getD_eq_getElem?_getD,
    ProverAsm.Bus.X64.ProductsInto.K.toBytes_getElem? _ hj, Option.getD_some]
  refine congrArg some ?_
  show _ = NativeRustcX64.Sym.byteOf (BitVec.ofNat 64 (wordOf d a 8)) j
  rw [NativeRustcX64.Sym.byteOf, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.pow_mul]

/-- **Outside a claim's bytes the effect writes nothing**, where the window is data memory. -/
theorem GJob.eff_out (hgp : y.gp.Ok) (hn : y.winLen ≤ 2 ^ 64) {c : Claim} {d : DataMem} (hm : Mapped d y.w y.winLen)
    {q : BitVec 64} (h : ¬ y.W c q) : (y.eff c d).get? q = d.get? q := by
  by_cases hin : (q - y.w).toNat < y.winLen
  · obtain ⟨b, hb, rfl⟩ : ∃ b < y.winLen, q = y.w + BitVec.ofNat 64 b := ⟨_, hin, (BarFix.at_off _ _).symm⟩
    have hno : ∀ t, gatheredOwnOf y.gp y.batch (y.row b) = some t → ¬ (c.start ≤ t ∧ t < c.stop) := fun t ht h' => by
      rw [GJob.own_byte hgp hb] at ht
      cases ht
      exact h ⟨b, hb, rfl, h'⟩
    have e : winAddr y.w y.gp.numNtts y.gp.firstRow (y.row b) (b / 8 % y.gp.numNtts) =
        y.w + BitVec.ofNat 64 (8 * (b / 8)) := by
      unfold winAddr off GJob.row
      rw [Nat.add_sub_cancel_left, Nat.div_add_mod']
    have hm8 : Mapped d (y.w + BitVec.ofNat 64 (8 * (b / 8))) 8 := fun i hi => by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      refine hm _ ?_
      unfold GJob.winLen at hb ⊢
      omega
    have hl := lane_byte hm8 (j := b % 8) (Nat.mod_lt _ (by decide))
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.div_add_mod] at hl
    have hskip := foldl_own_skip (own := gatheredOwnOf y.gp y.batch) (p := y.row b)
      (G := fun f p => gatheredG y.gp (y.src.model y.msg) f p) (List.range' c.start (c.stop - c.start))
      (winBuf d y.w y.gp.numNtts y.gp.firstRow) fun t ht e => hno t e (by
        have := List.mem_range'_1.mp ht
        omega)
    refine (GJob.eff_at hn c d hb).trans ((congrArg (fun v : Nat → K => some ((v (b / 8 % y.gp.numNtts)).toBytes.getD
      (b % 8) 0)) hskip).trans ?_)
    rw [hl]
    show some ((K.ofLane (UInt64.ofNat (wordOf d (winAddr y.w y.gp.numNtts y.gp.firstRow (y.row b)
      (b / 8 % y.gp.numNtts)) 8))).toBytes.getD (b % 8) 0) = _
    rw [e]
  · have hn8 : 8 * (y.gp.held * y.gp.numNtts) ≤ 2 ^ 64 := hn
    unfold GJob.eff gatheredEff writeWin
    rw [get?_writeBytes _ _ _ _ _ hn8]
    exact ite_eq_right hin

/-- The effect unmaps nothing. -/
theorem GJob.eff_kept (y : GJob κ) (c : Claim) (d : DataMem) : Kept d (y.eff c d) := by
  unfold GJob.eff gatheredEff writeWin
  exact kept_writeBytes _ _ _ _

/-- **Claims on ranges apart, run one after the other, each write what they write alone**, and nothing else changes,
from a memory `d` where the window is data memory. -/
theorem GJob.runClaims_eff (hgp : y.gp.Ok) (hn : y.winLen ≤ 2 ^ 64) : ∀ (cs : List Claim), cs.Pairwise RangesApart →
    ∀ d : DataMem, Mapped d y.w y.winLen →
      (∀ q, (∀ c ∈ cs, ¬ y.W c q) → (runClaims y.eff cs d).get? q = d.get? q) ∧
        ∀ c ∈ cs, ∀ q, y.W c q → (runClaims y.eff cs d).get? q = (y.eff c d).get? q
  | [], _, _, _ => ⟨fun _ _ => rfl, fun _ h => absurd h List.not_mem_nil⟩
  | c :: cs, hp, d, hm => by
    obtain ⟨hp1, hp2⟩ := List.pairwise_cons.mp hp
    obtain ⟨ih1, ih2⟩ := GJob.runClaims_eff hgp hn cs hp2 (y.eff c d) fun i hi => y.eff_kept c d _ (hm i hi)
    refine ⟨fun q hq => ?_, fun c' h' q hq => ?_⟩
    · exact (ih1 q fun c' h' => hq c' (List.mem_cons_of_mem _ h')).trans
        (GJob.eff_out hgp hn hm (hq c List.mem_cons_self))
    · rcases List.mem_cons.mp h' with rfl | h'
      · exact ih1 q fun c'' h'' => hq.apart hn (hp1 c'' h'')
      · refine (ih2 c' h' q hq).trans (GJob.eff_local hgp hn (fun q' hq' => ?_) hq)
        exact GJob.eff_out hgp hn hm fun hc => hc.apart hn (hp1 c' h') hq'

end

#guard_axioms GJob.claim_apart
#guard_axioms GJob.runClaims_eff

end ProverX64V3Clmul.Ntt.GatheredRun
