import ProverX64V3Clmul.Runtime.Threads.Inv.Gen.Base

/-!
# The invariant route, general: the pool's site and its classified steps

What the pool's invariant asks of a machine and of a site, for ANY `Arch` read through `Rd` (the plan owner's
route (0): no second machine):

- `Site`: the pool's shape at one opening: `T` threads (thread 0 the dispatcher, `1 .. T-1` the workers), `n` tasks
  taken `b` at a time by the counter (`ctr`), the words `exi` (exits), `ent` (joins, closed by `closedBit`) and
  `gen` (the generation, `G0` at the site's state), the claims' shared input `rd` and each claim's output `wr c`
  (claim `c` is the one whose ticket is `c`: `Cl c`);
- `Ph`: where a thread stands in the pool's protocol (`Cls.ph` reads it off a thread's state, with the remembered
  generation `rem` and whether it is a worker `wk`):
  - a worker: in its start (`start`); in its loop, not joined (`idle`); past the generation's check, at its join
    with an open entry word in hand (`gated`); joined: at the counter (`take`), holding a ticket (`got c`), in a
    claim (`claim c`), at its exit's `lock inc` (`exit`);
  - thread 0: before the opening's plain store `k` (`st k`: the counter, `exited`, the entry word), at the
    generation's `lock inc` (`bump`), waking the workers (`wake`), in `drain` as a worker is (`take`, `got`,
    `claim`), at the close's `lock or` (`close`), spinning for `j` exits (`wait j`), at `out`;
- `Ev p`: what a move from a thread at `p` does: its next phase, and its entries on the tracked bytes (`Trk`: the
  claims' bytes `X` and the words) or, for a locked step on memory, its effect on them (`Sets`);
- `Classified`: every move of a thread at a phase is its `Ev`; the entries that land at once and the spawns are off
  the pool;
- `Claims`: the claims' sequential facts, a relation `Prog c` of a thread's state and view in claim `c` (from the
  site's sequential proofs): stable under changes off the claim's bytes, started by the view that agrees with `V`,
  kept by its steps, and ending in `Post c`.
-/

namespace ProverAsm.Threads.Inv.Gen

open ProverAsm.Threads

/-- The 8 bytes of the word at `a`. -/
def In8 (a x : BitVec 64) : Prop := (x - a).toNat < 8

/-- The word at `a` of the bytes `f`, its low `k` bytes. -/
def wdN (f : BitVec 64 → Option UInt8) (a : BitVec 64) : Nat → Nat
  | 0 => 0
  | k + 1 => wdN f a k + ((f (a + BitVec.ofNat 64 k)).getD 0).toNat * 256 ^ k

/-- **The 64-bit little-endian word at `a`** of the bytes `f`. -/
def wd (f : BitVec 64 → Option UInt8) (a : BitVec 64) : Nat := wdN f a 8

theorem wd_congr {f f' : BitVec 64 → Option UInt8} {a : BitVec 64} (h : ∀ x, In8 a x → f x = f' x) :
    wd f a = wd f' a := by
  have : ∀ k, k ≤ 8 → wdN f a k = wdN f' a k := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      simp only [wdN]
      rw [ih (by omega), h]
      unfold In8
      rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
      have : k % 2 ^ 64 = k := Nat.mod_eq_of_lt (by omega)
      omega
  exact this 8 (Nat.le_refl _)

/-- The closed bit of the entry word (`Pool.closedBit`). -/
def closedBit : Nat := 2 ^ 63

/-- The entry word is closed. -/
def Closed (e : Nat) : Prop := closedBit ≤ e

/-- **Where a thread stands in the pool's protocol.** -/
inductive Ph where
  | start
  | idle
  | gated
  | st (k : Nat)
  | bump
  | wake
  | take
  | got (c : Nat)
  | claim (c : Nat)
  | exit
  | close
  | wait (j : Nat)
  | out
  deriving DecidableEq

/-- A worker not joined: in its start, its loop, or gated. -/
def Ph.free : Ph → Bool
  | .start | .idle | .gated => true
  | _ => false

/-- **The phase a thread's protocol state is read at** (`Cls.ph`): its phase, but in claim `c` the phase at the
claim's call, `got c`. A thread's state in a claim is the claim's and no phase of the pool's: its protocol state is
the one it had at the call (ghost, as the machine keeps no copy of the ticket after it). -/
def Ph.pre : Ph → Ph
  | .claim c => .got c
  | p => p

theorem Ph.pre_of {p : Ph} (h : ∀ c, p ≠ .claim c) : p.pre = p := by
  cases p with
  | claim c => exact absurd rfl (h c)
  | _ => rfl

/-- **The pool's site.** -/
structure Site where
  T : Nat
  n : Nat
  b : Nat
  ctr : BitVec 64
  exi : BitVec 64
  ent : BitVec 64
  gen : BitVec 64
  G0 : Nat
  rd : BitVec 64 → Prop
  wr : Nat → BitVec 64 → Prop

namespace Site
variable (P : Site)

/-- The pool's words' bytes. -/
def Wd (x : BitVec 64) : Prop := In8 P.ctr x ∨ In8 P.exi x ∨ In8 P.ent x ∨ In8 P.gen x

/-- Claim `c`: the ticket `c` of a task. -/
def Cl (c : Nat) : Prop := c < P.n ∧ c % P.b = 0

/-- The claims' bytes: the input and every claim's output. -/
def X (x : BitVec 64) : Prop := P.rd x ∨ ∃ c, P.Cl c ∧ P.wr c x

/-- Claim `c`'s bytes. -/
def Xc (c : Nat) (x : BitVec 64) : Prop := P.rd x ∨ P.wr c x

/-- **The tracked bytes**: the claims' and the words'. -/
def Trk (x : BitVec 64) : Prop := P.X x ∨ P.Wd x

/-- The word the opening's plain store `k` writes: the counter, `exited`, the entry word. -/
def stw : Nat → BitVec 64
  | 0 => P.ctr
  | 1 => P.exi
  | _ => P.ent

/-- **The site's static premises**: the words apart from each other and from the claims' bytes, the claims'
outputs apart from each other and from the input, a batch, and room: in the counter for every ticket the joins
can draw, in the entry word for the joins, in the generation for its bump. -/
structure Ok : Prop where
  b1 : 1 ≤ P.b
  ce : ∀ x, In8 P.ctr x → ¬ In8 P.exi x ∧ ¬ In8 P.ent x ∧ ¬ In8 P.gen x
  ee : ∀ x, In8 P.exi x → ¬ In8 P.ent x ∧ ¬ In8 P.gen x
  eg : ∀ x, In8 P.ent x → ¬ In8 P.gen x
  wX : ∀ x, P.Wd x → ¬ P.X x
  rw : ∀ c x, P.Cl c → P.wr c x → ¬ P.rd x
  ww : ∀ c c' x, P.Cl c → P.Cl c' → P.wr c x → P.wr c' x → c = c'
  room : P.n + P.b * (3 * P.T + 3) ≤ 2 ^ 64
  T3 : 3 * P.T < closedBit
  g1 : P.G0 + 1 < 2 ^ 64

variable {P}

theorem trk_rd {x : BitVec 64} (h : P.rd x) : P.Trk x := .inl (.inl h)
theorem trk_wr {c : Nat} {x : BitVec 64} (hc : P.Cl c) (h : P.wr c x) : P.Trk x := .inl (.inr ⟨c, hc, h⟩)
theorem trk_xc {c : Nat} {x : BitVec 64} (hc : P.Cl c) (h : P.Xc c x) : P.Trk x := h.elim trk_rd (trk_wr hc)
theorem trk_ctr {x : BitVec 64} (h : In8 P.ctr x) : P.Trk x := .inr (.inl h)
theorem trk_exi {x : BitVec 64} (h : In8 P.exi x) : P.Trk x := .inr (.inr (.inl h))
theorem trk_ent {x : BitVec 64} (h : In8 P.ent x) : P.Trk x := .inr (.inr (.inr (.inl h)))
theorem trk_gen {x : BitVec 64} (h : In8 P.gen x) : P.Trk x := .inr (.inr (.inr (.inr h)))
theorem wd_ctr {x : BitVec 64} (h : In8 P.ctr x) : P.Wd x := .inl h
theorem wd_exi {x : BitVec 64} (h : In8 P.exi x) : P.Wd x := .inr (.inl h)
theorem wd_ent {x : BitVec 64} (h : In8 P.ent x) : P.Wd x := .inr (.inr (.inl h))
theorem wd_gen {x : BitVec 64} (h : In8 P.gen x) : P.Wd x := .inr (.inr (.inr h))

theorem stw_wd {k : Nat} {x : BitVec 64} (h : In8 (P.stw k) x) : P.Wd x := by
  match k, h with
  | 0, h => exact wd_ctr h
  | 1, h => exact wd_exi h
  | _ + 2, h => exact wd_ent h

end Site

/-- **How the invariant reads a thread's state**: its phase (`none`: no place of the pool's protocol), the
generation it remembers, whether it is a worker; and `own tb`, the bytes a free worker whose thread pointer is `tb`
may write: its own (its stack, its thread-locals) and those of the pool's that an idle worker writes, the same for
every site; and `pv tb`, the thread's private bytes (its stack, its thread-locals), which no other thread writes;
and `ro`, the bytes any thread may read that no thread takes from the library (the image's read-only data); `nul s l`,
the move from `s` to `l` is a library call that refused the thread's request (on x86: the allocator's null answer,
`__cxa_thread_atexit_impl`'s fatal end), which sets the invariant's ghost flag when a claimer makes it. -/
structure Cls (L : Type) where
  ph : L → Option Ph
  rem : L → Nat
  wk : L → Bool
  own : BitVec 64 → BitVec 64 → Prop
  pv : BitVec 64 → BitVec 64 → Prop
  ro : BitVec 64 → Prop
  nul : L → L → Prop

variable {L M B G : Type}

section
variable (A : Arch L M B G) (R : Rd M B) (C : Cls L) (P : Site)

/-- The step's entries leave the tracked bytes: none names one, or it is a step on memory that keeps them. -/
def Q (s : L) (m : M) (es : List B) : Prop :=
  Off R P.Trk es ∨ (A.direct s ∧ Agree R P.Trk (A.view m es) m)

/-- **A locked step on memory sets the word at `a` to `v`**, keeping every other tracked byte. -/
def Sets (m : M) (es : List B) (a : BitVec 64) (v : Nat) : Prop :=
  (∀ x, P.Trk x → ¬ In8 a x → R.byte (A.view m es) x = R.byte m x) ∧ wd (R.byte (A.view m es)) a = v

/-- A plain store of `0` to the word at `a`, one entry. -/
def ZeroSt (a : BitVec 64) (e : B) : Prop :=
  R.Plain e ∧ (∀ x, R.Names e x → In8 a x) ∧ ∀ x d, In8 a x → lastV (R.bytes e) x d = some 0

/-- The move keeps the remembered generation and the thread's kind. -/
def Keep (s l : L) : Prop := C.rem l = C.rem s ∧ C.wk l = C.wk s

/-- **What a move from a thread at `p` does**, from its state `s` and the memory `m` it sees, to `l` with the
entries `es`. -/
def Ev : Ph → L → M → L → List B → Prop
  | .start, s, m, l, es => C.wk l = C.wk s ∧ Off R P.Trk es ∧
      (C.ph l = some .start ∨ C.ph l = some .idle ∧ C.rem l ≤ wd (R.byte m) P.gen)
  | .idle, s, m, l, es => C.wk l = C.wk s ∧ Off R P.Trk es ∧
      (C.ph l = some .idle ∧ C.rem l = C.rem s ∨
        C.ph l = some .gated ∧ C.rem l = wd (R.byte m) P.gen ∧ wd (R.byte m) P.gen ≠ C.rem s)
  | .gated, s, m, l, es => Keep C s l ∧
      ((C.ph l = some .gated ∨ C.ph l = some .idle) ∧ Q A R P s m es ∨
        C.ph l = some .take ∧ A.direct s ∧ ¬ Closed (wd (R.byte m) P.ent) ∧
          Sets A R P m es P.ent (wd (R.byte m) P.ent + 1))
  | .take, s, m, l, es => Keep C s l ∧
      (C.ph l = some .take ∧ Q A R P s m es ∨
        C.ph l = some (.got (wd (R.byte m) P.ctr)) ∧ A.direct s ∧
          Sets A R P m es P.ctr ((wd (R.byte m) P.ctr + P.b) % 2 ^ 64))
  | .got c, s, m, l, es => Keep C s l ∧ Q A R P s m es ∧
      (C.ph l = some (.got c) ∨ c < P.n ∧ C.ph l = none ∨
        P.n ≤ c ∧ C.ph l = some (if C.wk s then .exit else .close))
  | .claim _, _, _, _, _ => False
  | .exit, s, m, l, es => Keep C s l ∧
      (C.ph l = some .exit ∧ Q A R P s m es ∨
        C.ph l = some .idle ∧ A.direct s ∧ Sets A R P m es P.exi ((wd (R.byte m) P.exi + 1) % 2 ^ 64))
  | .st k, s, _, l, es => Keep C s l ∧
      (C.ph l = some (.st k) ∧ es = [] ∨
        k < 3 ∧ C.ph l = some (if k = 2 then .bump else .st (k + 1)) ∧ ∃ e, es = [e] ∧ ZeroSt R (P.stw k) e)
  | .bump, s, m, l, es => Keep C s l ∧
      (C.ph l = some .bump ∧ es = [] ∨
        C.ph l = some .wake ∧ A.direct s ∧ Sets A R P m es P.gen ((wd (R.byte m) P.gen + 1) % 2 ^ 64))
  | .wake, s, m, l, es => Keep C s l ∧ Q A R P s m es ∧ (C.ph l = some .wake ∨ C.ph l = some .take)
  | .close, s, m, l, es => Keep C s l ∧
      (C.ph l = some .close ∧ Q A R P s m es ∨
        C.ph l = some (.wait (wd (R.byte m) P.ent)) ∧ A.direct s ∧
          Sets A R P m es P.ent (wd (R.byte m) P.ent ||| closedBit))
  | .wait j, s, m, l, es => Keep C s l ∧ Q A R P s m es ∧
      (C.ph l = some (.wait j) ∨ C.ph l = some .out ∧ wd (R.byte m) P.exi = j)
  | .out, _, _, _, _ => True

/-- **The machine's steps are classified**: every move of a thread at a phase is that phase's `Ev` (no state is read
as in a claim: a claim's steps are `Claims.step`'s); a free
worker's buffered step adds entries on its own bytes only (`Cls.own`), not merely on no tracked byte, and any move of
a free worker, a locked step on memory or a futex call among them, names only its own bytes or the entry word
(`ownE`) with the entries that do not land at once; an entry that
lands at once (the library's own bytes) names no tracked byte and no thread's private byte; no thread at a phase
spawns; every move's entries name no other thread's private byte (`wr`), and no two of them the same private byte of
its own (`td`). -/
structure Classified : Prop where
  ev : ∀ tb g s m g' l es p, C.ph s = some p → Moves A tb g (s, m) g' (l, es) → Ev A R C P p s m l es
  own : ∀ tb g s m g' l es p, C.ph s = some p → p.free → ¬ A.direct s → Moves A tb g (s, m) g' (l, es) →
    ∀ e ∈ A.held s g' es, ∀ x, R.Names e x → C.own tb x
  ownE : ∀ tb g s m g' l es p, C.ph s = some p → p.free → Moves A tb g (s, m) g' (l, es) →
    ∀ e ∈ A.held s g' es, ∀ x, R.Names e x → C.own tb x ∨ In8 P.ent x
  noClaim : ∀ s c, C.ph s ≠ some (.claim c)
  now : ∀ s g e x, C.ph s ≠ none → A.now s g e = true → R.Names e x → ¬ P.Trk x
  spawn : ∀ tb g s m g' l m' o, A.spawn tb g (s, m) g' (l, m') o → C.ph s = none
  wr : ∀ tb g s m g' l es p, C.ph s = some p → Moves A tb g (s, m) g' (l, es) →
    ∀ e ∈ es, ∀ x, R.Names e x → ∀ tb', tb' ≠ tb → ¬ C.pv tb' x
  nowPv : ∀ s g e x tb, C.ph s ≠ none → A.now s g e = true → R.Names e x → ¬ C.pv tb x
  td : ∀ tb g s m g' l es p, C.ph s = some p → Moves A tb g (s, m) g' (l, es) → TD R (C.pv tb) es

/-- **A claim's step, as the invariant needs it** (claim `c`, the claimer's thread pointer `tb`, from `s`, the
library's state `g` after it, to `l` with the entries `es`): its entries on the tracked bytes are on `c`'s output, no
two of a group on one; none is on another thread's private byte, none two on one of its own; an entry landing at
once names no tracked byte and no private byte (what `Classified` gives of a move at a phase). -/
def CStep (c : Nat) (tb : BitVec 64) (s : L) (g : G) (es : List B) : Prop :=
  TD R P.Trk es ∧ (∀ e ∈ es, ∀ x, R.Names e x → P.Trk x → P.wr c x) ∧
    (∀ e ∈ es, ∀ x, R.Names e x → ∀ tb', tb' ≠ tb → ¬ C.pv tb' x) ∧ TD R (C.pv tb) es ∧
    ∀ e ∈ es, A.now s g e = true → ∀ x, R.Names e x → ¬ P.Trk x ∧ ∀ tb', ¬ C.pv tb' x

/-- **Bytes a thread may hold at the library's state `g`**: none the library's, none tracked, private, a free
worker's or read-only (`HeldOk`'s facts of one thread's held bytes). -/
def HOk (Lo : G → BitVec 64 → Prop) (g : G) (H : BitVec 64 → Prop) : Prop :=
  ∀ x, H x → ¬ Lo g x ∧ ¬ P.Trk x ∧ (∀ tb, ¬ C.pv tb x) ∧ (∀ tb, ¬ C.own tb x) ∧ ¬ C.ro x

/-- **A claim's step, as the held bytes need it** (the claimer's held bytes from `H` to `H'`, `Lo` the library's
bytes, from `g` to `g'`): its entries name tracked bytes, its private bytes, its held bytes and the library's; a byte it
newly holds was the library's, taken by a call (not a direct step, not a futex wake) that `gives` every entry on
it, and is off the library after, off the tracked bytes, every private byte, every byte a free worker may write and
the read-only bytes;
the library takes back only bytes it held; the entries that join the buffer name no byte of the library after the
step and no two of them one held byte; those that land at once name no held byte. -/
def HStep (Lo : G → BitVec 64 → Prop) (tb : BitVec 64) (s : L) (g g' : G) (es : List B)
    (H H' : BitVec 64 → Prop) : Prop :=
  (∀ e ∈ es, ∀ x, R.Names e x → P.Trk x ∨ C.pv tb x ∨ H x ∨ H' x ∨ Lo g x ∨ Lo g' x) ∧
  (∀ x, H' x → H x ∨ (Lo g x ∧ ¬ A.direct s ∧ A.wake s = none ∧
    ∀ e, R.Names e x → A.gives g g' e)) ∧
  (∀ x, H' x → ¬ Lo g' x ∧ ¬ P.Trk x ∧ (∀ tb', ¬ C.pv tb' x) ∧ (∀ tb', ¬ C.own tb' x) ∧ ¬ C.ro x) ∧
  (∀ x, Lo g' x → Lo g x ∨ H x) ∧ (∀ e ∈ A.held s g' es, ∀ x, R.Names e x → ¬ Lo g' x) ∧
  (∀ e ∈ es, A.now s g' e = true → ∀ x, R.Names e x → ¬ H' x) ∧ TD R H' (A.held s g' es)

variable {A R C P} in
/-- **`HStep` holds of the union of two held sets** of each of which it holds. -/
theorem HStep.union {Lo : G → BitVec 64 → Prop} {tb : BitVec 64} {s : L} {g g' : G} {es : List B}
    {H H1 H2 : BitVec 64 → Prop} (h1 : HStep A R C P Lo tb s g g' es H H1)
    (h2 : HStep A R C P Lo tb s g g' es H H2) : HStep A R C P Lo tb s g g' es H fun x ↦ H1 x ∨ H2 x := by
  obtain ⟨a1, b1, c1, d1, e1, f1, g1⟩ := h1
  obtain ⟨-, b2, c2, -, -, f2, g2⟩ := h2
  refine ⟨fun e he x hn ↦ ?_, fun x hx ↦ hx.elim (b1 x) (b2 x), fun x hx ↦ hx.elim (c1 x) (c2 x), d1, e1,
    fun e he hnow x hn hx ↦ hx.elim (f1 e he hnow x hn) (f2 e he hnow x hn),
    (g1.and g2).imp fun ⟨h1, h2⟩ x hx ↦ hx.elim (h1 x) (h2 x)⟩
  rcases a1 e he x hn with h | h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl (.inl h))))
  · exact .inr (.inr (.inr (.inr (.inl h))))
  · exact .inr (.inr (.inr (.inr (.inr h))))

/-- **The claims' sequential facts**, for the state `V` thread 0 published and the library's states `Lc` in which the
claims' calls hold (kept by every move of a thread at a phase: `keep`). `Prog c tb k s m H fl`: the claimer, its thread
pointer `tb`, at the call `k` (its protocol state, ghost), stands in claim `c` at `s` with the view `m`, holding `H`,
the ghost flag `fl` ("a claimer's request was refused") as it is. It is stable off the claim's bytes and the
claimer's private bytes, and as the flag grows (`mono`: another claimer may set it), started by the claim's call (the
move from `got c` to no phase) from a view agreeing with `V`, whatever the flag; while the claimer is not back in
`drain` (`take`) each move is a claim's step (`CStep`), keeps `Lc`, goes to no phase or `take`, keeps `Prog` with the
bytes the claimer holds after it when they were `HOk` before (`HStep`), the flag set if the move was refused
(`Cls.nul`), and spawns nothing; back in `drain`, the claimer has the generation and kind of its call, and its view
`Post c`, itself stable off the claim's bytes. -/
structure Claims (V : M) (Prog : Nat → BitVec 64 → L → L → M → (BitVec 64 → Prop) → Prop → Prop) (Post : Nat → M → Prop)
    (Lc : G → Prop) (Lo : G → BitVec 64 → Prop) : Prop where
  frame : ∀ c tb k l m m' H fl, Prog c tb k l m H fl → Agree R (P.Xc c) m m' → Agree R (C.pv tb) m m' →
    Agree R H m m' → Prog c tb k l m' H fl
  mono : ∀ c tb k l m H (fl fl' : Prop), Prog c tb k l m H fl → (fl → fl') → Prog c tb k l m H fl'
  postFrame : ∀ c m m', Post c m → Agree R (P.Xc c) m m' → Post c m'
  keep : ∀ tb g s m g' l es p, C.ph s = some p → Moves A tb g (s, m) g' (l, es) → Lc g → Lc g'
  start : ∀ c tb g s m g' l es H fl, P.Cl c → C.ph s = some (.got c) → Moves A tb g (s, m) g' (l, es) →
    C.ph l = none → Agree R (P.Xc c) m V → Lc g → Prog c tb s l (A.view m es) H fl
  step : ∀ c tb k g s m g' l es H fl, Prog c tb k s m H fl → C.ph s ≠ some .take → Moves A tb g (s, m) g' (l, es) →
    Lc g → CStep A R C P c tb s g' es ∧ Lc g' ∧ (C.ph l = none ∨ C.ph l = some .take) ∧
      (HOk C P Lo g H → ∃ H', Prog c tb k l (A.view m es) H' (fl ∨ C.nul s l) ∧ HStep A R C P Lo tb s g g' es H H')
  spawn : ∀ c tb k s m H fl, Prog c tb k s m H fl → C.ph s ≠ some .take → ∀ g d g' l m' o,
    ¬ A.spawn tb g (s, d) g' (l, m') o
  done : ∀ c tb k s m H fl, Prog c tb k s m H fl → C.ph s = some .take → Keep C k s ∧ Post c m
  noPh : ∀ c tb k s m H fl, Prog c tb k s m H fl → C.ph s = none ∨ C.ph s = some .take
  wait : ∀ c tb k s m H fl, Prog c tb k s m H fl → C.ph s ≠ some .take → A.wait s = none

/-- **The moves at a phase, as the held bytes need them** (`Lo` the library's bytes): a move of a thread at a phase
names only tracked bytes, its own private bytes, the bytes a free worker may write, and the library's bytes before or
after it; it gives no byte back to the library; the entries that join the buffer name no byte of the library after it.
-/
structure HeldCls (Lo : G → BitVec 64 → Prop) : Prop where
  wr : ∀ tb g s m g' l es p, C.ph s = some p → Moves A tb g (s, m) g' (l, es) →
    ∀ e ∈ es, ∀ x, R.Names e x → P.Trk x ∨ C.pv tb x ∨ C.own tb x ∨ Lo g x ∨ Lo g' x
  lo : ∀ tb g s m g' l es p, C.ph s = some p → Moves A tb g (s, m) g' (l, es) → ∀ x, Lo g' x → Lo g x
  held : ∀ tb g s m g' l es p, C.ph s = some p → Moves A tb g (s, m) g' (l, es) →
    ∀ e ∈ A.held s g' es, ∀ x, R.Names e x → ¬ Lo g' x

/-- **The moves keep the live blocks** (`Bk g q n`: the library's state `g` has a live block of `n` bytes at `q`):
a move of a thread at a phase keeps every live block; a claimer's move keeps every live block whose first byte it
does not hold (`H`): only the thread that holds a block frees or resizes it. -/
structure LiveCls (Prog : Nat → BitVec 64 → L → L → M → (BitVec 64 → Prop) → Prop → Prop) (Lc : G → Prop)
    (Bk : G → BitVec 64 → Nat → Prop) : Prop where
  ph : ∀ tb g s m g' l es p, C.ph s = some p → Moves A tb g (s, m) g' (l, es) → Lc g → ∀ q n, Bk g q n → Bk g' q n
  claim : ∀ c tb k g s m g' l es H fl, Prog c tb k s m H fl → C.ph s ≠ some .take → Moves A tb g (s, m) g' (l, es) →
    Lc g → ∀ q n, Bk g q n → ¬ H q → Bk g' q n

variable {A R C P} in
theorem Claims.not_out {V : M} {Prog : Nat → BitVec 64 → L → L → M → (BitVec 64 → Prop) → Prop → Prop}
    {Post : Nat → M → Prop} {Lc : G → Prop} {Lo : G → BitVec 64 → Prop}
    (hC : Claims A R C P V Prog Post Lc Lo) {c : Nat} {tb : BitVec 64} {k s : L} {m : M} {H : BitVec 64 → Prop}
    {fl : Prop} (h : Prog c tb k s m H fl) : C.ph s ≠ some .out := fun ho ↦ by
  rcases hC.noPh _ _ _ _ _ _ _ h with h' | h' <;> rw [ho] at h' <;> cases h'

end

end ProverAsm.Threads.Inv.Gen
